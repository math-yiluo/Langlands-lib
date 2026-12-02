import Langlands.AbelianScheme.SemiabelianTorsionImageFiniteKernelStatement
import Langlands.AbelianScheme.SemiabelianPrimePowerTorsionDensity
import Langlands.GroupScheme.FiniteKernelOfIsolatedFibrePoint
import Langlands.AlgebraicGeometry.IsolatedFibrePointOfDimension

/-! # Proof of the finite-kernel criterion through the torsion of a semiabelian group

The `ℓ`-power torsion locus of `G'` is dense, and `ε` maps it into the image of `ψ`, so the image
of `ε` lies in the closure of the image of `ψ`. That closure therefore has dimension at least
`d = dim G`, which produces a closed point of `G` isolated in its fibre under `ψ`; by
translation the kernel of `ψ` is then finite.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

open GroupScheme.PrimePowerTorsionLocus

/-- A criterion modelled on the finiteness step in the proof of BLR, *Néron Models*, 7.4/3: let
`k` be an algebraically closed field and `ℓ` a prime invertible in `k`. A homomorphism
`ψ : G ⟶ G'` from a smooth quasi-compact commutative group scheme of relative dimension `d` over
`k` to a split semiabelian group has finite kernel when an endomorphism `ε` of `G'` maps the
`ℓ`-power torsion `k`-points of `G'` into the image of `ψ` on `k`-points and the image of `ε` has
dimension at least `d`. -/
theorem semiabelianTorsionImageFiniteKernel :
    SemiabelianTorsionImageFiniteKernelStatement.{u} := by
  intro k _ _ ℓ _ hℓ G G' d hsm hqc hP ψ ε htors hdim
  obtain ⟨P⟩ := hP
  let ψg := CommGroupScheme.groupHom ψ
  let εg := CommGroupScheme.groupHom ε
  have : Smooth G'.X.hom := SemiabelianPrimePowerTorsion.smooth_hom P
  have : Smooth G.X.hom := SmoothOfRelativeDimension.smooth d G.X.hom
  -- The image of `ε` lies in the closure of the image of `ψ`.
  have himage : εg.hom.hom.left '' torsionLocus G'.toGrp ℓ ⊆ Set.range ψg.hom.hom.left := by
    rintro _ ⟨_, ⟨m, x, hx, rfl⟩, rfl⟩
    obtain ⟨y, hy⟩ := htors x m hx
    refine ⟨y.left (default : Spec (CommRingCat.of k)), ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Over.comp_left, ← Over.comp_left,
      hy]
  have hdense := SemiabelianPrimePowerTorsion.dense_torsionLocus P ℓ hℓ
  have hsub : Set.range εg.hom.hom.left ⊆ closure (Set.range ψg.hom.hom.left) := by
    rw [← Set.image_univ, ← hdense.closure_eq]
    exact (image_closure_subset_closure_image εg.hom.hom.left.continuous).trans
      (closure_mono himage)
  have hdim' : (d : WithBot ℕ∞) ≤ topologicalKrullDim (closure (Set.range ψg.hom.hom.left)) :=
    hdim.trans (IsInducing.of_comp (continuous_inclusion hsub) continuous_subtype_val
      IsInducing.subtypeVal).topologicalKrullDim_le
  -- A closed point of `G` isolated in its fibre, hence a finite kernel.
  obtain ⟨x₀, hx₀, hiso⟩ :=
    Langlands.AlgebraicGeometry.IsolatedFibrePoint.exists_isolated_of_le_topologicalKrullDim
      G.X.hom G'.X.hom
      ψg.hom.hom.left (Over.w ψg.hom.hom) d hdim'
  exact GroupScheme.isFinite_kernel_of_isolatedInFibre ψg x₀ hx₀ hiso

end Langlands.AbelianScheme
