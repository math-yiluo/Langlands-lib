import Langlands.AbelianScheme.StrictHenselianToricKernelAugmentationStatement
import Langlands.AbelianScheme.StrictHenselianToricPartRankStatement
import Langlands.AbelianScheme.Tate.SplitTorusPrimeAdic
import Langlands.AbelianScheme.Tate.GeometricPrimeAdicRankProof
import Langlands.AbelianScheme.StructureCohomologyVanishing

/-! # The rank form of the toric inclusion from its pinned form -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open Langlands.AlgebraicGeometry.FiniteEtale

namespace Langlands.AbelianScheme

/-- If the preimage, under the specialization of the fixed part, of the rational Tate module
of every split torus embedded in the geometric special fibre lies in the augmentation
submodule, then the rank of the torus is at most the dimension of the intersection of the
fixed part with the augmentation submodule. -/
def StrictHenselianToricPartRankReductionStatement : Prop :=
  StrictHenselianToricKernelAugmentationStatement.{u} →
    StrictHenselianToricPartRankStatement.{u}

/-- Proof of `StrictHenselianToricPartRankReductionStatement`: the rational Tate map of `t`
followed by the inverse of the specialization is injective, lands in the fixed part by
construction and in the augmentation submodule by hypothesis, and the rational Tate module
of the torus contains `μ` linearly independent vectors. -/
theorem strictHenselianToricPartRankReduction :
    StrictHenselianToricPartRankReductionStatement.{u} := by
  intro hK W L _ _ _ _ _ _ _ _ A N ℓ _ hℓ μ t ht Ω _ _ s hu
  let k := AlgebraicClosure (ResidueField W)
  -- the rational Tate module of `A` at `s` is finite dimensional
  obtain ⟨g, hg⟩ := exists_hasRelativeDimension_of_field A
  have hℓL : IsUnit (ℓ : Γ(Spec (.of L), ⊤)) := by simpa using hu 1
  have : FiniteDimensional ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Over.mk s) ℓ) :=
    (Tate.PrimeAdic.geometricPrimeAdicRank _ A g hg ℓ hℓL Ω s).2.1
  -- `ℓ` is nonzero in the algebraic closure of the residue field
  have hℓk : (ℓ : k) ≠ 0 := by
    have h : IsUnit (ℓ : ResidueField W) := by
      simpa using hℓ.map (residue W)
    rw [← map_natCast (algebraMap (ResidueField W) k)]
    exact (map_ne_zero _).mpr h.ne_zero
  obtain ⟨x, hx⟩ := GroupScheme.Tate.PrimeAdic.exists_linearIndependent_rational_splitTorus ℓ k
    hℓk (ULift.{u} (Fin μ))
  -- the composite of the Tate map of `t` with the inverse of the specialization
  let sp := (N.fixedTateEquiv s ℓ hu).trans (N.specialTateEquiv ℓ hℓ)
  let V := Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A ℓ hu
  let I := ⨆ g : FundamentalGroup s (geometricFiberFinite s),
    LinearMap.range ((Tate.PrimeAdic.rationalMonodromyRepresentation s
      (geometricFiberFinite s) torsionFiniteEtale A ℓ hu g).toLinearMap - 1)
  let φ := V.subtype ∘ₗ sp.symm.toLinearMap ∘ₗ
    GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom t)
  have hφ : ∀ w, φ w ∈ V ⊓ I := fun w => ⟨(sp.symm _).2, hK W L A N ℓ hℓ μ t ht Ω s hu w⟩
  have : Mono (CommGroupScheme.groupHom t).hom.hom.left := ht
  have hφinj : Function.Injective φ :=
    Subtype.val_injective.comp (sp.symm.injective.comp
      (GroupScheme.Tate.PrimeAdic.rationalMap_injective_of_mono _ ℓ _))
  let ψ := φ.codRestrict (V ⊓ I) hφ
  have hψ : LinearMap.ker ψ = ⊥ := by
    rw [LinearMap.ker_codRestrict]
    exact LinearMap.ker_eq_bot.mpr hφinj
  have h := (hx.map' ψ hψ).fintype_card_le_finrank
  have h' : μ ≤ Module.finrank ℚ_[ℓ] ↥(V ⊓ I) := by simpa using h
  exact h'

end Langlands.AbelianScheme
