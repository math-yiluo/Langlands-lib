import Langlands.Representation.Aubert.General.PrerequisiteStatements
import Langlands.Representation.Aubert.General.RationalFiniteLengthAdmissibleProof
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.Dynamic.CentralizerReductiveProof
import Langlands.Representation.CuspidalSupport.GroupTransport

/-!
# Finite length implies admissible for every dynamic Levi `Z(χ)(F)`: proof

For a cocharacter `χ` of a connected reductive group `G` over a nonarchimedean local field `F`,
the actual subgroup `Z(χ)(F) ≤ G(F)`, with the subspace topology of the point topology
`rationalPointTopology F G.X`, is identified with the rational points of the closed representative
`Dynamic.Affine.centralizerScheme χ`, with their own point topology, by an isomorphism of
topological groups (`rationalPointSubgroupHomeomorph`). The representative is connected reductive
(`Langlands.GroupScheme.dynamicCentralizerReductive`). A finite-length representation of `Z(χ)(F)`
pulls back to a finite-length representation of the representative's rational points, which is
admissible by `rationalPointsFiniteLengthAdmissible` (Renard VI.6.3, the direction
"finite length ⇒ admissible"), and admissibility transfers back along the isomorphism.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj MonoidAlgebra
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Aubert.General

universe u uV uK uG uH uW

/-- Composition with a surjective homomorphism of monoids preserves finite length of the
group-algebra module: both group algebras see the same lattice of invariant subspaces. -/
theorem isFiniteLength_asModule_comp_of_surjective {k : Type uK} [Field k]
    {G : Type uG} [Monoid G] {H : Type uH} [Monoid H] {V : Type uW} [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) (f : H →* G) (hf : Function.Surjective f)
    (h : IsFiniteLength k[G] ρ.asModule) :
    IsFiniteLength k[H] (Representation.asModule (ρ.comp f)) := by
  let e : Subrepresentation ρ ≃o Subrepresentation (ρ.comp f) :=
    { toFun := fun S => ⟨S.toSubmodule, fun h _ hv => S.apply_mem_toSubmodule (f h) hv⟩
      invFun := fun S => ⟨S.toSubmodule, fun g _ hv => by
        obtain ⟨h, rfl⟩ := hf g
        exact S.apply_mem_toSubmodule h hv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have hl : Module.length k[G] ρ.asModule =
      Module.length k[H] (Representation.asModule (ρ.comp f)) := by
    apply WithBot.coe_injective
    rw [Module.coe_length, Module.coe_length]
    exact Order.krullDim_eq_of_orderIso
      (Subrepresentation.subrepresentationSubmoduleOrderIso.symm.trans
        (e.trans Subrepresentation.subrepresentationSubmoduleOrderIso))
  rw [← Module.length_ne_top_iff] at h ⊢
  rwa [← hl]

/-- Finite-length admissibility transfers along an isomorphism of topological groups
`e : H ≃ₜ* G`: a finite-length smooth complex representation of `G` composed with `e` is a
finite-length smooth representation of `H`, and admissibility of the composite is admissibility
of the original representation. -/
theorem finiteLength_isAdmissible_of_continuousMulEquiv
    {G : Type uG} [Group G] [TopologicalSpace G] {H : Type uH} [Group H] [TopologicalSpace H]
    (e : H ≃ₜ* G)
    (h : ∀ B : SmoothRep.{0, uH, uV} ℂ H, B.HasFiniteLength → B.IsAdmissible)
    (A : SmoothRep.{0, uG, uV} ℂ G) (hA : A.HasFiniteLength) : A.IsAdmissible := by
  let B : SmoothRep.{0, uH, uV} ℂ H :=
    SmoothRep.of (A.representation.comp e.toMonoidHom)
      (isSmooth_comp e.toMonoidHom e.continuous A.isSmooth)
  have hB : B.HasFiniteLength :=
    isFiniteLength_asModule_comp_of_surjective A.representation e.toMonoidHom e.surjective hA
  exact (isAdmissible_comp_continuousMulEquiv_iff A.representation e).mp (h B hB)

/-- **Finite length implies admissible for every dynamic Levi `Z(χ)(F)`** (Renard VI.6.3,
the direction "finite length ⇒ admissible", applied to the Levi). For every nonarchimedean
local field `F`, every connected reductive `G` over `F` and every cocharacter `χ`, every
finite-length smooth complex representation of the actual subgroup `Z(χ)(F) ≤ G(F)`, with the
subspace topology of `rationalPointTopology F G.X`, is admissible. -/
theorem dynamicLeviFiniteLengthAdmissible :
    DynamicLeviFiniteLengthAdmissibleStatement.{u, uV} := by
  intro F _ _ _ _ G hG χ
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (RationalPoint F G.X) := rationalPointTopology F G.X
  have hM : IsConnectedReductive (Dynamic.Affine.centralizerScheme χ) :=
    dynamicCentralizerReductive F G hG χ _ (Dynamic.Affine.centralizerHom χ)
      (Dynamic.Affine.isClosedSubgroup_centralizerHom χ)
      (Dynamic.Affine.isRepresentedBy_centralizerHom χ)
  have := hM.isAffineHom
  have : IsAffine (Dynamic.Affine.centralizerScheme χ).X.left :=
    isAffine_of_isAffineHom (Dynamic.Affine.centralizerScheme χ).X.hom
  let : TopologicalSpace (RationalPoint F (Dynamic.Affine.centralizerScheme χ).X) :=
    rationalPointTopology F (Dynamic.Affine.centralizerScheme χ).X
  exact finiteLength_isAdmissible_of_continuousMulEquiv
    (rationalPointSubgroupHomeomorph F (Dynamic.centralizer χ)
      (Dynamic.Affine.centralizerHom χ) (Dynamic.Affine.isRepresentedBy_centralizerHom χ)
      (Dynamic.Affine.isClosedSubgroup_centralizerHom χ))
    (rationalPointsFiniteLengthAdmissible.{u, uV} F (Dynamic.Affine.centralizerScheme χ) hM)

end Langlands.Aubert.General
