import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FourierZeroExtensionInputs
import Langlands.Correspondence.Laumon.OriginCompletionComparison
import Langlands.Correspondence.Laumon.FieldMonodromyEmbedding
import Langlands.Correspondence.Laumon.UnramifiedCompletionSwan
import Langlands.Correspondence.Laumon.BoundaryMonodromyRestriction

/-!
# A lisse sheaf tame at `0` has Swan conductor `0` at the origin

This module proves `TameZeroSwanStatement` (Laumon 1987, (2.1.4), p. 154): if a lisse sheaf `F`
on `𝔾_m` over a finite field `k` is tame at `0` (`IsTameLisseAt k ℓ .zero F`, a condition on the
henselian end field `endField k`), then its Swan conductor `lissePointSwan` at the origin of the
affine line vanishes.

`completionSwan_origin_eq_zero` shows that the Swan conductor `completionSwan` computed with any
completion choice `c` at the origin, with completion datum `D = c.datum`, vanishes. A
representation on which wild inertia acts trivially has Swan conductor `0`
(`ladicSwan_eq_zero_of_wildInertia`). The local monodromy at the place of `c` is the generic
monodromy restricted to the decomposition group (`boundaryMonodromyRestrictionEquiv`). For `σ`
in the wild inertia of the completion, the embedding `j` of
`exists_sepClosure_hom_endWildInertia` intertwines `D.φ(σ)` with an element `ρ` of
`endWildInertia k`, and `ρ` acts trivially on the monodromy of the pullback of `F` to the end
field because `F` is tame at `0`. The point `Spec (endField k) → Spec K(A) → 𝔾_m` is
`puncturedEndToGm k .zero` (`specMap_originFunctionFieldHom_comp_curveGenericPoint`), so
`fieldMonodromy_eq_one_of_embedding` carries the triviality back to `D.φ(σ)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.Ramification.Local (localWildInertia)

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

/-- **The Swan conductor at a completion choice at the origin.** If the lisse sheaf `F` on `𝔾_m`
is tame at `0`, the Swan conductor of its local monodromy computed with any completion choice
`c` at the origin vanishes: the wild inertia of the completion acts trivially, through an element
of `endWildInertia k` given by `exists_sepClosure_hom_endWildInertia`. -/
theorem completionSwan_origin_eq_zero {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime]
    (c : PointCompletionChoice (affineLine k) (originPoint k))
    (F : ProEtale.LisseSheaf ℓ (gmOpen k)) (hF : IsTameLisseAt k ℓ .zero F) :
    completionSwan (gmOpen k) ℓ F c.datum = 0 := by
  obtain ⟨j, hj, hw⟩ := exists_sepClosure_hom_endWildInertia c
  unfold completionSwan
  apply ladicSwan_eq_zero_of_wildInertia
  intro g hg
  have hσ : c.datum.φ.symm g ∈ localWildInertia (LaurentSeries c.datum.κ)
      (SeparableClosure (LaurentSeries c.datum.κ)) := hg
  have hw' := hw _ hσ
  obtain ⟨ρ, hρ, hρj⟩ := hw'
  refine FiniteRepresentation.representation_eq_one_of_equiv_restrict
    (boundaryMonodromyRestrictionEquiv (affineLine k) (gmOpen k) ℓ c.W F c.Q) ?_
  let : Algebra (affineLine k).functionField (endField k) := (originFunctionFieldHom k).toAlgebra
  let : Algebra (affineLine k).functionField (endGenericClosure k) :=
    ((algebraMap (endField k) (endGenericClosure k)).comp (originFunctionFieldHom k)).toAlgebra
  have : IsScalarTower (affineLine k).functionField (endField k) (endGenericClosure k) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ι : SeparableClosure (affineLine k).functionField →ₐ[(affineLine k).functionField]
      endGenericClosure k := { j with commutes' := hj }
  have hg' : ∀ x, j (g x) = ρ (j x) := by
    intro x
    have h1 := hρj x
    rw [c.datum.φ.apply_symm_apply g] at h1
    exact h1
  have hστ : ∀ x, ι ((g.restrictScalars (affineLine k).functionField) x) = ρ (ι x) := hg'
  have e : Spec.map (CommRingCat.ofHom (algebraMap (affineLine k).functionField (endField k))) ≫
      curveGenericPoint (affineLine k) (gmOpen k) = puncturedEndToGm k .zero :=
    specMap_originFunctionFieldHom_comp_curveGenericPoint k
  change fieldMonodromy ℓ (affineLine k).functionField
    (SeparableClosure (affineLine k).functionField)
    (F.upperStar ℓ (curveGenericPoint (affineLine k) (gmOpen k)))
    (g.restrictScalars (affineLine k).functionField) = 1
  refine fieldMonodromy_eq_one_of_embedding (L := endField k) F _ ι _ ρ hστ ?_
  rw [e]
  exact LinearMap.ext (hF ρ hρ)

/-- **Tame at `0` means Swan conductor `0`** (`TameZeroSwanStatement`; Laumon 1987, (2.1.4),
p. 154). The rational point `0` is the origin (`fourierPoint_zero`), and the Swan conductor
`lissePointSwan` there is `completionSwan` for a chosen completion choice, or `0` if there is
none. -/
theorem tameZeroSwan : TameZeroSwanStatement.{u} := by
  intro k _ _ ℓ _ _ F hF
  rw [fourierPoint_zero]
  unfold lissePointSwan
  split_ifs with h
  · exact completionSwan_origin_eq_zero h.some F hF
  · rfl

end Langlands.Henniart.Laumon
