import Langlands.Algebra.CentralSimpleScalarExtension
import Langlands.BaseChange.Unitary.SimilitudeGlobalRealizationAlgebra
import Langlands.BaseChange.Unitary.SimilitudeGlobalRealizationGroup
import Langlands.BaseChange.Unitary.SimilitudeFiniteWeakApproximationStatement
import Langlands.GroupScheme.AffinePointTopologicalGroup

/-!
# Weak approximation in the realized similitude groups

The scalar-extended involution acts nontrivially on the quadratic center. The finite-place
approximation hypothesis applies to each of the two algebra models, and rational and local
point maps transport it across the base-change isomorphism.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open _root_.Algebra
open NumberField hiding FinitePlace
open Langlands.GroupScheme Langlands.Global Langlands.Shimura
open Langlands.Global.AdelicFunctoriality
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

private theorem finitePointWeakApproximation_of_iso
    {k : Type} [Field k] [NumberField k]
    {G H : GroupScheme (Spec (CommRingCat.of k))} (e : G ≅ H)
    (h : HasFinitePointWeakApproximation k G) : HasFinitePointWeakApproximation k H := by
  intro S
  let eS := Homeomorph.piCongrRight fun v : S =>
    GroupScheme.affinePointsIsoHomeomorph e (CommAlgCat.of k (FiniteCompletion k v.val))
  let p : RationalGroupPoints k H ≃* RationalGroupPoints k G :=
    GroupScheme.isoPointsEquiv e.symm _
  let q := fun g : RationalGroupPoints k G => fun v : S =>
    AdelicGroupPoints.atFinitePlace k G v.val (AdelicGroupPoints.rational k G g)
  have hd : DenseRange ((eS ∘ q) ∘ p) := by
    rw [DenseRange, Set.range_comp, p.surjective.range_eq, Set.image_univ]
    exact eS.surjective.denseRange.comp (h S) eS.continuous
  convert hd using 1
  funext x v
  change AdelicGroupPoints.atPlace k H (.inr v.val) (AdelicGroupPoints.rational k H x) =
    G.affinePointsTarget e.hom _ (AdelicGroupPoints.atPlace k G (.inr v.val)
      (AdelicGroupPoints.rational k G (p x)))
  rw [← AdelicGroupPoints.atPlace_map k G e.hom]
  congr 1
  have he := DFunLike.congr_fun (AdelicGroupPoints.rational_naturality k G e.hom) (p x)
  exact (congrArg (AdelicGroupPoints.rational k H) (p.symm_apply_apply x).symm).trans he

section Center

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [Algebra k L] [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]

attribute [local instance] Algebra.TensorProduct.rightAlgebra unitaryExtendedCenterAlgebra

omit [NumberField k] in
/-- The extended involution acts on the extended center by tensoring the CM conjugation. -/
theorem unitaryExtendedCenter_conjugation (s : SecondKindInvolution k M B)
    (z : L ⊗[k] M) :
    (s.involution.baseChange L) (algebraMap (L ⊗[k] M) (L ⊗[k] B) z) =
      algebraMap (L ⊗[k] M) (L ⊗[k] B)
        ((Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) (cmConjugation k M)) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
      change (s.involution.baseChange L)
          (algebraMap (L ⊗[k] M) (L ⊗[k] B) (x ⊗ₜ[k] y)) =
        algebraMap (L ⊗[k] M) (L ⊗[k] B) (x ⊗ₜ[k] cmConjugation k M y)
      simp only [unitaryExtendedCenterAlgebra_tmul, AlgebraInvolution.baseChange_tmul, s.onCenter]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The tensor extension of CM conjugation is nontrivial. -/
theorem unitaryExtendedCenter_conjugation_nontrivial :
    ∃ z : L ⊗[k] M,
      (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) (cmConjugation k M)) z ≠ z := by
  by_contra! h
  apply cmConjugation_ne_one k M
  ext y
  exact Algebra.TensorProduct.includeRight_injective (algebraMap k L).injective (h (1 ⊗ₜ[k] y))

end Center

section Approximation

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  [FiniteDimensional M B] [Algebra.IsCentral M B] [IsSimpleRing B]

attribute [local instance] Algebra.TensorProduct.rightAlgebra unitaryExtendedCenterAlgebra

set_option maxHeartbeats 600000 in
/-- Finite weak approximation holds for the actual group and its cyclic base change
under the finite weak approximation theorem for second-kind involutions. -/
theorem similitudeGlobalRealization_weakApproximation
    (W : SimilitudeFiniteWeakApproximationStatement) (hcm : IsField (L ⊗[k] M))
    (hdiv : ∀ x : L ⊗[k] B, x ≠ 0 → IsUnit x) (s : SecondKindInvolution k M B)
    {d : ℕ} (b : Module.Basis (Fin d) k B) :
    HasFinitePointWeakApproximation k (globalSimilitudeGroup b s.involution) ∧
      HasFinitePointWeakApproximation L (extendedSimilitudeGroup b s.involution L) := by
  have hc : ∃ z, cmConjugation k M z ≠ z := by
    by_contra! h
    exact cmConjugation_ne_one k M (AlgEquiv.ext h)
  refine ⟨W k M B (cmConjugation k M) s.involution hc s.onCenter d b, ?_⟩
  let : Field (L ⊗[k] M) := hcm.toField
  let : IsScalarTower L (L ⊗[k] M) (L ⊗[k] B) := unitaryExtendedCenterTower
  let : IsQuadraticExtension L (L ⊗[k] M) :=
    ⟨by rw [Module.finrank_baseChange, IsQuadraticExtension.finrank_eq_two]⟩
  let e := unitaryExtendedCenterEquiv (k := k) (M := M) (L := L) (B := B)
  let : FiniteDimensional (L ⊗[k] M) (L ⊗[k] B) :=
    Module.Finite.of_surjective e.toLinearMap e.surjective
  let : Algebra.IsCentral (L ⊗[k] M) ((L ⊗[k] M) ⊗[M] B) :=
    Langlands.CentralSimple.isCentral_baseChange M B (L ⊗[k] M)
  let : Algebra.IsCentral (L ⊗[k] M) (L ⊗[k] B) :=
    Algebra.IsCentral.of_algEquiv (L ⊗[k] M) ((L ⊗[k] M) ⊗[M] B) (L ⊗[k] B) e
  let : Nontrivial (L ⊗[k] B) :=
    (Algebra.TensorProduct.includeRight_injective (B := B) (algebraMap k L).injective).nontrivial
  let : DivisionRing (L ⊗[k] B) :=
    DivisionRing.ofIsUnitOrEqZero fun x => (eq_or_ne x 0).symm.imp_left (hdiv x)
  let c := Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) (cmConjugation k M)
  have hcL : ∃ z, c z ≠ z := unitaryExtendedCenter_conjugation_nontrivial
  have h := W L (L ⊗[k] M) (L ⊗[k] B) c (s.involution.baseChange L) hcL
    (unitaryExtendedCenter_conjugation s) d (b.baseChange L)
  exact finitePointWeakApproximation_of_iso (similitudeBaseChangeIso b s.involution).symm h

end Approximation

end Langlands.BaseChange.Unitary
