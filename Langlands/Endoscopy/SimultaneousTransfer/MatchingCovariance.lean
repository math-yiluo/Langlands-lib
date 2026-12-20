import Langlands.Endoscopy.SimultaneousTransfer.MatchingRows
import Langlands.Endoscopy.SimultaneousTransfer.OrbitProperCriterion
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.Endoscopy.Weighted.MatchingFibresCount

/-! # Independence and central covariance of matching rows -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy

open Weighted.MatchingFibresCount

/-- Two transversals give the same finite sum when the summands agree on
conjugate pairs. The common locus may be empty. -/
theorem Weighted.MatchingRepresentatives.sum_congr
    {G X I J M : Type*} [Group G] [Fintype I] [Fintype J] [AddCommMonoid M]
    {B : TwistedSpace G X} {H : Subgroup G} {s t : Set X} {p : I → X} {q : J → X}
    (R : Weighted.MatchingRepresentatives B H s p)
    (T : Weighted.MatchingRepresentatives B H t q) (hst : s = t)
    (f : I → M) (g : J → M) (h : ∀ i j, B.IsConjugate H (p i) (q j) → g j = f i) :
    ∑ j, g j = ∑ i, f i := by
  subst t
  choose r hr using fun j => R.covers _ (T.mem j)
  refine Fintype.sum_bijective r ⟨?_, ?_⟩ g f (fun j => h _ _ (hr j))
  · intro j k he
    apply T.separates
    exact isConjugate_trans B (isConjugate_symm B (hr j)) (he.symm ▸ hr k)
  · intro i
    obtain ⟨j, hj⟩ := T.covers _ (R.mem i)
    exact ⟨j, R.separates _ _ (isConjugate_trans B (hr j) hj)⟩

namespace SimultaneousTransfer

open Langlands.GroupScheme
open scoped PointInstances

/-- Conjugation identifies the cosets counted by the component index as soon
as it restricts to the given bijection of the two subgroups. -/
theorem componentIndex_conj {A X : Type*} [Group A] (B : TwistedSpace A X)
    (p : X) (g : A) {U V : Subgroup A} (e : U ≃ V)
    (he : ∀ a, (e a).val = g⁻¹ * a.val * g) :
    componentIndex V (B.centralizer (B.conj g p)) = componentIndex U (B.centralizer p) := by
  let c := MulAut.conj g
  have h (a : U) : c (e a).val = a.val := by
    simp [c, he, mul_assoc]
  have hv (x : A) : x ∈ V ↔ c x ∈ U := by
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := e.surjective ⟨x, hx⟩
      have hx' := h a
      rw [ha] at hx'
      exact hx'.symm ▸ a.property
    · intro hx
      have hx' : (e ⟨c x, hx⟩).val = x := c.injective (h _)
      exact hx' ▸ (e ⟨c x, hx⟩).property
  let z : B.centralizer (B.conj g p) ≃ B.centralizer p :=
    c.toEquiv.subtypeEquiv fun x => by
      change B.conj x (B.conj g p) = B.conj g p ↔ g * x * g⁻¹ ∈ B.centralizer p
      rw [← B.conj_mul, TwistedSpace.conj_eq_conj_iff]
  refine Nat.card_congr (Quotient.congr z ?_)
  intro x y
  rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
  change y.val * x.val⁻¹ ∈ V ↔ c y.val * (c x.val)⁻¹ ∈ U
  rw [hv, map_mul, map_inv]

universe u
variable {F : Type u} [Field F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {N : NormData α θ} {E : Auxiliary θ φ}

/-- The transfer factor takes values in the units on its defining locus. -/
theorem NormData.extend_ne_zero_iff (Δ : N.Pairs E → ℂˣ) (δ : Regular φ) (p : rationalPoints G) :
    N.extend E Δ δ p ≠ 0 ↔ p ∈ N.locus E δ := by
  unfold NormData.extend
  split <;> simp [*]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {D : Source α} {S : Stable E}

/-- Stable conjugacy after a central translation leaves the source locus unchanged. -/
theorem Factors.locus_eq (A : Factors N D S) (δ ε : Regular φ) (c : rationalPoints E.C.toGrp)
    (hc : geometricConjugate φ (E.includeCenter c * δ.val) ε.val) :
    N.locus E δ = N.locus E ε := by
  ext p
  have h := A.law δ ε c hc 1 p
  rw [conj_one, map_one, Units.val_one, mul_one] at h
  rw [← NormData.extend_ne_zero_iff A.Δ, ← NormData.extend_ne_zero_iff A.Δ, h]
  exact (mul_ne_zero_iff_left (Units.ne_zero (S.χ c)⁻¹)).symm

/-- With coherent measures the index is constant along a rational orbit,
while its normalized orbital form transforms by the inverse character. -/
theorem Source.index_normalized_conj (coh : D.Coherent) (law : OrbitalCharacterStatement.{u,u})
    (h : D.Converges) (p q : Regular α) (g : rationalPoints G)
    (hg : (rationalTwist α).conj g p.val = q.val) :
    D.index q = D.index p ∧ D.normalized h q = ((D.ω g)⁻¹ : ℂˣ).val • D.normalized h p := by
  obtain ⟨q, hq⟩ := q
  change (rationalTwist α).conj g p.val = q at hg
  subst q
  let t : Regular α := ⟨_, hq⟩
  obtain ⟨e, he, hp⟩ := coh p t g rfl
  refine ⟨componentIndex_conj (rationalTwist α) p.val g e.toEquiv he, ?_⟩
  apply LinearMap.ext
  intro f
  change sqrtDiscriminant α ((rationalTwist α).conj g p.val) *
      orbital (rationalTwist α) t.val (D.le t) (D.neutral t) D.ω f =
    ((D.ω g)⁻¹ : ℂˣ).val * (sqrtDiscriminant α p.val *
      orbital (rationalTwist α) p.val (D.le p) (D.neutral p) D.ω f)
  have horb := (law (rationalTwist α) _ g _ _ (D.le p) (D.le t) D.dg
    (D.neutral p) (D.neutral t) e he hp D.ω f).1
  rw [sqrtDiscriminant_conj, horb, mul_left_comm]

/-- The rational source character cancels between factor and orbital form,
leaving the inverse auxiliary character on the whole matching row. -/
theorem matchingCovariance : MatchingCovarianceStatement.{u} := by
  intro law F _ _ _ _ _ G H J _ _ _ _ _ _ _ _ α θ φ N D E S A coh h k R T δ ε c hc
  change Finsupp.linearCombination ℂ (D.normalized h) (A.coeff ε.val (T ε)) =
    ((S.χ c)⁻¹ : ℂˣ).val • Finsupp.linearCombination ℂ (D.normalized h) (A.coeff δ.val (R δ))
  simp only [Factors.coeff, map_sum, Finsupp.linearCombination_single, Finset.smul_sum]
  rw [← Finset.sum_coe_sort, ← Finset.sum_coe_sort (s := (R δ).reps)]
  refine (R δ).classes.sum_congr (T ε).classes (A.locus_eq δ.val ε.val c hc) _ _ ?_
  rintro p q ⟨g, _, hg⟩
  have hΔ := A.law δ.val ε.val c hc g p.val.val
  rw [hg] at hΔ
  obtain ⟨hi, ho⟩ := Source.index_normalized_conj coh.source law h p.val q.val g hg
  rw [hΔ, hi, ho, smul_smul, smul_smul]
  congr 1
  conv_rhs => rw [← one_mul (_ * _), ← Units.mul_inv (D.ω g)]
  ring

end SimultaneousTransfer
end Langlands.Endoscopy
