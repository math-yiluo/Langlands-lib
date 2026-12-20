import Langlands.Endoscopy.SimultaneousTransfer.CentralBump
import Langlands.Endoscopy.SimultaneousTransfer.StableConvergence
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProper
import Langlands.Analysis.Local.QuotientMass

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme QuotientIntegration
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H.X.left] [IsAffine J.X.left] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ} (S : Stable E)

namespace Stable

/-- Keep the values of the first test on the nonzero set of the second. -/
def trim (f b : E.testSpace S.χ) : E.testSpace S.χ := by
  classical
  refine ⟨fun y => if b.val y = 0 then 0 else f.val y,
    f.property.1.comp₂ b.property.1 (fun a d => if d = 0 then 0 else a), ?_, ?_⟩
  · intro c y
    simp only [b.property.2.1, f.property.2.1, mul_eq_zero, Units.ne_zero, false_or]
    split <;> simp
  · obtain ⟨K, hK, h⟩ := b.property.2.2
    exact ⟨K, hK, fun y hy => h y fun he => hy (ite_eq_left he)⟩

/-- The projected point has just one contributing rational representative
and all its downstairs stabilizers fix the chosen lift. -/
def Isolated (R : Finset (Regular φ)) (p : Regular φ) : Prop :=
  ∀ q ∈ R, ∀ x : rationalPoints H,
    (rationalTwist θ).conj x (E.project q.val) = E.project p.val →
      q = p ∧ S.action.act x q.val = p.val

variable [IsAffineHom H.X.hom] [CharZero F]

omit [LocallyOfFiniteType J.X.hom] in
private theorem avoid (R : Finset (Regular φ)) (p : Regular φ) (sep : S.Isolated R p)
    (f : E.testSpace S.χ) (hf : f.val p.val = 1) :
    ∃ V : Set (rationalPoints H), IsOpen V ∧ E.project p.val ∈ V ∧
      ∀ q ∈ R, ∀ x : rationalPoints H, E.project (S.action.act x q.val) ∈ V →
        q = p ∧ 0 < (f.val (S.action.act x q.val)).re := by
  classical
  let orbit := fun q : Regular φ => cosetOrbit (rationalTwist θ) (E.project q.val) (S.projection q).le
  let bad := fun q : Regular φ => {z | q ≠ p ∨
    (E.restriction S.χ S.action q (S.projection q) f z).re ≤ 0}
  let V := fun q => (orbit q '' bad q)ᶜ
  have ho (q) : IsOpen (V q) := by
    have proper : IsProperMap (orbit q) := semisimpleOrbitProper H E.downstairs.isConnectedReductive
      θ E.innerDown.finiteGeometricOuterOrder (E.project q.val) (S.projection q).toSemisimpleModel
      (S.projection q).le
    apply (proper.isClosedMap (bad q) ?_).isOpen_compl
    by_cases he : q = p
    · subst q
      simp only [bad, ne_eq, not_true_eq_false, false_or]
      have hc : Continuous (E.restriction S.χ S.action p (S.projection p) f) :=
        (leftQuotient_isOpenQuotientMap _).isQuotientMap.continuous_iff.mpr
          (E.continuous_restriction S.χ S.action p (S.projection p) f)
      exact isClosed_le (Complex.continuous_re.comp hc) continuous_const
    · simp [bad, he]
  refine ⟨⋂ q ∈ R, V q, isOpen_biInter_finset (fun q _ => ho q), ?_, ?_⟩
  · apply Set.mem_iInter₂.mpr
    intro q hq
    rintro ⟨z, hz, he⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    obtain ⟨eq, act⟩ := sep q hq x he
    change q ≠ p ∨ (f.val (S.action.act x q.val)).re ≤ 0 at hz
    rw [act, hf, Complex.one_re] at hz
    exact one_pos.not_ge (hz.resolve_left (not_not.mpr eq))
  · intro q hq x hx
    have h := Set.mem_iInter₂.mp hx q hq
    have h' : ¬ (q ≠ p ∨ (f.val (S.action.act x q.val)).re ≤ 0) :=
      fun hb => h ⟨Quotient.mk _ x, hb, (S.action.projects x q.val).symm⟩
    exact ⟨not_not.mp (not_or.mp h').1, lt_of_not_ge (not_or.mp h').2⟩

theorem peak (s : S.Converges) (R : Finset (Regular φ)) (p : Regular φ) (hp : p ∈ R)
    (sep : S.Isolated R p) (disc : sqrtDiscriminant θ (E.project p.val) ≠ 0)
    {U : Set (rationalPoints H)} (ho : IsOpen U) (hu : E.project p.val ∈ U) :
    ∃ g : E.testSpace S.χ, (∀ y, g.val y ≠ 0 → E.project y ∈ U) ∧
      S.normalized s p g ≠ 0 ∧ ∀ q ∈ R, q ≠ p → S.normalized s q g = 0 := by
  classical
  obtain ⟨f, hf, _⟩ := S.bump p.val ho hu
  obtain ⟨V, hv, hvp, h⟩ := S.avoid R p sep f hf
  obtain ⟨b, hb, hs⟩ := S.bump p.val (ho.inter hv) ⟨hu, hvp⟩
  let g := S.trim f b
  have val (y) : g.val y = if b.val y = 0 then 0 else f.val y := rfl
  refine ⟨g, fun y hy => (hs y fun he => hy ((val y).trans (ite_eq_left he))).1, ?_, ?_⟩
  · let a := E.restriction S.χ S.action p (S.projection p) g
    have hc : Continuous a := (leftQuotient_isOpenQuotientMap _).isQuotientMap.continuous_iff.mpr
      (E.continuous_restriction S.χ S.action p (S.projection p) g)
    have hi : Integrable a (S.measures p).ν := s p g
    have : (S.measures p).ν.IsOpenPosMeasure := (S.measures p).compat.isOpenPosMeasure
    have pos : 0 < ∫ z, (a z).re ∂(S.measures p).ν := by
      apply integral_pos_of_integrable_nonneg_nonzero (x := Quotient.mk _ (1 : rationalPoints H))
        (Complex.continuous_re.comp hc) hi.re
      · intro z
        obtain ⟨x, rfl⟩ := Quotient.exists_rep z
        change 0 ≤ (g.val (S.action.act x p.val)).re
        rw [val]
        split
        · simp
        · next ne => exact (h p hp x (hs _ ne).2).2.le
      · change (g.val (S.action.act 1 p.val)).re ≠ 0
        have h1 : S.action.act 1 p.val = p.val := by
          simpa [twistedSpace_conj_one] using S.action.lifted 1 p.val
        simp [h1, val, hb, hf]
    have hr : (∫ z, (a z).re ∂(S.measures p).ν) = (∫ z, a z ∂(S.measures p).ν).re :=
      integral_re hi
    rw [hr] at pos
    change sqrtDiscriminant θ (E.project p.val) * (∫ z, a z ∂(S.measures p).ν) ≠ 0
    exact mul_ne_zero disc fun e => by rw [e, Complex.zero_re] at pos; exact lt_irrefl _ pos
  · intro q hq ne
    have hz : E.restriction S.χ S.action q (S.projection q) g = 0 := by
      funext z
      obtain ⟨x, rfl⟩ := Quotient.exists_rep z
      change g.val (S.action.act x q.val) = 0
      rw [val, ite_eq_left (by by_contra nb; exact ne (h q hq x (hs _ nb).2).1)]
    change sqrtDiscriminant θ (E.project q.val) *
      (∫ z, E.restriction S.χ S.action q (S.projection q) g z ∂(S.measures q).ν) = 0
    simp [hz]

/-- Each chosen representative is isolated among *all* the rational
representatives of the prescribed stable classes, including its own. -/
structure Separated {I : Type v} (d p : I → Regular φ) : Prop where
  mem : ∀ i, p i ∈ (S.representatives (d i)).reps
  unique : ∀ i j, ∀ q ∈ (S.representatives (d j)).reps, ∀ x : rationalPoints H,
    (rationalTwist θ).conj x (E.project q.val) = E.project (p i).val →
      i = j ∧ q = p i ∧ S.action.act x q.val = (p i).val
  disc : ∀ i, sqrtDiscriminant θ (E.project (p i).val) ≠ 0

theorem interpolate (s : S.Converges) {I : Type v} [Fintype I] (d p : I → Regular φ)
    (sep : S.Separated d p) {U : Set (rationalPoints H)} (ho : IsOpen U)
    (hu : ∀ i, E.project (p i).val ∈ U) (b : I → ℂ) :
    ∃ g : E.testSpace S.χ, (∀ y, g.val y ≠ 0 → E.project y ∈ U) ∧
      ∀ i, (S.tests s).orbital (d i) g = b i := by
  classical
  let R := Finset.univ.biUnion fun i => (S.representatives (d i)).reps
  have inc (i) (q) (hq : q ∈ (S.representatives (d i)).reps) : q ∈ R :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq⟩
  have iso (i) : S.Isolated R (p i) := by
    intro q hq x hx
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hq
    exact (sep.unique i j q hj x hx).2
  choose f hf using fun i =>
    S.peak s R (p i) (inc i _ (sep.mem i)) (iso i) (sep.disc i) ho (hu i)
  let c := fun i => b i / S.normalized s (p i) (f i)
  refine ⟨∑ i, c i • f i, ?_, ?_⟩
  · intro y hy
    by_contra h
    apply hy
    rw [Submodule.coe_sum, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    have he : (f i).val y = 0 := by by_contra ne; exact h ((hf i).1 y ne)
    change c i • (f i).val y = 0
    rw [he, smul_zero]
  · intro i
    change (∑ q ∈ (S.representatives (d i)).reps, S.normalized s q) (∑ j, c j • f j) = b i
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_smul, LinearMap.sum_apply, Finset.sum_eq_single_of_mem (p i) (sep.mem i)
        (fun q hq hne => (hf i).2.2 q (inc i q hq) hne), smul_eq_mul]
      exact div_mul_cancel₀ _ (hf i).2.1
    · intro j _ hji
      rw [map_smul, LinearMap.sum_apply, Finset.sum_eq_zero, smul_zero]
      intro q hq
      apply (hf j).2.2 q (inc i q hq)
      intro he
      apply hji
      exact (sep.unique j i q hq 1 (by rw [twistedSpace_conj_one, he])).1
    · simp

end Stable
end Langlands.Endoscopy.SimultaneousTransfer
