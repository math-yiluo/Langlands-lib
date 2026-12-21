import Langlands.Endoscopy.SimultaneousTransfer.StableInterpolation

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme QuotientIntegration
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v
variable {F : Type u} [Field F] {H J : GroupScheme (Spec (CommRingCat.of F))}
  {θ : H ≅ H} {φ : J ≅ J} (E : Auxiliary θ φ)

/-- Equality of the rational twisted orbits of the projections of two lifts. -/
def Auxiliary.sameOrbit (q p : Regular φ) : Prop :=
  ∃ x, (rationalTwist θ).conj x (E.project q.val) = E.project p.val

namespace Stable
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine H.X.left] [IsAffine J.X.left] [LocallyOfFiniteType H.X.hom]
  {E} (S : Stable E)

/-- The central character is trivial on the stabilizer of the geometric class. -/
def Admissible (d : Regular φ) : Prop :=
  ∀ c, geometricConjugate φ (E.includeCenter c * d.val) d.val → ((S.χ c)⁻¹ : ℂˣ).val = 1

private theorem lift_collision {d e q p : Regular φ}
    (hq : q ∈ (S.representatives d).reps) (hp : p ∈ (S.representatives e).reps)
    (x : rationalPoints H) (hx : (rationalTwist θ).conj x (E.project q.val) = E.project p.val) :
    ∃ c, E.includeCenter c * S.action.act x q.val = p.val ∧
      geometricConjugate φ (E.includeCenter c * d.val) e.val := by
  have he : E.project (S.action.act x q.val) = E.project p.val :=
    (S.action.projects x q.val).trans hx
  have hk : p.val * (S.action.act x q.val)⁻¹ ∈ E.project.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
  rw [S.action.kernel] at hk
  obtain ⟨c, hc⟩ := hk
  have eq : E.includeCenter c * S.action.act x q.val = p.val := by
    rw [hc, inv_mul_cancel_right]
  refine ⟨c, eq, ?_⟩
  obtain ⟨y, rfl⟩ := S.action.surjective x
  rw [S.action.lifted] at eq
  have h := (geometricConjugate_conj ((S.representatives d).stable q hq) y).translate E c
  rw [eq] at h
  exact h.trans ((S.representatives e).stable p hp).symm

variable [IsAffineHom H.X.hom] [CharZero F] [LocallyOfFiniteType J.X.hom]

private theorem separate_orbits (s : S.Converges) {d p : Regular φ}
    (hd : S.Admissible d) (hp : p ∈ (S.representatives d).reps)
    (R : Finset (Regular φ)) :
    ∃ g : E.testSpace S.χ, S.normalized s p g ≠ 0 ∧
      ∀ q ∈ R, ¬ E.sameOrbit q p → S.normalized s q g = 0 := by
  classical
  obtain ⟨f, hf, _⟩ := S.bump p.val isOpen_univ (Set.mem_univ _)
  let orbit := fun q : Regular φ => cosetOrbit (rationalTwist θ) (E.project q.val) (S.projection q).le
  have proper (q) : IsProperMap (orbit q) := semisimpleOrbitProper H E.downstairs.isConnectedReductive
    θ E.innerDown.finiteGeometricOuterOrder (E.project q.val) (S.projection q).toSemisimpleModel
    (S.projection q).le
  let bad := {z | (E.restriction S.χ S.action p (S.projection p) f z).re ≤ 0}
  have hb : IsClosed bad := by
    have hc : Continuous (E.restriction S.χ S.action p (S.projection p) f) :=
      (leftQuotient_isOpenQuotientMap _).isQuotientMap.continuous_iff.mpr
        (E.continuous_restriction S.χ S.action p (S.projection p) f)
    exact isClosed_le (Complex.continuous_re.comp hc) continuous_const
  have good : E.project p.val ∈ (orbit p '' bad)ᶜ := by
    rintro ⟨z, hz, he⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    obtain ⟨c, hc, ht⟩ := S.lift_collision hp hp x he
    have eq := f.property.2.1 c (S.action.act x p.val)
    rw [hc, hf, hd c ht, one_mul] at eq
    change (f.val (S.action.act x p.val)).re ≤ 0 at hz
    rw [← eq, Complex.one_re] at hz
    exact one_pos.not_ge hz
  let A := R.filter fun q => ¬ E.sameOrbit q p
  let U := ⋂ q ∈ A, (Set.range (orbit q))ᶜ
  have ho : IsOpen U := isOpen_biInter_finset fun q _ =>
    (proper q).isClosedMap.isClosed_range.isOpen_compl
  have hu : E.project p.val ∈ U := by
    apply Set.mem_iInter₂.mpr
    intro q hq
    rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    exact (Finset.mem_filter.mp hq).2 ⟨x, hz⟩
  obtain ⟨b, hbp, hs⟩ := S.bump p.val
    (ho.inter ((proper p).isClosedMap bad hb).isOpen_compl) ⟨hu, good⟩
  let g := S.trim f b
  have val (y) : g.val y = if b.val y = 0 then 0 else f.val y := rfl
  refine ⟨g, ?_, ?_⟩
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
        · next ne =>
          exact le_of_not_gt fun h =>
            (hs _ ne).2 ⟨Quotient.mk _ x, h.le, (S.action.projects x p.val).symm⟩
      · change (g.val (S.action.act 1 p.val)).re ≠ 0
        have h1 : S.action.act 1 p.val = p.val := by
          simpa [twistedSpace_conj_one] using S.action.lifted 1 p.val
        simp [h1, val, hbp, hf]
    have hr : (∫ z, (a z).re ∂(S.measures p).ν) = (∫ z, a z ∂(S.measures p).ν).re :=
      integral_re hi
    rw [hr] at pos
    change sqrtDiscriminant θ (E.project p.val) * (∫ z, a z ∂(S.measures p).ν) ≠ 0
    exact mul_ne_zero (E.discriminant_ne_zero p) fun e => by
      rw [e, Complex.zero_re] at pos
      exact lt_irrefl _ pos
  · intro q hq ne
    have hz : E.restriction S.χ S.action q (S.projection q) g = 0 := by
      funext z
      obtain ⟨x, rfl⟩ := Quotient.exists_rep z
      change g.val (S.action.act x q.val) = 0
      rw [val, ite_eq_left]
      by_contra nb
      exact Set.mem_iInter₂.mp (hs _ nb).1 q (Finset.mem_filter.mpr ⟨hq, ne⟩)
        ⟨Quotient.mk _ x, (S.action.projects x q.val).symm⟩
    change sqrtDiscriminant θ (E.project q.val) *
      (∫ z, E.restriction S.χ S.action q (S.projection q) g z ∂(S.measures q).ν) = 0
    simp [hz]

variable {I : Type v}

/-- A nonzero stable sum on an admissible class, vanishing on a finite
family of classes unrelated to it by rational central translation. -/
theorem class_peak (coh : S.Coherent) (s : S.Converges) [Finite I]
    (d : I → Regular φ) (i : I) (hi : S.Admissible (d i)) :
    ∃ f : E.testSpace S.χ, (S.tests s).orbital (d i) f ≠ 0 ∧
      ∀ j, ¬ (E.rowSetoid d).r j i → (S.tests s).orbital (d j) f = 0 := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let R := Finset.univ.biUnion fun j => (S.representatives (d j)).reps
  have inc (j) (q) (hq : q ∈ (S.representatives (d j)).reps) : q ∈ R :=
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hq⟩
  obtain ⟨p, hp, _⟩ := (S.representatives (d i)).covers (d i).val
    ⟨1, twistedSpace_conj_one _ _⟩
  obtain ⟨g, hg, hz⟩ := S.separate_orbits s hi hp R
  have eq (j) : (S.tests s).orbital (d j) g =
      ∑ q ∈ (S.representatives (d j)).reps, S.normalized s q g := by
    change (∑ q ∈ (S.representatives (d j)).reps, S.normalized s q) g = _
    rw [LinearMap.sum_apply]
  refine ⟨g, ?_, ?_⟩
  · let A := (S.representatives (d i)).reps.filter fun q => E.sameOrbit q p
    have mem : p ∈ A := Finset.mem_filter.mpr ⟨hp, 1, twistedSpace_conj_one _ _⟩
    have sum : (S.tests s).orbital (d i) g = ∑ _q ∈ A, S.normalized s p g := by
      unfold A
      rw [eq, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q hq
      split
      · next h =>
        obtain ⟨x, hx⟩ := h
        obtain ⟨c, hc, ht⟩ := S.lift_collision hq hp x hx
        have e := S.normalized_translate coh s q p c x hc
        rw [hi c ht, one_smul] at e
        rw [e]
      · next h => exact hz q (inc i q hq) h
    rw [sum, Finset.sum_const, nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast (Finset.card_pos.mpr ⟨p, mem⟩).ne') hg
  · intro j hj
    rw [eq]
    apply Finset.sum_eq_zero
    intro q hq
    apply hz q (inc j q hq)
    rintro ⟨x, hx⟩
    obtain ⟨c, _, ht⟩ := S.lift_collision hq hp x hx
    exact hj ⟨c, ht⟩

theorem orbital_ne_zero_iff (coh : S.Coherent) (s : S.Converges) (d : Regular φ) :
    (S.tests s).orbital d ≠ 0 ↔ S.Admissible d := by
  constructor
  · intro hn c hc
    have eq := stableCovariance H J θ φ E S coh s d d c hc
      (S.representatives d) (S.representatives d)
    change (S.tests s).orbital d = ((S.χ c)⁻¹ : ℂˣ).val • (S.tests s).orbital d at eq
    exact (smul_left_injective ℂ hn) (eq.symm.trans (one_smul _ _).symm)
  · intro h
    obtain ⟨f, hf, _⟩ := S.class_peak coh s (fun _ : Unit => d) () h
    exact fun hz => hf (DFunLike.congr_fun hz f)

/-- All finite stable interpolation relations are central character relations. -/
theorem finite_range (coh : S.Coherent) (s : S.Converges) [Finite I]
    (d : I → Regular φ) (b : I → ℂ) :
    (∃ g : E.testSpace S.χ, ∀ i, (S.tests s).orbital (d i) g = b i) ↔
      ∀ i j c, geometricConjugate φ (E.includeCenter c * (d i).val) (d j).val →
        b j = ((S.χ c)⁻¹ : ℂˣ).val * b i := by
  classical
  constructor
  · rintro ⟨g, hg⟩ i j c hc
    rw [← hg i, ← hg j]
    exact DFunLike.congr_fun (stableCovariance H J θ φ E S coh s (d i) (d j) c hc
      (S.representatives _) (S.representatives _)) g
  intro cov
  let Q := Quotient (E.rowSetoid d)
  let a : Q → I := Quotient.out
  let : Fintype Q := Fintype.ofFinite Q
  let L : Q → E.testSpace S.χ →ₗ[ℂ] ℂ := fun i => (S.tests s).orbital (d (a i))
  have pick (i : Q) : ∃ f : E.testSpace S.χ, L i f = b (a i) ∧
      ∀ j : Q, j ≠ i → L j f = 0 := by
    by_cases hi : b (a i) = 0
    · exact ⟨0, (map_zero _).trans hi.symm, fun _ _ => map_zero _⟩
    have adm : S.Admissible (d (a i)) := fun c hc =>
      mul_right_cancel₀ hi ((cov _ _ c hc).symm.trans (one_mul _).symm)
    obtain ⟨f, hf, hz⟩ := S.class_peak coh s (d ∘ a) i adm
    refine ⟨(b (a i) / L i f) • f, ?_, ?_⟩
    · rw [map_smul, smul_eq_mul]
      exact div_mul_cancel₀ _ hf
    · intro j hj
      have ne : ¬ (E.rowSetoid (d ∘ a)).r j i := by
        intro h
        have he : Quotient.mk (E.rowSetoid d) (a j) = Quotient.mk (E.rowSetoid d) (a i) :=
          Quotient.sound h
        exact hj ((Quotient.out_eq j).symm.trans (he.trans (Quotient.out_eq i)))
      rw [map_smul, show L j f = 0 from hz j ne, smul_zero]
  choose f hf hz using pick
  let g := ∑ j, f j
  have hg (j : Q) : (S.tests s).orbital (d (a j)) g = b (a j) := by
    change L j (∑ k, f k) = _
    rw [map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
      (fun k _ h => hz k j (Ne.symm h)), hf]
  refine ⟨g, fun i => ?_⟩
  let j : Q := Quotient.mk (E.rowSetoid d) i
  have rel : (E.rowSetoid d).r (a j) i := Quotient.exact (Quotient.out_eq j)
  obtain ⟨c, hc⟩ := rel
  rw [cov _ _ c hc, ← hg j]
  exact DFunLike.congr_fun (stableCovariance H J θ φ E S coh s (d (a j)) (d i) c hc
    (S.representatives _) (S.representatives _)) g

end Stable
end Langlands.Endoscopy.SimultaneousTransfer
