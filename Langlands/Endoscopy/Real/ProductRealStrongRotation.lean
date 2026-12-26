import Langlands.Endoscopy.Real.ProductRealChartMove
import Langlands.Endoscopy.Real.RealEllipticToralProof

/-! # The complex special orthogonal centralizer of a regular rotation -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology EllipticTransport EllipticPosition TorusCocycle
open EllipticFiltration
open EvenOrthogonal (Half det special)

variable {s : Shape} {m : ℕ} {d : ℝˣ} {z : PairSigns m} {e : Chart d z}
    (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e) {t : Coordinates s}

/-- Type D regular coordinates for which at most one pair of reciprocal
axes coalesces. The exceptional value can be either sign. -/
def StrongRotation (t : Coordinates s) : Prop :=
  denominator t ≠ 0 ∧ Set.Subsingleton {i | t i = (t i)⁻¹}

local notation "Axes" => EvenOrthogonal.Index m

private theorem exception_order (ht : StrongRotation t) :
    ∃ p : Equiv.Perm (Half m), ∀ i, t (chamberOrder hn (p i)) = (t (chamberOrder hn (p i)))⁻¹ →
      i = none := by
  by_cases h : ∃ i, t i = (t i)⁻¹
  · obtain ⟨i,hi⟩ := h
    obtain ⟨j,rfl⟩ := (chamberOrder hn).surjective i
    let p : Equiv.Perm (Half m) := Equiv.swap none j
    refine ⟨p, fun k hk => p.injective ?_⟩
    rw [show p none = j from Equiv.swap_apply_left _ _]
    exact (chamberOrder hn).injective (ht.2 hk hi)
  · exact ⟨1,fun _ hi => (h ⟨_,hi⟩).elim⟩

private theorem grade_eq_of_torus_eq (a : Points m)
    (hi : Function.Injective (traceCoord ∘ a)) (ha : ∀ i, a i = (a i)⁻¹ → i = none)
    (i j : Axes) (h : torus a i = torus a j) : grade i = grade j := by
  have he (k l : Half m) (hkl : a k = (a l)⁻¹) : grade (.inl k) = grade (.inr l) := by
    have e : k = l := hi (by simp only [Function.comp_apply,hkl,traceCoord_inv])
    subst l
    rw [ha k hkl]
    simp [EllipticFiltration.grade,EllipticWord.level]
  have hinj : Function.Injective a := fun _ _ hkl => hi (congrArg traceCoord hkl)
  rcases i with k|k <;> rcases j with l|l
  · rw [hinj (show a k = a l from Units.ext h)]
  · exact he k l (Units.ext h)
  · exact (he l k (Units.ext h.symm)).symm
  · rw [hinj (show a k = a l from inv_injective (Units.ext h))]

private theorem monomial_of_permuted_grades {Q : Matrix Axes Axes ℂ}
    (hi : EllipticFiltration.Isometry Q) (hd : Q.det = 1) (p : Equiv.Perm Axes)
    (hp : ∀ i, p i.swap = (p i).swap)
    (hg : ∀ i j, Q (p i) (p j) ≠ 0 → grade i = grade j) : Monomial 1 Q := by
  have hq : EllipticFiltration.Isometry (Q.submatrix p p) := by
    intro i j
    simp only [Matrix.submatrix_apply,hp]
    rw [Equiv.sum_comp p (fun k => Q k (p i) * Q k.swap (p j)),hi,← hp]
    simp only [p.injective.eq_iff]
  obtain ⟨a,ha⟩ := realEllipticToral m _ hq (by rw [Matrix.det_submatrix_equiv_self,hd]) hg
  refine ⟨a ∘ p.symm,fun i j => ?_⟩
  obtain ⟨i,rfl⟩ := p.surjective i
  obtain ⟨j,rfl⟩ := p.surjective j
  change Q (p i) (p j) = if p i = p j then (a (p.symm (p i))).val else 0
  simp only [p.symm_apply_apply,p.injective.eq_iff]
  exact ha i j

/-- Even with one self-inverse value, determinant one rules out exchanging
its two isotropic lines. All commuting special isometries are rotations. -/
theorem rotation_centralizer_iff (ht : StrongRotation t) (g : special m (complexUnit d)) :
    g.val * chartRotation hn E t = chartRotation hn E t * g.val ↔ g.val ∈ E.rotate.range := by
  constructor
  · intro hg
    obtain ⟨p,hp⟩ := exception_order hn ht
    let q : Equiv.Perm Axes := Equiv.sumCongr p p
    have hq (i : Axes) : q i.swap = (q i).swap := by cases i <;> rfl
    have hd : (inChart E g.val).det = 1 := by
      rw [inChart_det,show det m (complexUnit d) g.val = 1 from g.property,Units.val_one]
    have hi : Function.Injective (traceCoord ∘ ((t ∘ chamberOrder hn) ∘ p)) :=
      (traceCoord_injective ht.1).comp ((chamberOrder hn).injective.comp p.injective)
    have he (i : Axes) : torus ((t ∘ chamberOrder hn) ∘ p) i =
        torus (t ∘ chamberOrder hn) (q i) := by cases i <;> rfl
    have hm := monomial_of_permuted_grades (inChart_isometry E g.val) hd q hq (by
      intro i j hij
      apply grade_eq_of_torus_eq _ hi hp
      rw [he,he]
      exact (rotation_entry hn E hg _ _ hij).symm)
    obtain ⟨a,ha⟩ := diagonal_form (inChart_isometry E g.val) hm
    refine ⟨a,Subtype.ext (LinearEquiv.ext fun x => (coordinates E).injective ?_)⟩
    rw [EllipticTransport.rotate,← ha,inChart_apply,LinearEquiv.symm_apply_apply]
  · rintro ⟨a,ha⟩
    rw [← ha,chartRotation,← map_mul,← map_mul,mul_comm]

/-- Among regular rotations this condition is sharp. With both exceptional
signs present, the simultaneous exchange on their two planes commutes with
the given rotation but fails to commute with a general torus element. -/
theorem strongRotation_iff_abelian (ht : denominator t ≠ 0) :
    StrongRotation t ↔ ∀ g k : special m (complexUnit d),
      Commute g.val (chartRotation hn E t) → Commute k.val (chartRotation hn E t) →
        Commute g.val k.val := by
  constructor
  · intro hs g k hg hk
    obtain ⟨a,ha⟩ := (rotation_centralizer_iff hn E hs g).mp hg
    obtain ⟨b,hb⟩ := (rotation_centralizer_iff hn E hs k).mp hk
    rw [← ha,← hb]
    exact (Commute.all a b).map E.rotate
  intro h
  refine ⟨ht,?_⟩
  intro i hi j hj
  by_contra hij
  let v : Move s := (1,fun _ => false)
  let p := toggle i (toggle j v)
  have hp : t = act p t := act_toggle_of_inv
    (act_toggle_of_inv (show t = act v t by funext l; simp [act,v]) j hj) i hi
  have hd : chartMove hn E p ∈ special m (complexUnit d) := by
    change det m _ _ = 1
    apply Units.ext
    unfold p
    rw [det_chartMove,flips_toggle,flips_toggle,neg_neg]
    simp [v,flips]
  let a : Coordinates s := fun _ => Units.mk0 (2 : ℂ) (by norm_num)
  let k : special m (complexUnit d) := ⟨chartRotation hn E a, E.rotate_special _⟩
  have hk : Commute k.val (chartRotation hn E t) := (Commute.all _ _).map E.rotate
  have he : chartRotation hn E (act p a) = chartRotation hn E a := by
    apply mul_left_cancel (a := chartMove hn E p)
    exact (chartMove_intertwines hn E p rfl).trans
      (h ⟨_,hd⟩ k (chartMove_intertwines hn E p hp) hk).symm.eq
  obtain ⟨l,hl⟩ := (chamberOrder hn).surjective i
  have hi' := congrFun (E.rotate_injective he) l
  simp only [Function.comp_apply,hl] at hi'
  have hh : (2 : ℂ) * 2 = 1 := congrArg Units.val
    (inv_eq_iff_mul_eq_one.mp (show (a i)⁻¹ = a i by simpa [act,p,toggle,v,hij] using hi'))
  norm_num at hh

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
