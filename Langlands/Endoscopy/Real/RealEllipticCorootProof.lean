import Langlands.Endoscopy.Real.RealEllipticCorootStatement
import Mathlib.GroupTheory.Abelianization.Defs

/-! # Rank one homomorphisms in the twisted orthogonal centralizer -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EllipticPlanes EllipticInvolution EllipticComponent EllipticLattice
  EllipticConnected EllipticDiscriminant EllipticOddRoots EllipticCohomology
  Matrix.SpecialLinearGroup

namespace EllipticCoroot

variable {m : ℕ} {r : PairSigns m}

/-- Formulas before restricting the action to the special orthogonal centralizer. -/
private structure Formula (o : Roots r) where
  act : SL → Pairs m → Pairs m
  one (x) : act 1 x = x
  mul (g h x) : act (g * h) x = act g (act h x)
  upper (t x) : act (transvection zero_ne_one t) x = unipotent (E o) t x
  lower (t x) : act (transvection one_ne_zero t) x = unipotent (F o) t x
  diag (a : ℂˣ) (x) : act (diag2 a.val a.ne_zero) x = cocharacter (coroot o) a x

private structure Compatible (r : PairSigns m) (f : Pairs m → Pairs m) : Prop where
  add (x y) : f (x + y) = f x + f y
  smul (c : ℂ) (x) : f (c • x) = c • f x
  iso (x y) : cross (f x) (f y) = cross x y
  comm (x) : f (EllipticInvolution.twist r x) = EllipticInvolution.twist r (f x)

private theorem unipotent_adjoint {X : End m} (hX : X ∈ skewCentralizer r)
    (t : ℂ) (x y : Pairs m) :
    cross (unipotent X t x) y = cross x (unipotent X (-t) y) := by
  have skew (u v : Pairs m) : cross v (X u) = -cross u (X v) :=
    eq_neg_of_add_eq_zero_left (hX.1 v u)
  rw [cross_comm]
  simp only [unipotent, cross_add, cross_smul]
  rw [cross_comm y x, skew x y, skew (X x) y, cross_comm (X x) (X y), skew x (X y)]
  ring

private theorem compatible_unipotent {X : End m} (hX : X ∈ skewCentralizer r)
    (t : ℂ) (hinv : ∀ x, unipotent X (-t) (unipotent X t x) = x) :
    Compatible r (unipotent X t) where
  add x y := by simp only [unipotent, map_add, smul_add]; abel
  smul c x := by
    simp only [unipotent, map_smul, smul_add, smul_smul]
    rw [mul_comm t c, mul_comm _ c]
  iso x y := by rw [unipotent_adjoint hX, hinv]
  comm x := by simp only [unipotent, map_add, map_smul, hX.2]

private theorem Formula.compatible {o : Roots r} (p : Formula o) (g : SL) :
    Compatible r (p.act g) := by
  have aux {i j : Fin 2} (hij : i ≠ j) {X : End m} (hX : X ∈ skewCentralizer r)
      (h : ∀ t x, p.act (transvection hij t) x = unipotent X t x) (t : ℂ) :
      Compatible r (p.act (transvection hij t)) := by
    rw [show p.act (transvection hij t) = unipotent X t from funext (h t)]
    apply compatible_unipotent hX
    intro x
    rw [← h, ← h, ← p.mul, ← transvection_add, neg_add_cancel, transvection_coeff_zero, p.one]
  induction g using Matrix.SL2.transvection_induction with
  | htransvec i j hij t =>
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact aux zero_ne_one (generator (r := r) (.inr (.inr o))).property p.upper t
    · exact aux one_ne_zero ((skewCentralizer r).smul_mem (normalizer r o.val)
        (generator (r := r) (.inr (.inl o))).property) p.lower t
    · exact (hij rfl).elim
  | hmul a b ha hb =>
    constructor
    · intro x y; rw [p.mul, hb.add, ha.add, p.mul, p.mul]
    · intro c x; rw [p.mul, hb.smul, ha.smul, p.mul]
    · intro x y; rw [p.mul, p.mul, ha.iso, hb.iso]
    · intro x; rw [p.mul, hb.comm, ha.comm, p.mul]

private theorem Formula.integrate {o : Roots r} (p : Formula o) :
    ∃ φ : SL →* centralizer r, RankOne o φ := by
  let ρ : SL →* (Pairs m ≃ₗ[ℂ] Pairs m) := {
    toFun := fun g => {
      toFun := p.act g
      invFun := p.act g⁻¹
      left_inv := fun x => by rw [← p.mul, inv_mul_cancel, p.one]
      right_inv := fun x => by rw [← p.mul, mul_inv_cancel, p.one]
      map_add' := (p.compatible g).add
      map_smul' := (p.compatible g).smul }
    map_one' := LinearEquiv.ext p.one
    map_mul' := fun g h => LinearEquiv.ext (p.mul g h) }
  have mem (g : SL) : ρ g ∈ centralizer r := by
    refine ⟨⟨(p.compatible g).iso, ?_⟩, Subgroup.mem_centralizer_singleton_iff.mpr
      (LinearEquiv.ext (p.compatible g).comm)⟩
    apply Abelianization.commutator_subset_ker (LinearEquiv.det.comp ρ)
    rw [Matrix.SL2.commutator_eq_top (a := (2 : ℂ)) (by norm_num) (by norm_num)]
    exact Subgroup.mem_top g
  exact ⟨ρ.codRestrict _ mem, p.upper, p.lower, p.diag⟩

/-- The difference root acts on the two first coordinates and dually on the seconds. -/
private def difference (i j : Fin m) (g : SL) (x : Pairs m) : Pairs m := fun k =>
  let p := x (some i)
  let q := x (some j)
  if k = some i then (g 0 0 * p.1 - g 0 1 * q.1, g 1 1 * p.2 + g 1 0 * q.2)
  else if k = some j then (g 1 1 * q.1 - g 1 0 * p.1, g 0 0 * q.2 + g 0 1 * p.2)
  else x k

private def differenceFormula (i j : Fin m) (h : i < j) (e) :
    Formula (r := r) ⟨.inl (.inl ⟨(i,j), h⟩), e⟩ where
  act := difference i j
  one x := by
    funext k
    by_cases hi : k = some i <;> by_cases hj : k = some j <;>
      simp [difference, hi, hj, h.ne']
  mul g l x := by
    funext k
    by_cases hi : k = some i <;> by_cases hj : k = some j <;>
      simp [difference, hi, hj, h.ne', Matrix.mul_apply, Fin.sum_univ_two, Prod.ext_iff] <;>
      constructor <;> ring
  upper t x := by
    funext k
    by_cases hi : k = some i <;> by_cases hj : k = some j <;>
      simp [difference, hi, hj, transvection_coe, unipotent, E, operator, legs, line,
        wedge_apply, cross_single, h.ne, h.ne', Prod.ext_iff] <;> ring
  lower t x := by
    funext k
    by_cases hi : k = some i <;> by_cases hj : k = some j <;>
      simp [difference, hi, hj, transvection_coe, unipotent, F, normalizer, operator, legs,
        line, wedge_apply, cross_single, h.ne, h.ne', Prod.ext_iff]
    ring
  diag a x := by
    funext k
    cases k with
    | none => simp [difference, cocharacter, ordinary, scale, pairScale, includeOrdinary]
    | some k =>
      by_cases hi : k = i
      · simp [difference, diag2_coe', cocharacter, ordinary, scale, pairScale, includeOrdinary,
          coroot, vector, lowerVector, axis, hi, h.ne]
      by_cases hj : k = j <;>
        simp [difference, diag2_coe', cocharacter, ordinary, scale, pairScale, includeOrdinary,
          coroot, vector, lowerVector, axis, hi, hj, h.ne']

/-- For the sum root the two standard pairs mix first and second coordinates. -/
private def sumRoot (i j : Fin m) (g : SL) (x : Pairs m) : Pairs m := fun k =>
  let p := x (some i)
  let q := x (some j)
  if k = some i then (g 0 0 * p.1 + g 0 1 * q.2, g 1 1 * p.2 - g 1 0 * q.1)
  else if k = some j then (g 0 0 * q.1 - g 0 1 * p.2, g 1 1 * q.2 + g 1 0 * p.1)
  else x k

private def sumRootFormula (i j : Fin m) (h : i < j) (e) :
    Formula (r := r) ⟨.inl (.inr ⟨(i,j), h⟩), e⟩ where
  act := sumRoot i j
  one x := by
    funext k
    by_cases hi : k = some i <;> by_cases hj : k = some j <;>
      simp [sumRoot, hi, hj, h.ne']
  mul g l x := by
    funext k
    by_cases hi : k = some i <;> by_cases hj : k = some j <;>
      simp [sumRoot, hi, hj, h.ne', Matrix.mul_apply, Fin.sum_univ_two, Prod.ext_iff] <;>
      constructor <;> ring
  upper t x := by
    funext k
    by_cases hi : k = some i <;> by_cases hj : k = some j <;>
      simp [sumRoot, hi, hj, transvection_coe, unipotent, E, operator, legs, line,
        wedge_apply, cross_single, h.ne, h.ne', Prod.ext_iff]
    ring
  lower t x := by
    funext k
    by_cases hi : k = some i <;> by_cases hj : k = some j <;>
      simp [sumRoot, hi, hj, transvection_coe, unipotent, F, normalizer, operator, legs,
        line, wedge_apply, cross_single, h.ne, h.ne', Prod.ext_iff] <;> ring
  diag a x := by
    funext k
    cases k with
    | none => simp [sumRoot, cocharacter, ordinary, scale, pairScale, includeOrdinary]
    | some k =>
      by_cases hi : k = i
      · simp [sumRoot, diag2_coe', cocharacter, ordinary, scale, pairScale, includeOrdinary,
          coroot, vector, lowerVector, axis, hi, h.ne]
      by_cases hj : k = j <;>
        simp [sumRoot, diag2_coe', cocharacter, ordinary, scale, pairScale, includeOrdinary,
          coroot, vector, lowerVector, axis, hi, hj, h.ne']

private abbrev TwoPlanes := (ℂ × ℂ) × (ℂ × ℂ)
private abbrev Coordinates := ℂ × ℂ × ℂ × ℂ

/-- The middle coefficient uses the final eigenline of the matching sign.
The fourth coordinate belongs to the other eigenline. -/
private def frame (s : ℂ) (hs : s = 1 ∨ s = -1) : TwoPlanes ≃ Coordinates where
  toFun := fun ⟨(p,q), (u,v)⟩ => (p, v + s*u, -s*q, v - s*u)
  invFun := fun ⟨x,y,z,w⟩ => ((x, -s*z), (s*(y-w)/2, (y+w)/2))
  left_inv := by
    rintro ⟨⟨p,q⟩, u,v⟩
    rcases hs with rfl|rfl <;> simp only [Prod.mk.injEq] <;> ring_nf <;> simp
  right_inv := by
    rintro ⟨x,y,z,w⟩
    rcases hs with rfl|rfl <;> simp only [Prod.mk.injEq] <;> ring_nf <;> simp

/-- Symmetric square on the first three entries, with the last fixed. -/
private def symSquare (g : SL) : Coordinates → Coordinates := fun ⟨x,y,z,w⟩ =>
  let a := g 0 0
  let b := g 0 1
  let c := g 1 0
  let d := g 1 1
  (a^2*x + a*b*y + b^2*z, 2*a*c*x + (a*d+b*c)*y + 2*b*d*z,
    c^2*x + c*d*y + d^2*z, w)

private theorem symSquare_one (v : Coordinates) : symSquare 1 v = v := by
  simp [symSquare]

private theorem symSquare_mul (g h : SL) (v : Coordinates) :
    symSquare (g * h) v = symSquare g (symSquare h v) := by
  simp only [symSquare, coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) rfl))

private def short (i : Fin m) (f : TwoPlanes ≃ Coordinates) (g : SL) (x : Pairs m) : Pairs m :=
  let y := f.symm (symSquare g (f (x (some i), x none)))
  fun k => match k with
    | some j => if j = i then y.1 else x (some j)
    | none => y.2

private theorem short_one (i : Fin m) (f : TwoPlanes ≃ Coordinates) (x : Pairs m) :
    short i f 1 x = x := by
  funext k
  cases k with
  | none => simp [short, symSquare_one]
  | some j => by_cases h : j = i <;> simp [short, symSquare_one, h]

private theorem short_mul (i : Fin m) (f : TwoPlanes ≃ Coordinates) (g h : SL) (x : Pairs m) :
    short i f (g * h) x = short i f g (short i f h x) := by
  funext k
  cases k with
  | none => simp [short, symSquare_mul]
  | some j => by_cases hj : j = i <;> simp [short, symSquare_mul, hj]

private theorem sign_product (r : PairSigns m) (i : Fin m) :
    sign r none * sign r (some i) = 1 ∨ sign r none * sign r (some i) = -1 := by
  apply sq_eq_one_iff.mp
  rw [mul_pow, sq, sq, sign_sq, sign_sq, mul_one]

private def shortFormula (i : Fin m) (e) : Formula (r := r) ⟨.inr i, e⟩ where
  act := short i (frame _ (sign_product r i))
  one := short_one _ _
  mul := short_mul _ _
  upper t x := by
    funext k
    cases k with
    | none =>
      simp [short, symSquare, frame, transvection_coe, unipotent, E, operator, legs,
        line, wedge_apply, cross_single, Prod.ext_iff]
      rcases sign_product r i with hs|hs <;> rw [hs] <;> constructor <;> ring
    | some j =>
      by_cases hj : j = i <;>
        simp [short, symSquare, frame, transvection_coe, unipotent, E, operator, legs,
          line, wedge_apply, cross_single, hj, Prod.ext_iff]
      rcases sign_product r i with hs|hs <;> rw [hs] <;> constructor <;> ring
  lower t x := by
    funext k
    cases k with
    | none =>
      simp [short, symSquare, frame, transvection_coe, unipotent, F, normalizer, operator,
        legs, line, wedge_apply, cross_single, Prod.ext_iff]
      rcases sign_product r i with hs|hs <;> rw [hs] <;> constructor <;> ring
    | some j =>
      by_cases hj : j = i <;>
        simp [short, symSquare, frame, transvection_coe, unipotent, F, normalizer, operator,
          legs, line, wedge_apply, cross_single, hj, Prod.ext_iff]
      rcases sign_product r i with hs|hs <;> rw [hs] <;> ring
  diag a x := by
    funext k
    cases k with
    | none =>
      simp [short, symSquare, frame, diag2_coe', cocharacter, ordinary, scale, pairScale,
        includeOrdinary, Prod.ext_iff]
      rcases sign_product r i with hs|hs <;> rw [hs] <;> ring
    | some j =>
      by_cases hj : j = i <;>
        simp [short, symSquare, frame, diag2_coe', cocharacter, ordinary, scale, pairScale,
          includeOrdinary, coroot, vector, lowerVector, axis, hj, Prod.ext_iff]
      rcases sign_product r i with hs|hs <;> rw [hs] <;> ring

end EllipticCoroot

open EllipticCoroot

theorem realEllipticCoroot : RealEllipticCorootStatement := by
  rintro m r ⟨(⟨⟨i,j⟩,h⟩|⟨⟨i,j⟩,h⟩)|i, e⟩
  · exact (differenceFormula (r := r) i j h e).integrate
  · exact (sumRootFormula (r := r) i j h e).integrate
  · exact (shortFormula (r := r) i e).integrate

end Langlands.Endoscopy.Real
