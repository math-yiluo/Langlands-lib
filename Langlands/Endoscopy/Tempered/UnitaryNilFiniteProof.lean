import Langlands.Endoscopy.Tempered.UnitaryNilFiniteStatement
import Langlands.Endoscopy.Tempered.SplitNilFiniteProof
import Langlands.Endoscopy.Generic.UnitaryLowerRankProof

/-! # A finite choice of paired Gram matrices for nilpotent unitary orbits

For an invertible Hermitian or skew-Hermitian matrix `Q` over a field with an
involution, `NilFrame.frameOfTriple` changes basis so that the Gram matrices of
`Q` and of `Q * x` take entries in a prescribed set, for a nilpotent `x` that is
skew for `Q` and lies in an `sl₂`-triple of such matrices. `NilFrame.remove`
turns two equal Gram pairs into an isometry. Over a nonarchimedean local field
of characteristic zero these give `unitaryNilFinite`: the rational unitary
group of the quadratic extension has finitely many orbits on the nilpotent
elements of its Lie algebra. -/

noncomputable section
namespace Langlands.Endoscopy.UnitaryRegular
open _root_.Matrix Module Generic QuasiSplitUnitary Tempered.TraceCartan
namespace NilFrame

section Forms
variable {K : Type} [Field K] [StarRing K] {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι K

private def form (Q : M) : (ι → K) →ₗ⋆[K] (ι → K) →ₗ[K] K :=
  LinearMap.comp Q.toBilin' (starLinearEquiv K).toLinearMap

private theorem form_apply (Q : M) (x y : ι → K) :
    form Q x y = star x ⬝ᵥ Q *ᵥ y := Matrix.toBilin'_apply' Q (star x) y

private theorem flip (Q : M) (x y : ι → K) :
    star (form Q x y) = form Qᴴ y x := by
  rw [form_apply, form_apply, ← star_dotProduct, star_mulVec, dotProduct_mulVec]

private theorem skew (Q X : M) (h : Xᴴ * Q + Q * X = 0) (x y : ι → K) :
    form Q (X *ᵥ x) y = -form Q x (X *ᵥ y) := by
  rw [form_apply, form_apply, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    eq_neg_of_add_eq_zero_left h, neg_mulVec, dotProduct_neg, mulVec_mulVec]

private theorem refl (Q : M) (hs : Qᴴ = Q ∨ Qᴴ = -Q) : (form Q).IsRefl := by
  intro x y h
  have hh := flip Q x y
  rw [h,star_zero] at hh
  rcases hs with hs|hs
  · rwa [hs,eq_comm] at hh
  · rw [hs, form_apply, neg_mulVec, dotProduct_neg, eq_comm, neg_eq_zero] at hh
    rwa [form_apply]

private theorem sign (Q : M) (hs : Qᴴ = Q ∨ Qᴴ = -Q) (E : End K (ι → K))
    (be : ∀ x y, form Q (E x) y = -form Q x (E y)) (m : ℕ) (x : ι → K) :
    let c := form Q x ((E ^ m) x)
    star c = c ∨ star c = -c := by
  have move (i j : ℕ) : form Q ((E ^ i) x) ((E ^ j) x) =
      (-1 : K)^i * form Q x ((E ^ (i+j)) x) := by
    induction i generalizing j with
    | zero => simp
    | succ i ih =>
      rw [pow_succ' E i, End.mul_apply, be, ← End.mul_apply, ← pow_succ', ih,
        Nat.succ_add, Nat.add_succ, pow_succ' (-1 : K), neg_one_mul, neg_mul]
  have h := move m 0
  rw [pow_zero, End.one_apply, Nat.add_zero] at h
  dsimp only
  rw [flip]
  rcases hs with hs|hs
  · rw [hs,h]
    rcases neg_one_pow_eq_or K m with e|e <;> simp [e]
  · have hn (v w : ι → K) : form (-Q) v w = -form Q v w := by
      rw [form_apply,form_apply,neg_mulVec,dotProduct_neg]
    rw [hs,hn,h]
    rcases neg_one_pow_eq_or K m with e|e <;> simp [e]

private theorem gram (v : Basis ι K (ι → K)) (Q : M) (i j : ι) :
    let P := (Pi.basisFun K ι).toMatrix v
    (Pᴴ * Q * P) i j = form Q (v i) (v j) := by
  dsimp only
  rw [form_apply, dotProduct_mulVec]
  simp [Matrix.mul_apply, dotProduct, vecMul, Basis.toMatrix_apply]

/-- If `Pᴴ B P = Rᴴ C R` for invertible `P` and `R`, then `g = P R⁻¹` satisfies
`gᴴ B g = C`. -/
theorem remove (P R : Mˣ) (B C : M) (h : P.valᴴ * B * P.val = R.valᴴ * C * R.val) :
    (P * R⁻¹).valᴴ * B * (P * R⁻¹).val = C := by
  rw [Units.val_mul, conjTranspose_mul]
  calc
    _ = (R⁻¹).valᴴ * (P.valᴴ * B * P.val) * (R⁻¹).val := by simp only [mul_assoc]
    _ = C := by
      rw [h, ← mul_assoc, ← mul_assoc, ← conjTranspose_mul, Units.mul_inv,
        conjTranspose_one, one_mul, mul_assoc, Units.mul_inv, mul_one]

/-- Let `Q` be an invertible matrix with `Qᴴ = Q` or `Qᴴ = -Q` over a field of
characteristic zero with an involution, and let `x, h, f` be matrices that are
skew for `Q` (`Xᴴ Q + Q X = 0`) and satisfy `[x, f] = h`, `[h, x] = 2x`,
`[h, f] = -2f`, with `x` and `f` nilpotent. Let `A` contain `0` and `1`, be
closed under negation, and contain a multiple `star t * (t * c)` with `t ≠ 0`
of every nonzero `c` with `star c = c` or `star c = -c`. Then some invertible
`P` makes all entries of `Pᴴ Q P` and of `Pᴴ (Q x) P` lie in `A`. -/
theorem frameOfTriple [CharZero K] (Q x h f : M) (hq : IsUnit Q)
    (hs : Qᴴ = Q ∨ Qᴴ = -Q) (hx : IsNilpotent x) (hn : IsNilpotent f)
    (hsk : xᴴ * Q + Q * x = 0) (hh : hᴴ * Q + Q * h = 0) (hf : fᴴ * Q + Q * f = 0)
    (hxf : x * f - f * x = h) (hhx : h * x - x * h = (2 : K) • x)
    (hhf : h * f - f * h = -((2 : K) • f)) (A : Set K)
    (ha : 0 ∈ A) (ha' : 1 ∈ A) (han : ∀ x ∈ A, -x ∈ A)
    (har : ∀ c : K, star c = c ∨ star c = -c → c ≠ 0 →
      ∃ t : K, t ≠ 0 ∧ star t * (t * c) ∈ A) :
    ∃ P : Mˣ, ∀ i j, (P.valᴴ * Q * P.val) i j ∈ A ∧
      (P.valᴴ * (Q * x) * P.val) i j ∈ A := by
  let T : M ≃ₐ[K] End K (ι → K) := Matrix.toLinAlgEquiv'
  have h₁ : T x * T f - T f * T x = T h := by
    rw [← map_mul, ← map_mul, ← map_sub, hxf]
  have h₂ : T h * T x - T x * T h = (2 : K) • T x := by
    rw [← map_mul, ← map_mul, ← map_sub, hhx, map_smul]
  have h₃ : T h * T f - T f * T h = -((2 : K) • T f) := by
    rw [← map_mul, ← map_mul, ← map_sub, hhf, map_neg, map_smul]
  have bd (u : ι → K) (hu : ∀ v, form Q v u = 0) : u = 0 := by
    have hd : Q.toBilin'.Nondegenerate := (Matrix.nondegenerate_iff_det_ne_zero.mpr
      ((Matrix.isUnit_iff_isUnit_det Q).mp hq).ne_zero).toBilin'
    apply hd.2 u
    intro v
    have hv : Q.toBilin' (star (star v)) u = 0 := hu (star v)
    rwa [star_star] at hv
  have be : ∀ v w, form Q (T x v) w = -form Q v (T x w) :=
    skew Q x hsk
  obtain ⟨v,hv⟩ := Tempered.StringFrame.sesqui (E := T x) (H := T h) (L := T f)
    (B := form Q) (A := A) (refl Q hs) bd be
    (skew Q h hh) (skew Q f hf) h₁ h₂ h₃ (hx.map T) (hn.map T) ha ha' han
    (fun m u => har _ (sign Q hs (T x) be m u))
  let e : ι ≃ Fin (finrank K (ι → K)) :=
    Fintype.equivFinOfCardEq (finrank_pi K).symm
  let w := v.reindex e.symm
  let b := Pi.basisFun K ι
  let _ := Basis.invertibleToMatrix b w
  refine ⟨(isUnit_of_invertible (b.toMatrix w)).unit,fun i j => ?_⟩
  have hw : form Q (w i) (w j) ∈ A ∧ form Q (w i) (T x (w j)) ∈ A := by
    simpa only [w, Basis.reindex_apply, Equiv.symm_symm] using hv (e i) (e j)
  have hw' : form (Q * x) (w i) (w j) ∈ A := by
    rw [form_apply, ← mulVec_mulVec, ← form_apply]
    exact hw.2
  exact ⟨(gram w Q i j).symm ▸ hw.1,(gram w (Q * x) i j).symm ▸ hw'⟩

end Forms

variable {F : Type} [Field F] [CharZero F] (a : Fˣ)

private theorem entries [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    ∃ A : Set (Extension a), A.Finite ∧ 0 ∈ A ∧ 1 ∈ A ∧ (∀ x ∈ A, -x ∈ A) ∧
      ∀ x : Extension a, star x = x ∨ star x = -x → x ≠ 0 →
        ∃ t : Extension a, t ≠ 0 ∧ star t * (t * x) ∈ A := by
  obtain ⟨S,hS,h₀,h₁,hneg,hn⟩ := Tempered.NilFrame.entries F
  let A := {x : Extension a | x.re ∈ S ∧ x.im ∈ S}
  refine ⟨A,?_,⟨h₀,h₀⟩,⟨h₁,h₀⟩,fun x hx => ⟨hneg _ hx.1,hneg _ hx.2⟩,?_⟩
  · exact (hS.prod hS).of_injOn (f := fun x : Extension a => (x.re,x.im))
      (fun _ h => h) (fun _ _ _ _ h => QuadraticAlgebra.ext (congrArg Prod.fst h)
        (congrArg Prod.snd h))
  intro x hs hx
  have he : x.im = 0 ∨ x.re = 0 := by
    rcases hs with hs|hs
    · left
      have hh := congrArg QuadraticAlgebra.im hs
      simp only [QuadraticAlgebra.im_star] at hh
      exact neg_eq_self.mp hh
    · right
      have hh := congrArg QuadraticAlgebra.re hs
      simp only [QuadraticAlgebra.re_star, zero_mul, add_zero,
        QuadraticAlgebra.re_neg] at hh
      exact neg_eq_self.mp hh.symm
  have h : ∃ t : F, t ≠ 0 ∧ t • (t • x) ∈ A := by
    rcases he with he|he
    · obtain ⟨t,ht,ht'⟩ := hn x.re (fun h => hx (QuadraticAlgebra.ext h he))
      refine ⟨t,ht,ht',?_⟩
      simp [he,h₀]
    · obtain ⟨t,ht,ht'⟩ := hn x.im (fun h => hx (QuadraticAlgebra.ext he h))
      refine ⟨t,ht,?_,ht'⟩
      simp [he,h₀]
  obtain ⟨t,ht,ht'⟩ := h
  let i := algebraMap F (Extension a)
  have hi : star (i t) = i t := (conjugation a).commutes t
  refine ⟨i t,(map_ne_zero i).mpr ht,?_⟩
  rw [hi]
  simpa only [Algebra.smul_def] using ht'

open UnitaryLowerRank
variable [Fact (¬ IsSquare (a : F))] (n : ℕ)

private theorem frame (x : lieSpace a n) (hx : IsNilpotent x.val) (A : Set (Extension a))
    (ha : 0 ∈ A) (ha' : 1 ∈ A) (han : ∀ x ∈ A, -x ∈ A)
    (har : ∀ c : Extension a, star c = c ∨ star c = -c → c ≠ 0 →
      ∃ t : Extension a, t ≠ 0 ∧ star t * (t * c) ∈ A) :
    ∃ P : (Mat a n)ˣ, ∀ i j, (P.valᴴ * J a n * P.val) i j ∈ A ∧
      (P.valᴴ * (J a n * x.val) * P.val) i j ∈ A := by
  obtain ⟨h,f,hh,hf,hn,hxf,hhx,hhf⟩ := UnitaryLowerRank.triple a n x hx
  refine frameOfTriple (J a n) x.val h f (gram_unit a n) (gram_sign a n) hx hn x.property
    hh hf hxf ?_ ?_ A ha ha' han har
  · rw [hhx, two_smul F, two_smul]
  · rw [hhf, two_smul F, two_smul]

private theorem finite [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    letI := unitaryAdjoint a n
    (Set.range (fun z : {z : lieSpace a n // IsNilpotent z.val} =>
      MulAction.orbit (groupOf (conjugation a) n) z.val)).Finite := by
  classical
  let _ := unitaryAdjoint a n
  let α := {z : lieSpace a n // IsNilpotent z.val}
  obtain ⟨A,ha,ha₀,ha₁,han,har⟩ := entries a
  have : Finite A := ha
  choose P hp using fun x : α => frame a n x.val x.property A ha₀ ha₁ han har
  let c (x : α) (i j : Fin n) : A × A :=
    (⟨_,(hp x i j).1⟩,⟨_,(hp x i j).2⟩)
  apply Tempered.NilFrame.finite_of_code c
  intro x y h
  let Q := J a n
  have h₁ : (P x).valᴴ * Q * (P x).val = (P y).valᴴ * Q * (P y).val := by
    ext i j : 1
    exact congrArg (fun m : Fin n → Fin n → A × A => (m i j).1.val) h
  have h₂ : (P x).valᴴ * (Q * x.val.val) * (P x).val =
      (P y).valᴴ * (Q * y.val.val) * (P y).val := by
    ext i j : 1
    exact congrArg (fun m : Fin n → Fin n → A × A => (m i j).2.val) h
  let g := P x * (P y)⁻¹
  have hi : g.valᴴ * Q * g.val = Q := remove _ _ _ _ h₁
  have hg : x.val.val * g.val = g.val * y.val.val := by
    have hgt : IsUnit g.valᴴ := (Matrix.isUnit_conjTranspose _).mpr g.isUnit
    apply (hgt.mul (gram_unit a n)).mul_right_inj.mp
    calc
      _ = g.valᴴ * (Q * x.val.val) * g.val := by simp only [Q,mul_assoc]
      _ = Q * y.val.val := remove (P x) (P y) _ _ h₂
      _ = _ := by rw [← mul_assoc _ g.val y.val.val, hi]
  apply MulAction.orbit_eq_iff.mpr
  refine ⟨⟨g,(unitary_mem a n _).mpr hi⟩,Subtype.ext ?_⟩
  change g.val * y.val.val * (g⁻¹).val = x.val.val
  rw [← hg, mul_assoc, Units.mul_inv, mul_one]

end NilFrame

/-- The nilpotent elements of the quasi-split unitary Lie algebra form finitely
many orbits of the rational unitary group: equal paired Gram matrices produce a
rational unitary conjugator, and only finitely many pairs occur. -/
theorem unitaryNilFinite : UnitaryNilFiniteStatement := by
  intro F _ _ _ _ _ a _ n
  exact NilFrame.finite a n

end Langlands.Endoscopy.UnitaryRegular
