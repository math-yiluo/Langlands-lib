import Langlands.Stabilization.Elliptic.SL2.AdelicTrace
import Langlands.Endoscopy.EllipticSL2.RegularProof
import Langlands.Global.Adelic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.LinearCombination

/-! # Determinant classes in the elliptic trace fibre over the full adele ring -/

noncomputable section

open Matrix (GeneralLinearGroup SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL)
open scoped MatrixGroups
open Langlands.Endoscopy.EllipticSL2 Langlands.Global

namespace Langlands.Stabilization.Elliptic.SL2

set_option autoImplicit false

universe u

/-! ### Transporters over a commutative ring -/

section Ring

variable {R : Type*} [CommRing R] {γ δ : SL(2, R)}

private theorem transports_iff (g : GL (Fin 2) R) :
    Transports γ δ g ↔ g.val * γ.val = δ.val * g.val := by
  unfold Transports
  rw [mul_inv_eq_iff_eq_mul]
  exact ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩

private theorem trace_of_transports {g : GL (Fin 2) R} (h : Transports γ δ g) :
    δ.val.trace = γ.val.trace := by
  change (toGL δ).val.trace = γ.val.trace
  rw [← h]
  exact Matrix.trace_units_conj g γ.val

private theorem lift_det_one {g : GL (Fin 2) R} (h : GeneralLinearGroup.det g = 1) :
    ∃ s : SL(2, R), toGL s = g := by
  change g ∈ (toGL : SL(2, R) →* GL (Fin 2) R).range
  rw [SpecialLinearGroup.range_toGL_eq_ker_det]
  exact h

private theorem centralizes_iff {G : Type*} [Group G] {x y z g k : G}
    (hg : g * x * g⁻¹ = y) (hk : k * x * k⁻¹ = z) (h : G) :
    Commute (g⁻¹ * h * k) x ↔ h * z * h⁻¹ = y := by
  rw [mul_inv_eq_iff_eq_mul, ← hg, ← hk]
  conv_rhs => rw [← mul_right_cancel_iff (a := k), ← mul_left_cancel_iff (a := g⁻¹)]
  simp [Commute, SemiconjBy, mul_assoc]

private theorem compare_transporters {N : Subgroup Rˣ}
    (hN : ∀ t, t ∈ N ↔ ∃ c : GL (Fin 2) R, Commute c (toGL γ) ∧ GeneralLinearGroup.det c = t)
    {δ' : SL(2, R)} {g k : GL (Fin 2) R} (hg : Transports γ δ g) (hk : Transports γ δ' k) :
    (QuotientGroup.mk (GeneralLinearGroup.det g) : Rˣ ⧸ N) =
      QuotientGroup.mk (GeneralLinearGroup.det k) ↔ IsConj δ δ' := by
  rw [QuotientGroup.eq, hN, isConj_comm, isConj_iff]
  constructor
  · rintro ⟨c, hc, hd⟩
    have hone : GeneralLinearGroup.det (g * c * k⁻¹) = 1 := by
      simp [hd, mul_assoc]
    obtain ⟨s, hs⟩ := lift_det_one hone
    refine ⟨s, SpecialLinearGroup.toGL_injective ?_⟩
    rw [map_mul, map_mul, map_inv, hs]
    apply (centralizes_iff hg hk _).mp
    simpa [mul_assoc] using hc
  · rintro ⟨s, hs⟩
    refine ⟨g⁻¹ * toGL s * k, (centralizes_iff hg hk _).mpr ?_, by simp⟩
    rw [← map_inv, ← map_mul, ← map_mul, hs]

private theorem label_exists {N : Subgroup Rˣ}
    (hN : ∀ t, t ∈ N ↔ ∃ c : GL (Fin 2) R, Commute c (toGL γ) ∧ GeneralLinearGroup.det c = t)
    (horbit : ∀ δ : SL(2, R), δ.val.trace = γ.val.trace → ∃ g, Transports γ δ g) :
    let fibre := {δ : SL(2, R) // δ.val.trace = γ.val.trace}
    ∃ label : fibre → Rˣ ⧸ N, Function.Surjective label ∧
      (∀ δ : fibre, ∀ g, Transports γ δ.val g →
        label δ = QuotientGroup.mk (GeneralLinearGroup.det g)) ∧
      (∀ δ δ' : fibre, label δ = label δ' ↔ IsConj δ.val δ'.val) := by
  intro fibre
  let T (δ : fibre) := Classical.choose (horbit δ.val δ.property)
  have hT (δ : fibre) : Transports γ δ.val (T δ) :=
    Classical.choose_spec (horbit δ.val δ.property)
  let label (δ : fibre) : Rˣ ⧸ N := QuotientGroup.mk (GeneralLinearGroup.det (T δ))
  have he (δ : fibre) (g : GL (Fin 2) R) (hg : Transports γ δ.val g) :
      label δ = QuotientGroup.mk (GeneralLinearGroup.det g) :=
    (compare_transporters hN (hT δ) hg).mpr (IsConj.refl δ.val)
  refine ⟨label, ?_, he, fun δ δ' => compare_transporters hN (hT δ) (hT δ')⟩
  intro x
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨g, rfl⟩ := GeneralLinearGroup.det_surjective (n := Fin 2) t
  have hd : GeneralLinearGroup.det (g * toGL γ * g⁻¹) = 1 := by simp
  obtain ⟨δ, hδ⟩ := lift_det_one hd
  exact ⟨⟨δ, trace_of_transports (g := g) hδ.symm⟩, he _ g hδ.symm⟩

private theorem centralizer_determinants {d : R} {z : Torus d} (hb : IsUnit z.val.val.im)
    (t : Rˣ) :
    t ∈ (Units.map (Algebra.norm R (S := Extension d))).range ↔
      ∃ c : GL (Fin 2) R, Commute c (toGL (embed d z)) ∧ GeneralLinearGroup.det c = t := by
  have hcent := commute_toGL_embed_iff z hb
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨Units.map (matrix d).toMonoidHom w, (hcent _).mpr ?_, Units.ext (det_matrix w.val)⟩
    exact ⟨w, rfl, fun w' hw' => Units.ext (matrix_injective d hw')⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨w, hw, -⟩ := (hcent c).mp hc
    exact ⟨w, Units.ext ((det_matrix w.val).symm.trans (congrArg Matrix.det hw))⟩

/-- The determinant of the columns `(δ - a)y` and `y` at `y = (s, t)`, where `q`, `r` are
the off-diagonal entries of `δ` and `e` is the difference of its diagonal entries. -/
private def form {K : Type*} [CommRing K] (q r e s t : K) : K :=
  -r * s ^ 2 + e * s * t + q * t ^ 2

private theorem map_form {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (q r e s t : K) :
    f (form q r e s t) = form (f q) (f r) (f e) (f s) (f t) := by
  simp [form]

/-- The columns `(δ - a)y` and `b y` give a transporter once their determinant is a unit. -/
private theorem transports_of_isUnit {a b c : R} (hγ : γ.val = !![a, b; c * b, a])
    (ht : δ.val.trace = γ.val.trace) (s t : R)
    (hu : IsUnit (b * form (δ.val 0 1) (δ.val 1 0) (δ.val 0 0 - δ.val 1 1) s t)) :
    ∃ g : GL (Fin 2) R, Transports γ δ g := by
  let G : Matrix (Fin 2) (Fin 2) R :=
    !![(δ.val 0 0 - a) * s + δ.val 0 1 * t, b * s;
      δ.val 1 0 * s + (δ.val 1 1 - a) * t, b * t]
  have hG : IsUnit G.det := by
    convert hu using 1
    simp only [G, form, Matrix.det_fin_two_of]
    ring
  refine ⟨Matrix.nonsingInvUnit G hG, (transports_iff _).mpr ?_⟩
  change G * γ.val = δ.val * G
  have hz := γ.property
  have hd := δ.property
  rw [hγ, Matrix.det_fin_two_of] at hz
  rw [Matrix.det_fin_two] at hd
  rw [hγ, Matrix.trace_fin_two_of, Matrix.trace_fin_two] at ht
  rw [hγ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [G, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (-s * δ.val 0 0 - δ.val 0 1 * t) * ht + s * hd - s * hz
  · ring
  · linear_combination (-(δ.val 1 0) * s - δ.val 1 1 * t) * ht + t * hd - t * hz
  · ring

end Ring

/-! ### Choices at one place -/

section Local

variable {K : Type*} [Field K]

private theorem exists_form_ne_zero {q r e : K} (hD : e ^ 2 + 4 * q * r ≠ 0) :
    ∃ s t : K, (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) ∧ form q r e s t ≠ 0 := by
  by_cases hr : r = 0
  · by_cases hq : q = 0
    · refine ⟨1, 1, Or.inr rfl, Or.inr rfl, ?_⟩
      intro h
      apply hD
      simp only [form, hr, hq] at h ⊢
      have he : e = 0 := by linear_combination h
      simp [he]
    · exact ⟨0, 1, Or.inl rfl, Or.inr rfl, by simpa [form] using hq⟩
  · exact ⟨1, 0, Or.inr rfl, Or.inl rfl, by simpa [form] using hr⟩

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation K Γ₀)

/-- If the entries are integral and the discriminant is a unit, one of the three test
vectors gives a unit determinant. -/
private theorem valuation_form {q r e : K} (hq : w q ≤ 1) (hr : w r ≤ 1) (he : w e ≤ 1)
    (hD : w (e ^ 2 + 4 * q * r) = 1) :
    w (form q r e 1 0) = 1 ∨ w (form q r e 0 1) = 1 ∨ w (form q r e 1 1) = 1 := by
  have h10 : form q r e 1 0 = -r := by simp [form]
  have h01 : form q r e 0 1 = q := by simp [form]
  have h11 : form q r e 1 1 = -r + e + q := by simp [form]
  rw [h10, h01, h11, Valuation.map_neg]
  by_contra h
  simp only [not_or] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hr' : w r < 1 := lt_of_le_of_ne hr h1
  have hq' : w q < 1 := lt_of_le_of_ne hq h2
  have h3' : w (-r + e + q) < 1 :=
    lt_of_le_of_ne (w.map_add_le (w.map_add_le ((w.map_neg r).trans_le hr) he) hq) h3
  have he' : w e < 1 := by
    have : e = (-r + e + q) + r - q := by ring
    rw [this]
    exact w.map_sub_lt (w.map_add_lt h3' hr') hq'
  have h4 : w (4 : K) ≤ 1 := by
    have : (4 : K) = 1 + 1 + 1 + 1 := by norm_num
    rw [this]
    exact w.map_add_le (w.map_add_le (w.map_add_le w.map_one.le w.map_one.le) w.map_one.le)
      w.map_one.le
  have hsq : w (e ^ 2) < 1 :=
    calc w (e ^ 2) = w e * w e := by rw [map_pow, sq]
      _ ≤ w e * 1 := mul_le_mul' le_rfl he
      _ = w e := mul_one _
      _ < 1 := he'
  have hprod : w (4 * q * r) < 1 :=
    calc w (4 * q * r) = w 4 * w q * w r := by rw [map_mul, map_mul]
      _ ≤ 1 * w q * 1 := mul_le_mul' (mul_le_mul' h4 le_rfl) hr
      _ = w q := by rw [one_mul, mul_one]
      _ < 1 := hq'
  exact (w.map_add_lt hsq hprod).ne hD

/-- The choice at a finite place: integral coordinates, a nonzero determinant, and a unit
determinant whenever the data are integral with unit discriminant. -/
private theorem exists_local_choice {q r e : K} (hD : e ^ 2 + 4 * q * r ≠ 0) :
    ∃ s t : K, w s ≤ 1 ∧ w t ≤ 1 ∧ form q r e s t ≠ 0 ∧
      (w q ≤ 1 → w r ≤ 1 → w e ≤ 1 → w (e ^ 2 + 4 * q * r) = 1 →
        w (form q r e s t) = 1) := by
  have hne (x : K) (h : w x = 1) : x ≠ 0 := by
    rintro rfl
    simp at h
  by_cases hu : w (form q r e 1 0) = 1 ∨ w (form q r e 0 1) = 1 ∨ w (form q r e 1 1) = 1
  · rcases hu with h | h | h
    · exact ⟨1, 0, by simp, by simp, hne _ h, fun _ _ _ _ => h⟩
    · exact ⟨0, 1, by simp, by simp, hne _ h, fun _ _ _ _ => h⟩
    · exact ⟨1, 1, by simp, by simp, hne _ h, fun _ _ _ _ => h⟩
  · obtain ⟨s, t, hs, ht, hst⟩ := exists_form_ne_zero hD
    have h01 (x : K) (hx : x = 0 ∨ x = 1) : w x ≤ 1 := by
      rcases hx with rfl | rfl <;> simp
    exact ⟨s, t, h01 s hs, h01 t ht, hst,
      fun hq hr he hd => absurd (valuation_form w hq hr he hd) hu⟩

end Local

/-! ### The adelic choice -/

section Adelic

variable (F : Type u) [Field F] [NumberField F]

private theorem isUnit_of_components {x : Adeles F}
    (hinf : ∀ v : InfinitePlace F, infiniteProjection F v x ≠ 0)
    (hfin : ∀ v : FinitePlace F, finiteProjection F v x ≠ 0)
    (hcof : ∀ᶠ v : FinitePlace F in Filter.cofinite, Valued.v (finiteProjection F v x) = 1) :
    IsUnit x := by
  rw [Prod.isUnit_iff]
  exact ⟨Pi.isUnit_iff.mpr fun v => isUnit_iff_ne_zero.mpr (hinf v),
    IsDedekindDomain.FiniteAdeleRing.isUnit_iff.mpr ⟨hfin, hcof⟩⟩

private theorem eventually_integral (x : Adeles F) :
    ∀ᶠ v : FinitePlace F in Filter.cofinite, Valued.v (finiteProjection F v x) ≤ 1 := by
  filter_upwards [x.2.cofinite_mem_adicCompletionIntegers] with v hv
  exact (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ v).mp hv

private theorem eventually_unit {c : F} (hc : c ≠ 0) :
    ∀ᶠ v : FinitePlace F in Filter.cofinite,
      Valued.v (finiteProjection F v (diagonal F c)) = 1 := by
  have hu : IsUnit (algebraMap F
      (IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers F) F) c) :=
    (isUnit_iff_ne_zero.mpr hc).map _
  exact (IsDedekindDomain.FiniteAdeleRing.isUnit_iff.mp hu).2

/-- An adelic vector with unit determinant, chosen place by place among `e₁`, `e₂`, `e₁ + e₂`. -/
private theorem exists_isUnit_form {q r e : Adeles F} {c : F} (hc : c ≠ 0)
    (hD : e ^ 2 + 4 * q * r = diagonal F c) :
    ∃ s t : Adeles F, IsUnit (form q r e s t) := by
  have hDinf (v : InfinitePlace F) :
      infiniteProjection F v e ^ 2 + 4 * infiniteProjection F v q * infiniteProjection F v r
        ≠ 0 := by
    have h := congrArg (infiniteProjection F v) hD
    simp only [map_add, map_mul, map_pow, map_ofNat] at h
    rw [h]
    exact (map_ne_zero ((infiniteProjection F v).comp (diagonal F))).mpr hc
  have hDfin (v : FinitePlace F) :
      finiteProjection F v e ^ 2 + 4 * finiteProjection F v q * finiteProjection F v r
        ≠ 0 := by
    have h := congrArg (finiteProjection F v) hD
    simp only [map_add, map_mul, map_pow, map_ofNat] at h
    rw [h]
    exact (map_ne_zero ((finiteProjection F v).comp (diagonal F))).mpr hc
  choose sI tI _ _ hI using fun v : InfinitePlace F => exists_form_ne_zero (hDinf v)
  choose sF tF hs ht hF hU using fun v : FinitePlace F =>
    exists_local_choice (Valued.v : Valuation (FiniteCompletion F v) _) (hDfin v)
  let fin (x : (v : FinitePlace F) → FiniteCompletion F v) (hx : ∀ v, Valued.v (x v) ≤ 1) :
      IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers F) F :=
    RestrictedProduct.mk x (Filter.Eventually.of_forall fun v =>
      (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ v).mpr (hx v))
  let s : Adeles F := ((fun v => sI v : NumberField.InfiniteAdeleRing F), fin sF hs)
  let t : Adeles F := ((fun v => tI v : NumberField.InfiniteAdeleRing F), fin tF ht)
  refine ⟨s, t, isUnit_of_components F ?_ ?_ ?_⟩
  · intro v
    rw [map_form]
    exact hI v
  · intro v
    rw [map_form]
    exact hF v
  · have hDv : ∀ᶠ v : FinitePlace F in Filter.cofinite,
        Valued.v (finiteProjection F v e ^ 2 +
          4 * finiteProjection F v q * finiteProjection F v r) = 1 := by
      filter_upwards [eventually_unit F hc] with v hv
      have h := congrArg (finiteProjection F v) hD
      simp only [map_add, map_mul, map_pow, map_ofNat] at h
      rw [h]
      exact hv
    filter_upwards [eventually_integral F q, eventually_integral F r, eventually_integral F e,
      hDv] with v h1 h2 h3 h4
    rw [map_form]
    exact hU v h1 h2 h3 h4

end Adelic

/-! ### The elliptic point over the adeles -/

section Elliptic

variable (F : Type u) [Field F] [NumberField F] {d : F} [Fact (¬ IsSquare d)] (z : Torus d)

omit [Fact (¬ IsSquare d)] in
private theorem val_map_embed :
    (SpecialLinearGroup.map (diagonal F) (embed d z)).val =
      !![diagonal F z.val.val.re, diagonal F z.val.val.im;
        diagonal F d * diagonal F z.val.val.im, diagonal F z.val.val.re] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SpecialLinearGroup.map_apply_coe, embed_val, matrix_apply]

private theorem orbit (hb : z.val.val.im ≠ 0) (δ : SL(2, Adeles F))
    (ht : δ.val.trace = (SpecialLinearGroup.map (diagonal F) (embed d z)).val.trace) :
    ∃ g, Transports (SpecialLinearGroup.map (diagonal F) (embed d z)) δ g := by
  set γ := SpecialLinearGroup.map (diagonal F) (embed d z)
  have hγ := val_map_embed F z
  have hz := γ.property
  have hd := δ.property
  rw [hγ, Matrix.det_fin_two_of] at hz
  rw [Matrix.det_fin_two] at hd
  have ht' := ht
  rw [hγ, Matrix.trace_fin_two_of, Matrix.trace_fin_two] at ht'
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact (Fact.out : ¬ IsSquare (0 : F)) (IsSquare.zero)
  have hc : (4 * d * z.val.val.im ^ 2 : F) ≠ 0 := by
    have h4 : (4 : F) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero h4 hd0) (pow_ne_zero 2 hb)
  have hD : (δ.val 0 0 - δ.val 1 1) ^ 2 + 4 * δ.val 0 1 * δ.val 1 0 =
      diagonal F (4 * d * z.val.val.im ^ 2) := by
    simp only [map_mul, map_pow, map_ofNat]
    linear_combination (δ.val 0 0 + δ.val 1 1 + 2 * diagonal F z.val.val.re) * ht' - 4 * hd +
      4 * hz
  obtain ⟨s, t, hst⟩ := exists_isUnit_form F hc hD
  have hbu : IsUnit (diagonal F z.val.val.im) := (isUnit_iff_ne_zero.mpr hb).map _
  exact transports_of_isUnit hγ ht s t (hbu.mul hst)

end Elliptic

/-! ### Geometric conjugacy -/

section Geometric

variable {R : Type*} [CommRing R] {γ δ : SL(2, R)}

/-- A matrix commuting with the elliptic point whose determinant inverts `D`, built from a
square root of the discriminant. -/
private theorem exists_commuting_det {S : Type*} [CommRing S] (a b c : S) {D D' ρ ρ' h : S}
    (hD : D * D' = 1) (hρ : ρ ^ 2 = c) (hρ' : ρ * ρ' = 1) (h2 : 2 * h = 1) :
    ∃ C : Matrix (Fin 2) (Fin 2) S, D * C.det = 1 ∧
      C * !![a, b; c * b, a] = !![a, b; c * b, a] * C := by
  refine ⟨!![(D' + 1) * h, (D' - 1) * h * ρ'; c * ((D' - 1) * h * ρ'), (D' + 1) * h], ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    linear_combination 4 * h ^ 2 * hD + (2 * h + 1) * h2 -
      D * (D' - 1) ^ 2 * h ^ 2 * (ρ * ρ' + 1) * hρ' + D * (D' - 1) ^ 2 * h ^ 2 * ρ' ^ 2 * hρ
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- After a scalar extension in which the discriminant has an invertible square root and `2`
is invertible, a general linear transporter can be corrected to a special linear one. -/
private theorem isConj_map_of_transports {S : Type*} [CommRing S] (f : R →+* S) {a b c : R}
    (hγ : γ.val = !![a, b; c * b, a]) {ρ ρ' h : S} (hρ : ρ ^ 2 = f c) (hρ' : ρ * ρ' = 1)
    (h2 : 2 * h = 1) {g : GL (Fin 2) R} (hg : Transports γ δ g) :
    IsConj (SpecialLinearGroup.map f γ) (SpecialLinearGroup.map f δ) := by
  have hD : f g.val.det * f (↑(GeneralLinearGroup.det g)⁻¹ : Rˣ) = 1 := by
    rw [← map_mul, ← Matrix.GeneralLinearGroup.val_det_apply, Units.mul_inv, map_one]
  obtain ⟨C, hdet, hcomm⟩ := exists_commuting_det (f a) (f b) (f c) hD hρ hρ' h2
  have hγ' : f.mapMatrix γ.val = !![f a, f b; f c * f b, f a] := by
    rw [hγ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hdet' : (f.mapMatrix g.val * C).det = 1 := by
    rw [Matrix.det_mul, ← RingHom.map_det, hdet]
  refine isConj_iff.mpr ⟨⟨f.mapMatrix g.val * C, hdet'⟩,
    mul_inv_eq_iff_eq_mul.mpr (Subtype.ext ?_)⟩
  change f.mapMatrix g.val * C * f.mapMatrix γ.val = f.mapMatrix δ.val * (f.mapMatrix g.val * C)
  have he : f.mapMatrix g.val * f.mapMatrix γ.val = f.mapMatrix δ.val * f.mapMatrix g.val := by
    rw [← map_mul, ← map_mul, (transports_iff g).mp hg]
  rw [Matrix.mul_assoc, hγ', hcomm, ← hγ', ← Matrix.mul_assoc, he, Matrix.mul_assoc]

private theorem trace_of_isConj_map {S : Type*} [CommRing S] (f : R →+* S)
    (hf : Function.Injective f)
    (h : IsConj (SpecialLinearGroup.map f γ) (SpecialLinearGroup.map f δ)) :
    δ.val.trace = γ.val.trace := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  have he := congrArg toGL hc
  rw [map_mul, map_mul, map_inv] at he
  apply hf
  rw [AddMonoidHom.map_trace, AddMonoidHom.map_trace]
  exact trace_of_transports he

variable (F : Type u) [Field F] [NumberField F]

private theorem algebraMap_geometric_injective :
    Function.Injective (algebraMap (Adeles F) (GeometricAdeles F)) := by
  have hinj := Algebra.TensorProduct.includeLeft_injective (R := F) (S := F)
    (A := Adeles F) (B := AlgebraicClosure F) (algebraMap F (AlgebraicClosure F)).injective
  intro x y h
  apply hinj
  simpa [Algebra.TensorProduct.algebraMap_apply] using h

private theorem exists_sqrt {d : F} (hd : d ≠ 0) :
    ∃ ρ ρ' : GeometricAdeles F,
      ρ ^ 2 = algebraMap (Adeles F) (GeometricAdeles F) (diagonal F d) ∧ ρ * ρ' = 1 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) d) two_pos
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hd
    simpa using hr.symm
  let ι : AlgebraicClosure F →ₐ[F] GeometricAdeles F := Algebra.TensorProduct.includeRight
  refine ⟨ι r, ι r⁻¹, ?_, ?_⟩
  · rw [← map_pow, hr, AlgHom.commutes,
      IsScalarTower.algebraMap_apply F (Adeles F) (GeometricAdeles F)]
  · rw [← map_mul, mul_inv_cancel₀ hr0, map_one]

private theorem exists_half : ∃ h : GeometricAdeles F, 2 * h = 1 := by
  refine ⟨algebraMap F (GeometricAdeles F) 2⁻¹, ?_⟩
  have h2 : (2 : GeometricAdeles F) = algebraMap F (GeometricAdeles F) 2 := (map_ofNat _ 2).symm
  rw [h2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]

end Geometric

/-- Over the full adele ring, the elliptic trace fibre of `SL₂` is the geometric class and the
`GL₂` orbit of the diagonal point, and its `SL₂` classes are labelled by determinants of
transporters modulo norms from the quadratic algebra. -/
theorem adelicTrace : AdelicTraceStatement.{u} := by
  intro F _ _ d _ z hb γ ι N fibre
  have horbit (δ : SL(2, Adeles F)) (ht : δ.val.trace = γ.val.trace) :
      ∃ g, Transports γ δ g :=
    orbit F z hb δ ht
  have hbu : IsUnit (mapTorus (diagonal F) d z).val.val.im :=
    (isUnit_iff_ne_zero.mpr hb).map (diagonal F)
  have hN (t : (Adeles F)ˣ) : t ∈ N ↔
      ∃ c : GL (Fin 2) (Adeles F), Commute c (toGL γ) ∧ GeneralLinearGroup.det c = t := by
    have h := centralizer_determinants hbu t
    rwa [embed_map] at h
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact (Fact.out : ¬ IsSquare (0 : F)) IsSquare.zero
  refine ⟨fun δ => ⟨trace_of_isConj_map _ (algebraMap_geometric_injective F), fun ht => ?_⟩,
    fun δ => ⟨horbit δ, fun ⟨g, hg⟩ => trace_of_transports hg⟩, label_exists hN horbit⟩
  obtain ⟨g, hg⟩ := horbit δ ht
  obtain ⟨ρ, ρ', hρ, hρ'⟩ := exists_sqrt F hd0
  obtain ⟨h, h2⟩ := exists_half F
  exact isConj_map_of_transports _ (val_map_embed F z) hρ hρ' h2 hg

end Langlands.Stabilization.Elliptic.SL2
