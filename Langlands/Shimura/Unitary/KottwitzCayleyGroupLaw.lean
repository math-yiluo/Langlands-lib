import Langlands.Shimura.Unitary.KottwitzOrbitalCentralizer

/-! # The group law of the Cayley chart on a commutative centralizer -/

noncomputable section

open NumberField
open scoped TensorProduct

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.KottwitzLocal

open TraceFormula

section CommCayley

variable {C : Type*} [CommRing C]

/-- **Product of Cayley relations.** If `g (1 - t) = s (1 + t)`, `g' (1 - t') = s' (1 + t')`
and `u` inverts `1 + t t'`, then `g g'` satisfies the Cayley relation for
`t'' = (t + t') u` and `s s'`. -/
theorem cayley_mul_rel {g g' t t' s s' u : C} (h : g * (1 - t) = s * (1 + t))
    (h' : g' * (1 - t') = s' * (1 + t')) (hu : u * (1 + t * t') = 1) :
    g * g' * (1 - (t + t') * u) = s * s' * (1 + (t + t') * u) := by
  linear_combination (g' * (1 - t') * u) * h + (s * (1 + t) * u) * h' +
    (s * s' - g * g') * hu

/-- The factorization `1 - (t + t') u = (1 - t) (1 - t') u` when `u (1 + t t') = 1`. -/
theorem one_sub_cayley_add {t t' u : C} (hu : u * (1 + t * t') = 1) :
    1 - (t + t') * u = (1 - t) * (1 - t') * u := by
  linear_combination (-(1 : C)) * hu

/-- **Uniqueness of the Cayley coordinate.** Two Cayley relations for the same `g` and `s`
with `2 s` a unit have the same coordinate. -/
theorem cayley_rel_unique {g t t' s : C} (h : g * (1 - t) = s * (1 + t))
    (h' : g * (1 - t') = s * (1 + t')) (hs : IsUnit (2 * s)) : t = t' := by
  have key : (2 * s) * (t - t') = 0 := by
    linear_combination (1 - t) * h' - (1 - t') * h
  rw [hs.mul_right_eq_zero, sub_eq_zero] at key
  exact key

/-- **Inverse of a Cayley relation.** -/
theorem cayley_inv_rel {g gi t s si : C} (h : g * (1 - t) = s * (1 + t)) (hg : gi * g = 1)
    (hs : si * s = 1) : gi * (1 - -t) = si * (1 + -t) := by
  linear_combination (-(gi * si)) * h + (si * (1 - t)) * hg - (gi * (1 + t)) * hs

end CommCayley

variable {E : Type*} {K : Type*} {A : Type*}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A}

section Coordinates

variable {S : Type*} [Field S] [Algebra ℚ S] [CharZero S]

/-- The Cayley coordinate `t = (z₁ - z₂/2)/2` of a tangent vector `z = (z₁, z₂)`. -/
def cayleyT (z : (S ⊗[ℚ] A) × S) : S ⊗[ℚ] A :=
  (2 : S)⁻¹ • (z.1 - algebraMap S (S ⊗[ℚ] A) (z.2 / 2))

/-- The Cayley multiplier root `s = 1 + z₂/2` of a tangent vector `z = (z₁, z₂)`. -/
def cayleyS (z : (S ⊗[ℚ] A) × S) : S :=
  1 + z.2 / 2

/-- The tangent vector with Cayley coordinate `t` and multiplier root `s`. -/
def ofCayley (t : S ⊗[ℚ] A) (s : S) : (S ⊗[ℚ] A) × S :=
  ((2 : S) • t + algebraMap S (S ⊗[ℚ] A) (s - 1), 2 * (s - 1))

@[simp] theorem cayleyS_ofCayley (t : S ⊗[ℚ] A) (s : S) : cayleyS (ofCayley t s) = s := by
  simp only [cayleyS, ofCayley]
  field_simp
  ring

@[simp] theorem cayleyT_ofCayley (t : S ⊗[ℚ] A) (s : S) : cayleyT (ofCayley t s) = t := by
  simp only [cayleyT, ofCayley]
  have h2 : (2 : S) * (s - 1) / 2 = s - 1 := by field_simp
  rw [h2, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

@[simp] theorem ofCayley_cayley (z : (S ⊗[ℚ] A) × S) : ofCayley (cayleyT z) (cayleyS z) = z := by
  obtain ⟨z₁, z₂⟩ := z
  simp only [ofCayley, cayleyT, cayleyS, smul_smul, mul_inv_cancel₀ (two_ne_zero (α := S)),
    one_smul, add_sub_cancel_left]
  congr 1
  · rw [sub_add_cancel]
  · field_simp

theorem ofCayley_injective {t t' : S ⊗[ℚ] A} {s s' : S} (h : ofCayley t s = ofCayley t' s') :
    t = t' ∧ s = s' := by
  have ht := congrArg cayleyT h
  have hs := congrArg cayleyS h
  simp only [cayleyT_ofCayley, cayleyS_ofCayley] at ht hs
  exact ⟨ht, hs⟩

omit [CharZero S] in
theorem isCayleyPoint_iff (z : (S ⊗[ℚ] A) × S) (g : σ.rationalInvolution.Points S) :
    IsCayleyPoint z g ↔ IsUnit (1 - cayleyT z) ∧
      (g.1.1 : S ⊗[ℚ] A) * (1 - cayleyT z) = cayleyS z • (1 + cayleyT z) ∧
      (g.1.2 : S) = cayleyS z ^ 2 :=
  Iff.rfl

end Coordinates

section PointsCayley

variable {S : Type*} [Field S] [Algebra ℚ S] [CharZero S]

local notation "ρ" => σ.rationalInvolution.baseChange S

omit [CharZero S] in
/-- Equality of points from equality of their unit and multiplier parts. -/
theorem points_ext {g g' : σ.rationalInvolution.Points S}
    (h1 : (g.1.1 : S ⊗[ℚ] A) = g'.1.1) (h2 : (g.1.2 : S) = g'.1.2) : g = g' :=
  Subtype.ext (Prod.ext (Units.ext h1) (Units.ext h2))

omit [CharZero S] in
theorem involution_sub (a b : S ⊗[ℚ] A) : ρ (a - b) = ρ a - ρ b :=
  (σ.rationalInvolution.baseChange S).linear.map_sub a b

omit [CharZero S] in
theorem involution_neg (a : S ⊗[ℚ] A) : ρ (-a) = -ρ a :=
  (σ.rationalInvolution.baseChange S).linear.map_neg a

omit [CharZero S] in
theorem isUnit_involution {a : S ⊗[ℚ] A} (ha : IsUnit a) : IsUnit (ρ a) := by
  obtain ⟨u, rfl⟩ := ha
  exact ⟨(σ.rationalInvolution.baseChange S).units u, rfl⟩

variable {z : (S ⊗[ℚ] A) × S} {g : σ.rationalInvolution.Points S}

omit [CharZero S] in
theorem IsCayleyPoint.isUnit (h : IsCayleyPoint z g) : IsUnit (1 - cayleyT z) :=
  ((isCayleyPoint_iff z g).mp h).1

omit [CharZero S] in
theorem IsCayleyPoint.rel (h : IsCayleyPoint z g) :
    (g.1.1 : S ⊗[ℚ] A) * (1 - cayleyT z) = cayleyS z • (1 + cayleyT z) :=
  ((isCayleyPoint_iff z g).mp h).2.1

omit [CharZero S] in
theorem IsCayleyPoint.mult (h : IsCayleyPoint z g) : (g.1.2 : S) = cayleyS z ^ 2 :=
  ((isCayleyPoint_iff z g).mp h).2.2

omit [CharZero S] in
theorem IsCayleyPoint.cayleyS_ne_zero (h : IsCayleyPoint z g) : cayleyS z ≠ 0 := by
  intro h0
  have h2 := h.mult
  rw [h0, zero_pow two_ne_zero] at h2
  exact (g.1.2).ne_zero h2

omit [CharZero S] in
/-- **Uniqueness of Cayley points.** A tangent vector has at most one Cayley point. -/
theorem IsCayleyPoint.unique {g' : σ.rationalInvolution.Points S} (h : IsCayleyPoint z g)
    (h' : IsCayleyPoint z g') : g = g' :=
  points_ext (h.isUnit.mul_left_inj.mp (h.rel.trans h'.rel.symm)) (h.mult.trans h'.mult.symm)

/-- **Inverse of a Cayley point.** If `g` is the Cayley point of a vector with coordinates
`(t, s)` and the involution negates `t`, then `g⁻¹` is the Cayley point of the vector with
coordinates `(-t, s⁻¹)`. -/
theorem IsCayleyPoint.inv (h : IsCayleyPoint z g) (hρ : ρ (cayleyT z) = -cayleyT z) :
    IsCayleyPoint (ofCayley (-cayleyT z) (cayleyS z)⁻¹) g⁻¹ := by
  rw [isCayleyPoint_iff, cayleyT_ofCayley, cayleyS_ofCayley]
  have hs := h.cayleyS_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · have := isUnit_involution (σ := σ) h.isUnit
    rwa [involution_sub, AlgebraInvolution.apply_one, hρ] at this
  · change ((g.1.1⁻¹ : (S ⊗[ℚ] A)ˣ) : S ⊗[ℚ] A) * (1 - -cayleyT z) =
      (cayleyS z)⁻¹ • (1 + -cayleyT z)
    have e1 : (1 - cayleyT z) =
        cayleyS z • (((g.1.1⁻¹ : (S ⊗[ℚ] A)ˣ) : S ⊗[ℚ] A) * (1 + cayleyT z)) := by
      rw [← mul_smul_comm, ← h.rel, ← mul_assoc, Units.inv_mul, one_mul]
    rw [sub_neg_eq_add, ← sub_eq_add_neg, e1, smul_smul, inv_mul_cancel₀ hs, one_smul]
  · change ((g.1.2⁻¹ : Sˣ) : S) = _
    rw [Units.val_inv_eq_inv_val, h.mult, inv_pow]

omit [CharZero S] in
/-- An element of the ordinary centralizer commutes with the reference point in the algebra. -/
theorem commute_of_mem_twistedCentralizer_id {x : σ.rationalInvolution.Points S}
    (hg : g ∈ twistedCentralizer (MonoidHom.id _) x) :
    Commute (g.1.1 : S ⊗[ℚ] A) (x.1.1 : S ⊗[ℚ] A) := by
  rw [mem_twistedCentralizer] at hg
  have hxg : x * g = g * x := by
    calc x * g = g * (g⁻¹ * x * g) := by group
      _ = g * x := by rw [show g⁻¹ * x * g = x from hg]
  exact (congrArg (fun y : σ.rationalInvolution.Points S =>
    ((y.1.1 : (S ⊗[ℚ] A)ˣ) : S ⊗[ℚ] A)) hxg).symm

omit [CharZero S] in
/-- A point whose unit part commutes with that of `x` lies in the ordinary centralizer. -/
theorem mem_twistedCentralizer_id_of_commute {x : σ.rationalInvolution.Points S}
    (hg : Commute (g.1.1 : S ⊗[ℚ] A) (x.1.1 : S ⊗[ℚ] A)) :
    g ∈ twistedCentralizer (MonoidHom.id _) x := by
  rw [mem_twistedCentralizer]
  have hxg : x * g = g * x := points_ext hg.eq.symm (mul_comm _ _)
  calc g⁻¹ * x * MonoidHom.id _ g = g⁻¹ * (x * g) := by rw [mul_assoc]; rfl
    _ = x := by rw [hxg, ← mul_assoc, inv_mul_cancel, one_mul]

/-- Tangency of `ofCayley t s` to the ordinary centralizer: the coordinate `t` is negated by the
involution and commutes with the reference point. -/
theorem isCentralizerTangent_id_ofCayley_iff (x : σ.rationalInvolution.Points S)
    (t : S ⊗[ℚ] A) (s : S) :
    IsCentralizerTangent (AlgHom.id ℚ S) x (ofCayley t s) ↔
      ρ t = -t ∧ Commute (x.1.1 : S ⊗[ℚ] A) t := by
  have h2 : (2 : S) ≠ 0 := two_ne_zero
  have hinj := smul_right_injective (S ⊗[ℚ] A) h2
  have hρ : ρ ((2 : S) • t + algebraMap S (S ⊗[ℚ] A) (s - 1)) =
      (2 : S) • ρ t + algebraMap S (S ⊗[ℚ] A) (s - 1) := by
    rw [AlgebraInvolution.apply_add, AlgebraInvolution.apply_smul,
      AlgebraInvolution.apply_algebraMap]
  have hc : (x.1.1 : S ⊗[ℚ] A) * ((2 : S) • t + algebraMap S (S ⊗[ℚ] A) (s - 1)) -
      ((2 : S) • t + algebraMap S (S ⊗[ℚ] A) (s - 1)) * x.1.1 =
      (2 : S) • ((x.1.1 : S ⊗[ℚ] A) * t - t * x.1.1) := by
    rw [mul_add, add_mul, ← Algebra.commutes, mul_smul_comm, smul_mul_assoc, smul_sub]
    abel
  have hs : ((2 : S) • t + algebraMap S (S ⊗[ℚ] A) (s - 1)) +
      ((2 : S) • ρ t + algebraMap S (S ⊗[ℚ] A) (s - 1)) -
      algebraMap S (S ⊗[ℚ] A) (2 * (s - 1)) = (2 : S) • (t + ρ t) := by
    rw [two_mul, map_add, smul_add]
    abel
  simp only [IsCentralizerTangent, ofCayley, AlgebraInvolution.changeCoefficients_id,
    AlgHom.id_apply, and_true, hρ]
  constructor
  · rintro ⟨h1, h1'⟩
    refine ⟨?_, ?_⟩
    · have e : (2 : S) • (t + ρ t) = (2 : S) • 0 := by rw [← hs, h1, sub_self, smul_zero]
      exact eq_neg_of_add_eq_zero_right (hinj e)
    · have e : (2 : S) • ((x.1.1 : S ⊗[ℚ] A) * t - t * x.1.1) = (2 : S) • 0 := by
        rw [← hc, h1', sub_self, smul_zero]
      exact sub_eq_zero.mp (hinj e)
  · rintro ⟨h1, h1'⟩
    refine ⟨?_, ?_⟩
    · rw [← sub_eq_zero, hs, h1, add_neg_cancel, smul_zero]
    · rw [← sub_eq_zero, hc, h1'.eq, sub_self, smul_zero]

/-- The Cayley coordinates of a tangent vector to the ordinary centralizer. -/
theorem IsCentralizerTangent.cayley {x : σ.rationalInvolution.Points S}
    (hz : IsCentralizerTangent (AlgHom.id ℚ S) x z) :
    ρ (cayleyT z) = -cayleyT z ∧ Commute (x.1.1 : S ⊗[ℚ] A) (cayleyT z) := by
  rw [← isCentralizerTangent_id_ofCayley_iff, ofCayley_cayley]
  exact hz

/-- **Existence of Cayley points.** A tangent vector to the ordinary centralizer whose Cayley
coordinate `t` has `1 - t` invertible and whose multiplier root is nonzero has a Cayley point in
the ordinary centralizer. -/
theorem exists_isCayleyPoint {x : σ.rationalInvolution.Points S}
    (hz : IsCentralizerTangent (AlgHom.id ℚ S) x z) (hu : IsUnit (1 - cayleyT z))
    (hs : cayleyS z ≠ 0) :
    ∃ g ∈ twistedCentralizer (MonoidHom.id _) x, IsCayleyPoint z g := by
  obtain ⟨hρ, hx⟩ := hz.cayley
  let a : (S ⊗[ℚ] A)ˣ := hu.unit
  let b : (S ⊗[ℚ] A)ˣ := (σ.rationalInvolution.baseChange S).units a
  have ha : (a : S ⊗[ℚ] A) = 1 - cayleyT z := hu.unit_spec
  have hb : (b : S ⊗[ℚ] A) = 1 + cayleyT z := by
    change ρ (a : S ⊗[ℚ] A) = _
    rw [ha, involution_sub, AlgebraInvolution.apply_one, hρ, sub_neg_eq_add]
  have hab : Commute a b := by
    apply Units.ext
    change (a : S ⊗[ℚ] A) * b = b * a
    rw [ha, hb]
    noncomm_ring
  let s : Sˣ := Units.mk0 (cayleyS z) hs
  let c : (S ⊗[ℚ] A)ˣ := Units.map (algebraMap S (S ⊗[ℚ] A)).toMonoidHom s
  have hc : (c : S ⊗[ℚ] A) = algebraMap S (S ⊗[ℚ] A) (cayleyS z) := rfl
  let g1 : (S ⊗[ℚ] A)ˣ := c * b * a⁻¹
  have hsim : (g1, s ^ 2) ∈ (σ.rationalInvolution.baseChange S).similitudes := by
    rw [AlgebraInvolution.mem_similitudes_iff_units]
    have hρc : (σ.rationalInvolution.baseChange S).units c = c :=
      Units.ext (AlgebraInvolution.apply_algebraMap _ _)
    have hρb : (σ.rationalInvolution.baseChange S).units b = a :=
      AlgebraInvolution.units_units _ a
    have hρa : (σ.rationalInvolution.baseChange S).units a = b := rfl
    have hsc : AlgebraInvolution.scalarUnits (A := S ⊗[ℚ] A) (s ^ 2) = c * c := by
      rw [map_pow, sq]
      rfl
    have hba : b * a⁻¹ = a⁻¹ * b := hab.inv_left.eq.symm
    change c * b * a⁻¹ * (σ.rationalInvolution.baseChange S).units (c * b * a⁻¹) =
      AlgebraInvolution.scalarUnits (s ^ 2)
    rw [AlgebraInvolution.units_mul, AlgebraInvolution.units_mul, AlgebraInvolution.units_inv,
      hρc, hρb, hρa, hsc, mul_assoc c b, hba]
    group
  let gpt : σ.rationalInvolution.Points S :=
    (⟨(g1, s ^ 2), hsim⟩ : (σ.rationalInvolution.baseChange S).similitudes)
  refine ⟨gpt, ?_, ?_⟩
  · apply mem_twistedCentralizer_id_of_commute
    change Commute ((c : S ⊗[ℚ] A) * b * ((a⁻¹ : (S ⊗[ℚ] A)ˣ) : S ⊗[ℚ] A)) _
    rw [hc]
    refine ((Algebra.commute_algebraMap_left (cayleyS z) _).mul_left ?_).mul_left ?_
    · rw [hb]
      exact (Commute.one_left _).add_left hx.symm
    · apply Commute.units_inv_left
      rw [ha]
      exact (Commute.one_left _).sub_left hx.symm
  · rw [isCayleyPoint_iff]
    refine ⟨hu, ?_, ?_⟩
    · change ((c : S ⊗[ℚ] A) * b * ((a⁻¹ : (S ⊗[ℚ] A)ˣ) : S ⊗[ℚ] A)) * (1 - cayleyT z) = _
      rw [← ha, mul_assoc _ _ (a : S ⊗[ℚ] A), Units.inv_mul, mul_one, hb, hc,
        Algebra.smul_def]
    · change ((s ^ 2 : Sˣ) : S) = _
      rw [Units.val_pow_eq_pow_val, Units.val_mk0]

omit [CharZero S] in
/-- An element of the ordinary centralizer lies in the centralizer subalgebra of the reference
point. -/
theorem mem_centralizer_of_mem_twistedCentralizer_id {x : σ.rationalInvolution.Points S}
    (hg : g ∈ twistedCentralizer (MonoidHom.id _) x) :
    (g.1.1 : S ⊗[ℚ] A) ∈ Subalgebra.centralizer S {(x.1.1 : S ⊗[ℚ] A)} := by
  rw [Subalgebra.mem_centralizer_iff]
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  rw [hy]
  exact (commute_of_mem_twistedCentralizer_id hg).symm.eq

/-- **Product of Cayley points.** Let `x` have a commutative centralizer subalgebra, `g` and `g'`
be Cayley points in its ordinary centralizer of tangent vectors `z`, `z'` with Cayley
coordinates `t`, `t'`, `s`, `s'`, and let `u` be a two-sided inverse of `1 + t t'`. Then `g g'` is
the Cayley point of the tangent vector with coordinates `(t + t') u` and `s s'`. -/
theorem IsCayleyPoint.mul {x : σ.rationalInvolution.Points S}
    (hcomm : ∀ a ∈ Subalgebra.centralizer S {(x.1.1 : S ⊗[ℚ] A)},
      ∀ b ∈ Subalgebra.centralizer S {(x.1.1 : S ⊗[ℚ] A)}, Commute a b)
    {z' : (S ⊗[ℚ] A) × S} {g' : σ.rationalInvolution.Points S}
    (hg : g ∈ twistedCentralizer (MonoidHom.id _) x)
    (hg' : g' ∈ twistedCentralizer (MonoidHom.id _) x)
    (hz : IsCentralizerTangent (AlgHom.id ℚ S) x z)
    (hz' : IsCentralizerTangent (AlgHom.id ℚ S) x z')
    (h : IsCayleyPoint z g) (h' : IsCayleyPoint z' g') {u : S ⊗[ℚ] A}
    (hu : u * (1 + cayleyT z * cayleyT z') = 1) (hu' : (1 + cayleyT z * cayleyT z') * u = 1) :
    IsCentralizerTangent (AlgHom.id ℚ S) x
        (ofCayley ((cayleyT z + cayleyT z') * u) (cayleyS z * cayleyS z')) ∧
      IsCayleyPoint (ofCayley ((cayleyT z + cayleyT z') * u) (cayleyS z * cayleyS z'))
        (g * g') := by
  set C := Subalgebra.centralizer S {(x.1.1 : S ⊗[ℚ] A)}
  let _ : CommRing C :=
    { (inferInstance : Ring C) with
      mul_comm := fun a b => Subtype.ext (hcomm a a.2 b b.2).eq }
  have memC : ∀ y : S ⊗[ℚ] A, Commute (x.1.1 : S ⊗[ℚ] A) y → y ∈ C := by
    intro y hy
    rw [Subalgebra.mem_centralizer_iff]
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    rw [hw]
    exact hy.eq
  obtain ⟨hρ, hx⟩ := hz.cayley
  obtain ⟨hρ', hx'⟩ := hz'.cayley
  set t := cayleyT z
  set t' := cayleyT z'
  set s := cayleyS z
  set s' := cayleyS z'
  let W : (S ⊗[ℚ] A)ˣ := ⟨1 + t * t', u, hu', hu⟩
  have hWx : Commute (x.1.1 : S ⊗[ℚ] A) (W : S ⊗[ℚ] A) :=
    (Commute.one_right _).add_right (hx.mul_right hx')
  have hux : Commute (x.1.1 : S ⊗[ℚ] A) u := hWx.units_inv_right
  let G : C := ⟨g.1.1, mem_centralizer_of_mem_twistedCentralizer_id hg⟩
  let G' : C := ⟨g'.1.1, mem_centralizer_of_mem_twistedCentralizer_id hg'⟩
  let T : C := ⟨t, memC t hx⟩
  let T' : C := ⟨t', memC t' hx'⟩
  let U : C := ⟨u, memC u hux⟩
  have hU : U * (1 + T * T') = 1 := Subtype.ext hu
  have hrel : G * (1 - T) = algebraMap S C s * (1 + T) := by
    apply Subtype.ext
    change (g.1.1 : S ⊗[ℚ] A) * (1 - t) = algebraMap S (S ⊗[ℚ] A) s * (1 + t)
    rw [← Algebra.smul_def]
    exact h.rel
  have hrel' : G' * (1 - T') = algebraMap S C s' * (1 + T') := by
    apply Subtype.ext
    change (g'.1.1 : S ⊗[ℚ] A) * (1 - t') = algebraMap S (S ⊗[ℚ] A) s' * (1 + t')
    rw [← Algebra.smul_def]
    exact h'.rel
  have key := cayley_mul_rel hrel hrel' hU
  have hfac := one_sub_cayley_add (t := T) (t' := T') hU
  have hTT : T * T' = T' * T := mul_comm _ _
  have hUT : U * (T + T') = (T + T') * U := mul_comm _ _
  have htt : t * t' = t' * t := congrArg Subtype.val hTT
  have hut : u * (t + t') = (t + t') * u := congrArg Subtype.val hUT
  refine ⟨?_, ?_⟩
  · rw [isCentralizerTangent_id_ofCayley_iff]
    refine ⟨?_, (hx.add_right hx').mul_right hux⟩
    have hρW : ρ (1 + t * t') = 1 + t * t' := by
      rw [AlgebraInvolution.apply_add, AlgebraInvolution.apply_one,
        AlgebraInvolution.apply_mul, hρ, hρ', neg_mul_neg, htt]
    have hρu : ρ u = u := by
      have e1 : ρ u * (1 + t * t') = 1 := by
        rw [← hρW, ← AlgebraInvolution.apply_mul, hu', AlgebraInvolution.apply_one]
      calc ρ u = ρ u * ((1 + t * t') * u) := by rw [hu', mul_one]
        _ = u := by rw [← mul_assoc, e1, one_mul]
    rw [AlgebraInvolution.apply_mul, hρu, AlgebraInvolution.apply_add, hρ, hρ', ← neg_add,
      mul_neg, hut]
  · rw [isCayleyPoint_iff, cayleyT_ofCayley, cayleyS_ofCayley]
    have hfac' : 1 - (t + t') * u = (1 - t) * (1 - t') * u := congrArg Subtype.val hfac
    refine ⟨?_, ?_, ?_⟩
    · rw [hfac']
      exact (h.isUnit.mul h'.isUnit).mul W⁻¹.isUnit
    · have key' := congrArg Subtype.val key
      change (g.1.1 : S ⊗[ℚ] A) * g'.1.1 * (1 - (t + t') * u) =
        algebraMap S (S ⊗[ℚ] A) s * algebraMap S (S ⊗[ℚ] A) s' * (1 + (t + t') * u) at key'
      change (g.1.1 : S ⊗[ℚ] A) * g'.1.1 * (1 - (t + t') * u) = (s * s') • (1 + (t + t') * u)
      rw [key', Algebra.smul_def, map_mul]
    · change (g.1.2 : S) * g'.1.2 = (s * s') ^ 2
      rw [h.mult, h'.mult, mul_pow]

/-- **Injectivity of the Cayley chart.** Two tangent vectors with the same Cayley point and with
multiplier roots of nonzero sum are equal. -/
theorem IsCayleyPoint.eq_of_eq {z' : (S ⊗[ℚ] A) × S} (h : IsCayleyPoint z g)
    (h' : IsCayleyPoint z' g) (hss : cayleyS z + cayleyS z' ≠ 0) : z = z' := by
  have hs : cayleyS z = cayleyS z' := by
    have e : (cayleyS z - cayleyS z') * (cayleyS z + cayleyS z') = 0 := by
      have := h.mult.symm.trans h'.mult
      linear_combination this
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hss)
  have hs0 := h.cayleyS_ne_zero
  obtain ⟨U, hU⟩ := h.isUnit
  set v : S ⊗[ℚ] A := (g.1.1 : S ⊗[ℚ] A) + algebraMap S (S ⊗[ℚ] A) (cayleyS z)
  have hv : v * (1 - cayleyT z) = algebraMap S (S ⊗[ℚ] A) (2 * cayleyS z) := by
    have e2 : (1 + cayleyT z) + (1 - cayleyT z) = algebraMap S (S ⊗[ℚ] A) 2 := by
      rw [add_add_sub_cancel, one_add_one_eq_two, map_ofNat]
    rw [add_mul, h.rel, Algebra.smul_def, ← mul_add, e2, ← map_mul, mul_comm]
  have hvU : IsUnit v := by
    have e : v = algebraMap S (S ⊗[ℚ] A) (2 * cayleyS z) * ((U⁻¹ : (S ⊗[ℚ] A)ˣ) : S ⊗[ℚ] A) := by
      rw [← hv, ← hU, mul_assoc, Units.mul_inv, mul_one]
    rw [e]
    exact ((Ne.isUnit (mul_ne_zero two_ne_zero hs0)).map _).mul U⁻¹.isUnit
  have ht : cayleyT z = cayleyT z' := by
    have e : v * (cayleyT z' - cayleyT z) = 0 := by
      have r := h.rel
      have r' := h'.rel
      rw [← hs, Algebra.smul_def] at r'
      rw [Algebra.smul_def] at r
      have q : (g.1.1 : S ⊗[ℚ] A) * cayleyT z =
          g.1.1 - algebraMap S (S ⊗[ℚ] A) (cayleyS z) * (1 + cayleyT z) := by
        rw [← r, mul_sub, mul_one]
        abel
      have q' : (g.1.1 : S ⊗[ℚ] A) * cayleyT z' =
          g.1.1 - algebraMap S (S ⊗[ℚ] A) (cayleyS z) * (1 + cayleyT z') := by
        rw [← r', mul_sub, mul_one]
        abel
      simp only [v, add_mul, mul_sub]
      rw [q, q']
      noncomm_ring
    exact (sub_eq_zero.mp (hvU.mul_right_eq_zero.mp e)).symm
  calc z = ofCayley (cayleyT z) (cayleyS z) := (ofCayley_cayley z).symm
    _ = ofCayley (cayleyT z') (cayleyS z') := by rw [ht, hs]
    _ = z' := ofCayley_cayley z'

end PointsCayley

end Langlands.Shimura.KottwitzLocal
