import Langlands.Covering.KazhdanPatterson.KPWhittakerOrbitBound
import Langlands.Representation.Conductor.PrincipalCongruence
import Mathlib.RingTheory.LocalRing.Basic

/-! # The regular nilpotent orbit bound for principal congruence subgroups -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Conductor Matrix

namespace PrincipalLayer

variable {O : Type} [CommRing O] {r : ℕ} {s t : O}

abbrev ideal (t : O) := Ideal.span {t}
abbrev level (r : ℕ) (t : O) := integralPrincipalCongruence r (ideal t)
abbrev reduction (t : O) := Ideal.Quotient.mk (ideal t)

local notation "M" => Matrix (Fin (r+1)) (Fin (r+1)) O

/-- Write a matrix in the principal congruence subgroup as `1 + t • X`. -/
theorem mem_level {g : Mˣ} : g ∈ level r t ↔ ∃ X : M, g.val = 1 + t • X := by
  rw [level, mem_integralPrincipalCongruence]
  simp only [ideal, Ideal.mem_span_singleton]
  constructor
  · intro h
    choose x hx using h
    refine ⟨Matrix.of x, ?_⟩
    ext i j
    simpa [add_comm, sub_eq_iff_eq_add] using hx i j
  · rintro ⟨X,hX⟩ i j
    refine ⟨X i j, ?_⟩
    rw [hX, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]

theorem level_le (h : s ∣ t) : level r t ≤ level r s :=
  integralPrincipalCongruence_mono _ (Ideal.span_singleton_le_span_singleton.mpr h)

theorem reduce_smul (t : O) (X : M) : (reduction t).mapMatrix (t • X) = 0 := by
  have h : reduction t t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self t)
  ext i j
  simp [RingHom.mapMatrix_apply, h]

theorem level_unit [IsLocalRing O] (ht : ¬ IsUnit t) (X : M) : IsUnit (1 + t • X) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  apply IsLocalRing.isUnit_of_mem_nonunits_one_sub_self
  intro hu
  apply ht
  apply isUnit_of_dvd_unit _ hu
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change reduction t _ = 0
  rw [map_sub, map_one, RingHom.map_det, map_add, map_one, reduce_smul, add_zero,
    Matrix.det_one, sub_self]

/-- The symbol on a principal congruence layer, reduced modulo its level. -/
def symbol (t : O) (g : level r t) :=
  (reduction t).mapMatrix (mem_level.mp g.property).choose

theorem symbol_eq [IsDomain O] (ht : t ≠ 0) (g : level r t) (X : M)
    (he : g.val.val = 1 + t • X) : symbol t g = (reduction t).mapMatrix X := by
  have e := add_left_cancel ((mem_level.mp g.property).choose_spec.symm.trans he)
  unfold symbol
  congr 1
  ext i j
  exact mul_left_cancel₀ ht (congrArg (fun A : M => A i j) e)

theorem symbol_zero [IsDomain O] (ht : t ≠ 0) (g : level r t)
    (hg : g.val ∈ level r (t ^ 2)) : symbol t g = 0 := by
  obtain ⟨X,hX⟩ := mem_level.mp hg
  rw [symbol_eq ht g (t • X) (by rw [hX, sq, mul_smul]), reduce_smul]

theorem symbol_surjective [IsDomain O] [IsLocalRing O] (ht : t ≠ 0) (hn : ¬ IsUnit t) :
    Function.Surjective (symbol (r := r) t) := by
  intro A
  choose a ha using fun i j => Ideal.Quotient.mk_surjective (A i j)
  let X : M := Matrix.of a
  let g : level r t := ⟨(level_unit hn X).unit, mem_level.mpr ⟨X,rfl⟩⟩
  refine ⟨g, ?_⟩
  rw [symbol_eq ht g X rfl]
  exact Matrix.ext ha

theorem symbol_conj [IsDomain O] (ht : t ≠ 0) (x : level r t) (g : Mˣ) :
    ∃ y : level r t, x.val * g = g * y.val ∧
      symbol t y = (reduction t).mapMatrix g.inv * symbol t x * (reduction t).mapMatrix g.val := by
  obtain ⟨X,hX⟩ := mem_level.mp x.property
  let Y := g.inv * X * g.val
  have he : (g⁻¹ * x.val * g).val = 1 + t • Y := by
    change g.inv * x.val.val * g.val = _
    rw [hX, mul_add, add_mul, mul_one, g.inv_val, Matrix.mul_smul, Matrix.smul_mul]
  let y : level r t := ⟨_, mem_level.mpr ⟨Y, he⟩⟩
  refine ⟨y, ?_, ?_⟩
  · change x.val * g = g * (g⁻¹ * x.val * g)
    rw [← mul_assoc, mul_inv_cancel_left]
  · rw [symbol_eq ht y Y he, symbol_eq ht x X hX, show Y = _ from rfl, map_mul, map_mul]

theorem lift_matrix [IsLocalRing O] (hs : ¬ IsUnit s)
    (A : Matrix (Fin (r+1)) (Fin (r+1)) (O ⧸ ideal t))
    (hA : ∀ i j, (A - 1) i j ∈ (ideal s).map (reduction t)) :
    ∃ g : level r s, (reduction t).mapMatrix g.val.val = A := by
  have h : ∀ i j, ∃ b : O, reduction t (s * b) = (A - 1) i j := by
    intro i j
    obtain ⟨a,ha,ha'⟩ := (Ideal.mem_map_iff_of_surjective (reduction t)
      Ideal.Quotient.mk_surjective).mp (hA i j)
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    exact ⟨b,ha'⟩
  choose b hb using h
  let X : M := Matrix.of b
  let g : level r s := ⟨(level_unit hs X).unit, mem_level.mpr ⟨X,rfl⟩⟩
  refine ⟨g, ?_⟩
  change (reduction t).mapMatrix (1 + s • X) = A
  have hh : (reduction t).mapMatrix (s • X) = A - 1 := Matrix.ext hb
  rw [map_add, map_one, hh, add_sub_cancel]

end PrincipalLayer

open PrincipalLayer

/-- An eigenvector at level `t` forces many fixed vectors at level `t²`. -/
def KPPrincipalOrbitBoundStatement : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsLocalRing O] (r : ℕ) (s t : O),
    ¬ IsUnit s → t ≠ 0 → s ∣ t →
  let I := (ideal s).map (reduction t)
  ∀ [Fintype I] (ψ : (O ⧸ ideal t) → ℂ), ψ 0 = 1 →
    (∀ a b, (∀ z, ψ (z * a) = ψ (z * b)) → a = b) →
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (level r s) V),
    let W := fixedVectors ρ ((level r (t ^ 2)).subgroupOf (level r s))
    ∀ [FiniteDimensional ℂ W] (v : V), v ≠ 0 →
      (∀ (x : level r t) (hx : x.val ∈ level r s),
        ρ ⟨x.val,hx⟩ v = ψ (trace (symbol t x * kpWhittakerShift r _)) • v) →
      Fintype.card I ^ ((r+1)*r) ≤ Module.finrank ℂ W

set_option maxHeartbeats 1000000 in
theorem kpPrincipalOrbitBound : KPPrincipalOrbitBoundStatement := by
  intro O _ _ _ r s t hs ht hst I _ ψ hψ hsep V _ _ ρ W _ v hv he
  let N := (level r t).subgroupOf (level r s)
  let p := fun x : N => symbol t (r := r) ⟨x.val.val,x.property⟩
  refine kpWhittakerOrbitBound r _ I ψ hψ hsep _ N p ?_ ?_ V ρ W ?_ v hv ?_
  · intro A
    obtain ⟨x,hx⟩ := symbol_surjective ht (fun h => hs (isUnit_of_dvd_unit hst h)) A
    exact ⟨⟨⟨x.val, level_le hst x.property⟩,x.property⟩,hx⟩
  · intro A hA
    obtain ⟨g,hg⟩ := lift_matrix hs A hA
    refine ⟨g, Units.map ((reduction t).mapMatrix (m := Fin (r+1))).toMonoidHom g.val,hg,?_⟩
    intro x
    obtain ⟨y,hy,hy'⟩ := symbol_conj ht (r := r) ⟨x.val.val,x.property⟩ g.val
    exact ⟨⟨⟨y.val,level_le hst y.property⟩,y.property⟩,Subtype.ext hy,hy'⟩
  · intro w hw x
    have hx : x.val.val ∈ level r t := level_le (dvd_pow_self t (by decide : 2 ≠ 0)) x.property
    exact hw ⟨x.val,hx⟩ (symbol_zero ht ⟨_,hx⟩ x.property)
  · intro x
    exact he ⟨x.val.val,x.property⟩ x.val.property

end Langlands.KazhdanPatterson
