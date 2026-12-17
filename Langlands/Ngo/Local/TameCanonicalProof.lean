import Langlands.Ngo.Local.TameCanonical
import Langlands.Ngo.Local.TameTransportProof
import Langlands.Ngo.Local.TameNeutralReductionProof

/-! # Independence of the tame quotient from coordinates and generators -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.LocalField.TameLaurent Multiplicative Representation

universe u v w z

variable {K : Type u} {L : Type v} [Field K] [Field L]
  [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
  [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
  [FiniteDimensional (LaurentSeries K) L] {c d : Coordinates K L}
  {ζ η : Kˣ} {σ : L ≃ₐ[LaurentSeries K] L}
  {I : Type w} [Group I] {X : Type u} [AddCommGroup X] {Y : Type z} [AddCommGroup Y]
  {θ : I →* (L ≃ₐ[LaurentSeries K] L)} {ρ : Representation ℤ I X} {τ : Representation ℤ I Y}
  {g i : I}

local notation "degL" => Module.finrank (LaurentSeries K) L

private theorem id_compatible (K : Type u) (L : Type v) [Field K] [Field L]
    [Algebra (PowerSeries K) L] : TameBaseCompatible (RingHom.id K) (RingHom.id L) := by
  apply RingHom.ext
  intro t
  change algebraMap (PowerSeries K) L (PowerSeries.map (RingHom.id K) t) = _
  rw [PowerSeries.map_id]
  rfl

/-- Two choices of coordinates give the same order on the same splitting field. -/
theorem tameOrder_independent (c d : Coordinates K L) (t : Lˣ) :
    tameOrder c t = tameOrder d t :=
  tameOrder_transport d c (id_compatible K L) rfl t

/-- The eigenvalue of a power of the rotation is independent of the coordinate used
to read it. -/
theorem tame_rotation_eigenvalue (hσ : IsGenerator c ζ σ) {a : ℕ}
    (hσ' : IsGenerator d η (σ ^ a)) : η = ζ ^ a := by
  have ht : ∀ j : ℕ, (tameOrder c (Units.map (σ ^ j).toMonoidHom (tameParameter d))).toAdd = 1 ∧
      tameLeading c (Units.map (σ ^ j).toMonoidHom (tameParameter d)) =
        ζ ^ j * tameLeading c (tameParameter d) := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero, pow_zero, one_mul]
      exact ⟨(congrArg toAdd (tameOrder_independent c d _)).trans (tame_parameter_spec d).1, rfl⟩
    | succ j ih =>
      rw [pow_succ' σ]
      let t := Units.map (σ ^ j).toMonoidHom (tameParameter d)
      change (tameOrder c (Units.map σ.toMonoidHom t)).toAdd = 1 ∧
        tameLeading c (Units.map σ.toMonoidHom t) = _
      rw [(tame_rotation hσ t).1, (tame_rotation hσ t).2, ih.1, ih.2, zpow_one,
        pow_succ' ζ, mul_assoc]
      exact ⟨rfl, rfl⟩
  have h := (ht a).2
  rw [tame_parameter_rotation hσ', map_mul, (tame_constant_spec c η).2] at h
  exact mul_right_cancel h

private theorem inertia_pow (hτ : ∀ i j, θ i = θ j → τ i = τ j)
    (hg : IsGenerator c ζ (θ g)) : ∀ j, ∃ a : ℕ, τ j = τ g ^ a := by
  intro j
  obtain ⟨a, ha⟩ := hg.2.1 (θ j)
  exact ⟨a, (hτ j (g ^ a) (by rw [map_pow, ha])).trans (map_pow τ g a)⟩

private theorem inertia_period (hρ : ∀ i j, θ i = θ j → ρ i = ρ j)
    (hg : IsGenerator c ζ (θ g)) : ρ g ^ degL = 1 := by
  have hθ : θ (g ^ degL) = θ 1 := by
    rw [map_pow, map_one, ← hg.1, pow_orderOf_eq_one]
  rw [← map_pow, hρ _ _ hθ, map_one]

/-- Descent for the entire inertia action is equivalent to descent for a chosen rotation. -/
theorem inertiaTorus_eq (hρ : ∀ i j, θ i = θ j → ρ i = ρ j)
    (hg : IsGenerator c ζ (θ g)) : inertiaTorus θ ρ = tameTorus (ρ g) (θ g) := by
  apply le_antisymm (iInf_le _ g)
  refine le_iInf fun j p hp => ?_
  obtain ⟨a, ha⟩ := hg.2.1 (θ j)
  have h : ρ j = ρ g ^ a := (hρ j (g ^ a) (by rw [map_pow, ha])).trans (map_pow ρ g a)
  rw [h, ← ha]
  clear h ha
  intro x
  induction a with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ a ih =>
    rw [pow_succ', pow_succ' (θ g), Module.End.mul_apply, hp, ih]
    rfl

/-- The formula for any representative persists in all compatible coordinates. -/
theorem tameRepresents_change (hρ : ∀ i j, θ i = θ j → ρ i = ρ j)
    (hζ : IsPrimitiveRoot (ζ : K) degL) (hg : IsGenerator c ζ (θ g))
    (hη : IsPrimitiveRoot (η : K) degL) (hi : IsGenerator d η (θ i))
    {p : Multiplicative X →* Lˣ} {y : X →ₗ[ℤ] ℤ} (hp : tameRepresents c ζ (ρ g) p y) :
    tameRepresents d η (ρ i) p y := by
  obtain ⟨a, ha⟩ := hg.2.1 (θ i)
  have hpow : ρ i = ρ g ^ a := (hρ i (g ^ a) (by rw [map_pow, ha])).trans (map_pow ρ g a)
  rw [← ha] at hi
  have he := tame_rotation_eigenvalue hg hi
  have hc : a.Coprime degL := by
    apply (hζ.pow_iff_coprime Module.finrank_pos a).mp
    rw [← Units.val_pow_eq_pow_val, ← he]
    exact hη
  have hu : ζ ^ degL = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hζ.pow_eq_one]; rfl)
  rw [he]
  exact (tameTransport c d _ _ (id_compatible K L) rfl).2.2 (ρ g) (ρ i)
    (LinearMap.id : X →ₗ[ℤ] X) ζ a (inertia_period hρ hg) hu hc
    (fun x => LinearMap.congr_fun hpow x) p y hp

omit [Algebra (PowerSeries K) L] [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
  [FiniteDimensional (LaurentSeries K) L] in
private theorem dual_factors (hρ : ∀ i j, θ i = θ j → ρ i = ρ j)
    (e : Y ≃ₗ[ℤ] (X →ₗ[ℤ] ℤ)) (he : ∀ i y x, e (τ i y) (ρ i x) = e y x) :
    ∀ i j, θ i = θ j → τ i = τ j := by
  intro i j hij
  apply LinearMap.ext
  intro y
  apply e.injective
  apply LinearMap.ext
  intro x
  have h : ρ i (ρ i⁻¹ x) = x := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have h' : ρ j (ρ i⁻¹ x) = x := by rw [← hρ _ _ hij, h]
  exact (congrArg (e (τ i y)) h.symm).trans (((he i y _).trans
    (he j y _).symm).trans (congrArg (e (τ j y)) h'))

theorem tameCanonical : TameCanonicalStatement.{u,v,w,z} := by
  rintro K L _ _ _ _ _ _ I _ X _ _ _ Y _ θ ρ τ e hρ he ⟨c, ζ, g, hζ, hg⟩
  have hτ := dual_factors hρ e he
  obtain ⟨q, ⟨hq, _, hrep⟩, _⟩ := tameQuotient c ζ (θ g) hζ hg (ρ g)
    (inertia_period hρ hg) τ g e (inertia_pow hτ hg) (he g)
  let j := MulEquiv.subgroupCongr (inertiaTorus_eq hρ hg)
  let f := q.comp j.toMonoidHom
  have hf (p : inertiaTorus θ ρ) (y : Y) :
      f p = ofAdd (Coinvariants.mk τ y) ↔ tameRepresents c ζ (ρ g) p.val (e y) :=
    hrep (j p) y
  refine ⟨f, ⟨hq.comp j.surjective, ?_⟩, ?_⟩
  · intro d η i hη hi
    have hfi (p : inertiaTorus θ ρ) (y : Y) :
        f p = ofAdd (Coinvariants.mk τ y) ↔ tameRepresents d η (ρ i) p.val (e y) :=
      (hf p y).trans ⟨tameRepresents_change hρ hζ hg hη hi, tameRepresents_change hρ hη hi hζ hg⟩
    refine ⟨hfi, ?_⟩
    intro p
    have hz := hfi p 0
    rw [map_zero, ofAdd_zero, map_zero, tameRepresents_zero_iff d η (inertia_period hρ hi)] at hz
    let pi := MulEquiv.subgroupCongr (inertiaTorus_eq hρ hi) p
    exact hz.trans (tameNeutralReduction d hi ρ i (inertia_pow hρ hi) pi).2.2
  · intro f' hf'
    apply MonoidHom.ext
    intro p
    obtain ⟨y, hy⟩ := Coinvariants.mk_surjective τ (f p).toAdd
    have hp : f p = ofAdd (Coinvariants.mk τ y) := congrArg ofAdd hy.symm
    exact (((hf'.2 c ζ g hζ hg).1 p y).mpr ((hf p y).mp hp)).trans hp.symm

end Langlands.Ngo.Local
