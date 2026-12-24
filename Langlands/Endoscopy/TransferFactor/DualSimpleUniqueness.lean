import Langlands.Endoscopy.TransferFactor.DualTitsCocycle
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Uniqueness of a dual simple Tits representative -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.TransferFactor

open Multiplicative Langlands.Endoscopy.Parameter

universe u v w x

section Group

variable {G : Type*} [Group G] {U : Subgroup G} {k T : G}

private theorem shift_mem (hk : k ∈ Subgroup.normalizer U) (hT : T ∈ Subgroup.normalizer U)
    (hc : T * k = k * T) {z : G} (hz : z ∈ U) :
    (z⁻¹ * k * z)⁻¹ * (T * (z⁻¹ * k * z) * T⁻¹) ∈ U := by
  let a := z⁻¹ * (k * z * k⁻¹)
  have ha : a ∈ U := U.mul_mem (U.inv_mem hz) ((Subgroup.mem_normalizer_iff.mp hk z).mp hz)
  have he : z⁻¹ * k * z = a * k := by unfold a; group
  rw [he, ← mul_assoc T a k, mul_assoc (T * a), show k * T⁻¹ = T⁻¹ * k by
    exact (Commute.symm (show Commute T k from hc)).inv_right]
  have h : a⁻¹ * (T * a * T⁻¹) ∈ U :=
    U.mul_mem (U.inv_mem ha) ((Subgroup.mem_normalizer_iff.mp hT a).mp ha)
  convert (Subgroup.mem_normalizer_iff''.mp hk _).mp h using 1
  group

/-- Compare the two expressions `m = X Y X` and `k m = X Z X`. -/
private theorem lift_ratio_one {X Y Z m : G} (hX : X ∈ U) (hm : m = X * Y * X)
    (hkm : k * m = X * Z * X) (hk : k ∈ Subgroup.normalizer U)
    (hT : T ∈ Subgroup.normalizer U) (hc : T * k = k * T)
    (hY : T * Y * T⁻¹ = Y * Y) (hZ : T * Z * T⁻¹ = Z * Z)
    (hc' : (m * T * m⁻¹) * k = k * (m * T * m⁻¹))
    (hU : ∀ y ∈ U, (m * T * m⁻¹) * y * (m * T * m⁻¹)⁻¹ = y * y) : k = 1 := by
  have hd : X⁻¹ * k * X = Z * Y⁻¹ := by
    rw [show k = X * Z * X * m⁻¹ from by rw [← hkm]; group, hm]
    group
  have h := shift_mem hk hT hc hX
  rw [hd, show T * (Z * Y⁻¹) * T⁻¹ = (T * Z * T⁻¹) * (T * Y * T⁻¹)⁻¹ by group,
    hZ, hY] at h
  let a := (X * X)⁻¹ * k * (X * X)
  have hb : m * a * m⁻¹ ∈ U := by
    have he : m * a * m⁻¹ = X * ((Z * Y⁻¹)⁻¹ * (Z * Z * (Y * Y)⁻¹)) * X⁻¹ := by
      unfold a
      rw [hm, show Z = X⁻¹ * k * X * Y from by rw [hd]; group]
      group
    rw [he]
    exact U.mul_mem (U.mul_mem hX h) (U.inv_mem hX)
  have h2 : T * a * T⁻¹ = a * a := by
    have e := hU _ hb
    calc T * a * T⁻¹ = m⁻¹ * ((m * T * m⁻¹) * (m * a * m⁻¹) * (m * T * m⁻¹)⁻¹) * m := by group
      _ = a * a := by rw [e]; group
  have ha : a ∈ U := by
    have e : a⁻¹ * (T * a * T⁻¹) ∈ U := shift_mem hk hT hc (U.mul_mem hX hX)
    rwa [h2, inv_mul_cancel_left] at e
  have hkU : k ∈ U := by
    convert U.mul_mem (U.mul_mem (U.mul_mem hX hX) ha) (U.inv_mem (U.mul_mem hX hX)) using 1
    unfold a
    group
  have he := hU k hkU
  rw [hc', mul_inv_cancel_right] at he
  exact left_eq_mul.mp he

end Group

variable {W : Type u} [Group W] {n : ℕ} {grp : Subgroup (ComplexGL n × W)}
  {ι : Type v} {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} {b : P.Base} {i : ι}
  {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {x : ι → Multiplicative ℂ →* ComplexGL n}
  {s : W → ComplexGL n} {m m' : ComplexGL n}

private theorem half_point (P : RootPairing ι ℤ X Y) (i : ι) :
    ∃ t : Multiplicative Y →* ℂˣ, (t (ofAdd (-P.coroot i)) : ℂ) = 2 := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (2 : ℂ) zero_lt_two
  have hn : a ≠ 0 := by intro h; rw [h] at ha; norm_num at ha
  let c := Units.mk0 a hn
  refine ⟨(tensorPoint P.toLinearMap c (P.root i))⁻¹, ?_⟩
  rw [MonoidHom.inv_apply, ofAdd_neg, map_inv, inv_inv]
  change ((c ^ P.toLinearMap (P.root i) (P.coroot i) : ℂˣ) : ℂ) = 2
  rw [RootPairing.root_coroot_eq_pairing, RootPairing.pairing_same, Units.val_zpow_eq_zpow_val]
  norm_cast

private theorem root_double {y : Y} {v : Multiplicative ℂ →* ComplexGL n}
    (h : IsDualRootHom grp j y v) {t : Multiplicative Y →* ℂˣ} (ht : (t (ofAdd y) : ℂ) = 2)
    (c : Multiplicative ℂ) : j t * v c * (j t)⁻¹ = v c * v c := by
  rw [h.2, ht, two_mul, ofAdd_add, ofAdd_toAdd]
  exact map_mul _ _ _

private theorem normalizes_root {y : Y} {v : Multiplicative ℂ →* ComplexGL n}
    (h : IsDualRootHom grp j y v) (t : Multiplicative Y →* ℂˣ) :
    j t ∈ Subgroup.normalizer v.range := by
  have he (r : Multiplicative Y →* ℂˣ) (g : ComplexGL n) (hg : g ∈ v.range) :
      j r * g * (j r)⁻¹ ∈ v.range := by
    obtain ⟨c, rfl⟩ := hg
    exact ⟨_, (h.2 r c).symm⟩
  refine Subgroup.mem_normalizer_iff.mpr fun g => ⟨he t g, fun hg => ?_⟩
  have e := he t⁻¹ _ hg
  rw [show j t⁻¹ = (j t)⁻¹ from map_inv j t, inv_inv] at e
  convert e using 1
  group

theorem IsDualSimpleTitsElement.mem (h : IsDualSimpleTitsElement grp P j x i m)
    (hx : IsDualRootHom grp j (P.coroot i) (x i)) : (m, (1 : W)) ∈ grp := by
  obtain ⟨v, hv, rfl, -⟩ := h
  simpa using grp.mul_mem (grp.mul_mem (hx.1 (ofAdd 1)) (hv.1 (ofAdd (-1)))) (hx.1 (ofAdd 1))

/-- The torus centralizer condition and equivariance of the positive root map
determine the representative even for abstract negative root maps. -/
theorem IsDualSimpleTitsElement.unique_of_centralizer (h : IsDualSimpleTitsElement grp P j x i m)
    (h' : IsDualSimpleTitsElement grp P j x i m')
    (hc : ∀ g : ComplexGL n, (g, (1 : W)) ∈ grp → (∀ t, g * j t = j t * g) → g ∈ j.range)
    (hx : IsDualRootHom grp j (P.coroot i) (x i)) : m = m' := by
  have hr : (m⁻¹ * m', (1 : W)) ∈ grp := by
    simpa using grp.mul_mem (grp.inv_mem (h.mem hx)) (h'.mem hx)
  obtain ⟨v, hv, hm, hact⟩ := h
  obtain ⟨v', hv', hm', hact'⟩ := h'
  obtain ⟨r, hr⟩ := hc _ hr (by
    intro t
    calc m⁻¹ * m' * j t = m⁻¹ * (m' * j t * m'⁻¹) * m' := by group
      _ = j t * (m⁻¹ * m') := by rw [hact', ← hact]; group)
  let σ := (P.coreflection i).toLinearMap.toAddMonoidHom.toMultiplicative
  have hk : j (r.comp σ) * m = m' := by
    rw [show j (r.comp σ) = m * j r * m⁻¹ from (hact r).symm, hr]
    group
  obtain ⟨t, ht⟩ := half_point P i
  have ht' : (t.comp σ (ofAdd (P.coroot i)) : ℂ) = 2 := by
    change (t (ofAdd (P.coreflection i (P.coroot i))) : ℂ) = 2
    rw [P.coreflection_apply_self, ht]
  have he : j (r.comp σ) = 1 := by
    refine lift_ratio_one (U := (x i).range) ⟨ofAdd 1, rfl⟩ hm (hk.trans hm')
      (normalizes_root hx _) (normalizes_root hx t) ?_ (root_double hv ht _)
      (root_double hv' ht _) ?_ ?_
    · exact (Commute.all t (r.comp σ)).map j
    · rw [hact]
      exact (Commute.all (t.comp σ) (r.comp σ)).map j
    · rintro _ ⟨c, rfl⟩
      rw [hact]
      exact root_double hx ht' c
  rwa [he, one_mul] at hk

/-- The splitting determines the simple Tits representative whenever it exists. -/
theorem IsDualSimpleTitsElement.unique (h : IsDualSimpleTitsElement grp P j x i m)
    (h' : IsDualSimpleTitsElement grp P j x i m') (hs : IsDualSplitting grp P b j x s)
    (hi : i ∈ b.support) : m = m' :=
  h.unique_of_centralizer h' hs.centralizer_le (hs.root_hom i hi)

namespace DualTits

/-- One family of simple representatives satisfying the braid relations. -/
def HasBraidLifts (grp : Subgroup (ComplexGL n × W)) (b : P.Base)
    (j : (Multiplicative Y →* ℂˣ) →* ComplexGL n)
    (x : ι → Multiplicative ℂ →* ComplexGL n) : Prop :=
  ∃ f : b.support → ComplexGL n,
    (∀ a : b.support, IsDualSimpleTitsElement grp P j x a (f a)) ∧
      ∀ a c : b.support,
        let d := orderOf (RootPairing.weylGroup.ofIdx P a * RootPairing.weylGroup.ofIdx P c)
        ((CoxeterSystem.alternatingWord a c d).map f).prod =
          ((CoxeterSystem.alternatingWord c a d).map f).prod

theorem HasBraidLifts.simpleLifts (h : HasBraidLifts grp b j x)
    (hs : IsDualSplitting grp P b j x s) : SimpleLifts grp b j x := by
  obtain ⟨f, hf, hb⟩ := h
  constructor
  · intro a ha
    exact ⟨f ⟨a, ha⟩, hf ⟨a, ha⟩, fun _ he => he.unique (hf ⟨a, ha⟩) hs ha⟩
  · intro g hg
    have he : g = f := funext fun a => (hg a).unique (hf a) hs a.2
    rwa [he]

theorem SimpleLifts.hasBraidLifts (h : SimpleLifts grp b j x) : HasBraidLifts grp b j x :=
  ⟨simpleTits h, simpleTits_spec h, h.braid _ (simpleTits_spec h)⟩

theorem simpleLifts_of_subsingleton (hs : IsDualSplitting grp P b j x s)
    (hr : Subsingleton b.support)
    (he : ∀ a ∈ b.support, ∃ m, IsDualSimpleTitsElement grp P j x a m) :
    SimpleLifts grp b j x := by
  apply HasBraidLifts.simpleLifts _ hs
  refine ⟨fun a => (he a a.2).choose, fun a => (he a a.2).choose_spec, ?_⟩
  intro a c
  rw [hr.elim a c]

end DualTits

end Langlands.Endoscopy.TransferFactor
