import Langlands.Stabilization.Geometric.LeviRearrangement
import Mathlib.Tactic.FieldSimp

/-! # Stabilizer counts for the geometric Levi rearrangement -/

open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

namespace LeviPairOrbit

private theorem card_ne (G : Type*) [Group G] [Finite G] : (Nat.card G : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Nat.card_pos.ne'

private theorem orbit_size (X : MarkedAction) :
    (Nat.card X.Orbit : ℂ) = (Nat.card X.group : ℂ) / Nat.card X.stab := by
  apply (eq_div_iff (card_ne X.stab)).mpr
  rw [← Nat.cast_mul, ← Nat.card_prod]
  exact congrArg Nat.cast (Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup X.group X.point))

private theorem exact_size {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Surjective f) :
    (Nat.card G : ℂ) = (Nat.card f.ker : ℂ) * Nat.card H := by
  rw [← Nat.cast_mul, Subgroup.card_ker_mul_card_of_surjective hf]

private theorem weyl (X : LeviWeylAction) :
    (Nat.card X.levis.Orbit : ℂ) * X.ratio = (Nat.card X.relative.group : ℂ)⁻¹ := by
  rw [orbit_size, exact_size X.onto, LeviWeylAction.ratio]
  field_simp [card_ne X.levis.group, card_ne X.project.ker, card_ne X.relative.group]
  exact div_self (card_ne X.project.ker)

private theorem left (X : LeviPairOrbit) :
    (Nat.card X.Left : ℂ) * X.leftWeight =
      (X.kernelRatio : ℂ) / X.centerG / Nat.card X.extensions.stab := by
  have he : Nat.card X.forget.ker = Nat.card X.prime.relative.group :=
    Nat.card_congr X.inner.toEquiv
  rw [Left, Nat.card_prod, Nat.cast_mul, leftWeight, mul_mul_mul_comm, weyl,
    orbit_size, groupCoefficient, exact_size X.forget_onto, he]
  field_simp [card_ne X.outer.group, card_ne X.outer.stab,
    card_ne X.prime.relative.group, Nat.cast_ne_zero.mpr X.centerG_pos.ne']

private theorem right (X : LeviPairOrbit) :
    (Nat.card X.Right : ℂ) * X.rightWeight =
      (X.kernelRatio : ℂ) / X.centerG / Nat.card X.extensions.stab := by
  rw [Right, Nat.card_prod, Nat.card_prod, Nat.cast_mul, Nat.cast_mul, rightWeight,
    mul_assoc X.ambient.ratio, mul_mul_mul_comm, weyl, orbit_size, orbit_size,
    exact_size X.restrict_onto, leviCoefficient, extensionCoefficient]
  field_simp [card_ne X.ambient.relative.group, card_ne X.ambient.relative.stab,
    card_ne X.restrict.ker, card_ne X.extensions.stab,
    Nat.cast_ne_zero.mpr X.centerG_pos.ne', Nat.cast_ne_zero.mpr X.centerR_pos.ne']
  exact mul_div_mul_left _ _ (mul_ne_zero (card_ne X.ambient.relative.stab)
    (card_ne X.restrict.ker))

private theorem pair_count (X : LeviPairOrbit) :
    (Nat.card X.Left : ℂ) * X.leftWeight = (Nat.card X.Right : ℂ) * X.rightWeight :=
  (left X).trans (right X).symm

private theorem sum_orbits {P I : Type*} {T : P → Type*} (π : I → P)
    (e : OrbitLabels π T) (ht : ∀ p, Finite (T p)) (a s : P → ℂ)
    (hs : (Function.support s).Finite) :
    (Function.support fun i => a (π i) * s (π i)).Finite ∧
    (∑ᶠ i, a (π i) * s (π i)) = ∑ p ∈ hs.toFinset, (Nat.card (T p) : ℂ) * a p * s p := by
  have hf : ∀ p, {i | π i = p}.Finite := by
    intro p
    have := ht p
    exact Set.finite_coe_iff.mp (Finite.of_equiv (T p) (e p).some.symm)
  let t := fun p => (hf p).toFinset
  have mem (p : P) (i : I) : i ∈ t p ↔ π i = p := (hf p).mem_toFinset
  have hsub : (Function.support fun i => a (π i) * s (π i)) ⊆ ↑(hs.toFinset.biUnion t) := by
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨π i, hs.mem_toFinset.mpr (right_ne_zero_of_mul hi),
      (mem _ _).mpr rfl⟩
  have hd : (↑hs.toFinset : Set P).PairwiseDisjoint t := by
    intro p _ q _ hpq
    exact Finset.disjoint_left.mpr fun i hi hj =>
      hpq (((mem p i).mp hi).symm.trans ((mem q i).mp hj))
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_biUnion hd]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hc : (t p).card = Nat.card (T p) := by
    rw [← Nat.card_congr (e p).some, Nat.card_coe_set_eq,
      Set.ncard_eq_toFinset_card _ (hf p)]
  calc
    _ = ∑ _i ∈ t p, a p * s p := Finset.sum_congr rfl fun i hi => by rw [(mem p i).mp hi]
    _ = _ := by rw [Finset.sum_const, hc, nsmul_eq_mul, mul_assoc]

private theorem rearrange {P I J : Type*} {T U : P → Type*} (π : I → P) (ρ : J → P)
    (e : OrbitLabels π T) (d : OrbitLabels ρ U) (ht : ∀ p, Finite (T p))
    (hu : ∀ p, Finite (U p)) (a b : P → ℂ)
    (h : ∀ p, (Nat.card (T p) : ℂ) * a p = (Nat.card (U p) : ℂ) * b p) :
    OrbitRearrangement π ρ a b := by
  intro s hs
  obtain ⟨hl, el⟩ := sum_orbits π e ht a s hs
  obtain ⟨hr, er⟩ := sum_orbits ρ d hu b s hs
  exact ⟨hl, hr, el.trans ((Finset.sum_congr rfl fun p _ => congrArg (· * s p) (h p)).trans er.symm)⟩

private theorem finite_orbit (X : MarkedAction) : Finite X.Orbit :=
  Set.finite_coe_iff.mpr (Finite.finite_mulAction_orbit X.point)

end LeviPairOrbit

open LeviPairOrbit

/-- Stabilizer orders account for both the change of the endoscopic
summation and the change of Weyl group on the contributing classes. -/
theorem leviRearrangement : LeviRearrangementStatement.{u,v,w,r} := by
  refine ⟨weyl, pair_count, ?_⟩
  intro P I J π ρ
  constructor
  · intro X e d
    apply rearrange π ρ e d _ _ _ _ (fun p => pair_count (X p))
    · intro p
      have := finite_orbit (X p).outer
      have := finite_orbit (X p).prime.levis
      exact inferInstanceAs (Finite ((X p).outer.Orbit × (X p).prime.levis.Orbit))
    · intro p
      have := finite_orbit (X p).ambient.levis
      have := finite_orbit (X p).ambient.relative
      have := finite_orbit (X p).extensions
      exact inferInstanceAs (Finite ((X p).ambient.levis.Orbit ×
        (X p).ambient.relative.Orbit × (X p).extensions.Orbit))
  · intro X Y e d hi
    apply rearrange π ρ e d (fun p => finite_orbit _) (fun p => finite_orbit _)
    intro p
    rw [weyl, weyl, Nat.card_congr (hi p).some.toEquiv]

end Langlands.Stabilization.Geometric
