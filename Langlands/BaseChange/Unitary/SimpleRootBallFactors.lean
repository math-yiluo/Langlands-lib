import Langlands.BaseChange.Unitary.UnramifiedHyperspecialChamberProof
import Langlands.BaseChange.Unitary.UnramifiedSimpleRootBalls
import Langlands.BaseChange.Unitary.SimpleRootBallRecursion

/-! # Integral opposite factors and the height on a simple root group -/

noncomputable section

open MeasureTheory Langlands.Group.RelativeWeyl
open scoped ENNReal NNReal

namespace Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]
    {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
    (i : Fin R.count) (n : B.WeylRepresentative)

/-- Iwasawa decomposition with an opposite factor in the specified subgroup. -/
def Factor (J : Subgroup G) (x : G) (m : ℕ) : Prop :=
  ∃ (p : B.borel.P) (v : G), v ∈ B.opposite ∧ v ∈ J ∧
    (n.element : G)⁻¹ * x = (p : G) * v ∧
    T.valuation (B.borel.projection p) = Multiplicative.ofAdd (m • R.coroot i)

lemma factor_of_pair {J : Subgroup G} {x a b : G} {m : ℕ} (ha :
    (n.element : G)⁻¹ * a * (n.element : G) ∈ B.borel.U)
    (hb : b ∈ B.opposite) (hbJ : b ∈ J) (t : B.borel.M)
    (he : (n.element : G)⁻¹ * (a * x * b) = (t : G))
    (ht : T.valuation t = Multiplicative.ofAdd (m • R.coroot i)) :
    Factor R i n J x m := by
  refine ⟨B.borel.combine ⟨_, B.borel.U.inv_mem ha⟩ t, b⁻¹,
    B.opposite.inv_mem hb, J.inv_mem hbJ, ?_, by simpa using ht⟩
  rw [B.borel.combine_val, ← he]
  change _ = ((n.element : G)⁻¹ * a * (n.element : G))⁻¹ * _ * _
  group

lemma reflection_difference (hn : n.classOf = R.reflection i) (t : B.borel.M)
    (ht : R.root i (T.valuation t).toAdd = 2) :
    (T.valuation (torusAction B.borel.M n.classOf⁻¹ t)).toAdd =
      (T.valuation t).toAdd - (2 : ℕ) • R.coroot i := by
  rw [R.valuation_equivariant, hn]
  let σ := (R.action (R.reflection i)⁻¹ (T.valuation t)).toAdd
  have he : (T.valuation t).toAdd = σ - R.root i σ • R.coroot i := by
    rw [← R.reflection_action]
    change _ = (R.action (R.reflection i) (R.action (R.reflection i)⁻¹
      (T.valuation t))).toAdd
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have hr : R.root i σ = -2 := by
    rw [he, map_sub, map_zsmul, R.coroot_pairing, smul_eq_mul] at ht
    omega
  change σ = _
  rw [he, hr, neg_smul, sub_neg_eq_add, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
    natCast_zsmul, add_sub_cancel_right]

lemma factor_step (hn : n.classOf = R.reflection i) (t : B.borel.M)
    (ht : R.root i (T.valuation t).toAdd = 2)
    (hopp : ∀ v ∈ B.opposite, v ∈ B.level.subgroup →
      (t : G)⁻¹ * v * t ∈ B.opposite ∧ (t : G)⁻¹ * v * t ∈ B.level.subgroup)
    {x : G} {m : ℕ} (hx : Factor R i n B.level.subgroup x m) :
    Factor R i n B.level.subgroup ((t : G)⁻¹ * x * t) (m + 2) := by
  obtain ⟨p, v, hv, hvK, he, hp⟩ := hx
  let w := torusAction B.borel.M n.classOf⁻¹ t
  have hw : (w : G) = (n.element : G)⁻¹ * (t : G) * n.element := by
    unfold w BorelData.WeylRepresentative.classOf
    rw [← QuotientGroup.mk_inv, torusAction_mk_apply]
    simp
  refine ⟨(B.borel.sectionM w)⁻¹ * p * B.borel.sectionM t, _,
    (hopp v hv hvK).1, (hopp v hv hvK).2, ?_, ?_⟩
  · simp only [Subgroup.coe_mul, Subgroup.coe_inv, B.borel.sectionM_val, hw]
    rw [show (p : G) = (n.element : G)⁻¹ * x * v⁻¹ by rw [he, mul_inv_cancel_right]]
    group
  · simp only [map_mul, map_inv, B.borel.projection_sectionM, hp]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, w, reflection_difference R i n hn t ht,
      add_smul]
    abel

variable [IsTopologicalGroup G]

lemma valuation_of_level (p : B.borel.P) (hp : (p : G) ∈ B.level.subgroup) :
    T.valuation (B.borel.projection p) = 1 := by
  rw [← MonoidHom.mem_ker, T.ker_valuation]
  exact T.projection_mem_level p hp

lemma factor_one_nonintegral {J : Subgroup G} (hJ : J ≤ B.level.subgroup)
    {x : G} (hx : Factor R i n J x 1) : x ∉ B.level.subgroup := by
  intro hk
  obtain ⟨p, v, _, hv, he, hp⟩ := hx
  have hpK : (p : G) ∈ B.level.subgroup := by
    rw [show (p : G) = (n.element : G)⁻¹ * x * v⁻¹ by rw [he, mul_inv_cancel_right]]
    exact B.level.subgroup.mul_mem
      (B.level.subgroup.mul_mem (B.level.subgroup.inv_mem n.mem_level) hk)
      (B.level.subgroup.inv_mem (hJ hv))
  rw [valuation_of_level p hpK, one_smul] at hp
  have h := congrArg (fun z => R.root i (Multiplicative.toAdd z)) hp
  simp [R.coroot_pairing] at h

/-- A congruence opposite factor permits a right translation by an integral
positive unipotent while preserving the height and an integral opposite factor. -/
lemma factor_right {J : Subgroup G}
    (hnorm : ∀ v ∈ J, ∀ y ∈ B.level.subgroup, y⁻¹ * v * y ∈ J)
    (hcell : ∀ g ∈ J, ∃ (q : B.borel.P) (w : G), (q : G) ∈ B.level.subgroup ∧
      w ∈ B.opposite ∧ w ∈ B.level.subgroup ∧ g = (q : G) * w)
    {x y : G} {m : ℕ} (hx : Factor R i n J x m) (hy : y ∈ B.borel.U)
    (hyk : y ∈ B.level.subgroup) : Factor R i n B.level.subgroup (x * y) m := by
  obtain ⟨p, v, _, hv, he, hp⟩ := hx
  obtain ⟨q, w, hq, hw, hwk, heq⟩ := hcell _ (hnorm v hv y hyk)
  refine ⟨p * B.borel.sectionU ⟨y, hy⟩ * q, w, hw, hwk, ?_, ?_⟩
  · rw [← mul_assoc, he]
    simp only [Subgroup.coe_mul, B.borel.sectionU_val]
    rw [mul_assoc _ (q : G), ← heq]
    group
  · simp only [map_mul, B.borel.projection_sectionU, hp, mul_one,
      valuation_of_level (T := T) q hq]

attribute [local instance] subgroupMeasurableSpace

open MeasureTheory.Measure

local notation "V" => B.intertwiningRadical n
local notation "K" => B.level.subgroup

variable [LocallyCompactSpace G]

/-- Passage from geometric root group data to the normalized balls for one ray.
Here `Z` is the group of integral long-root points and `D` its reduction kernel. -/
theorem of_geometry (hn : n.classOf = R.reflection i) (t : B.borel.M)
    (ht : R.root i (T.valuation t).toAdd = 2)
    (C : V ≃ₜ* V) (hC : ∀ x : V, (C x : G) = (t : G) * x * (t : G)⁻¹)
    (hc : letI := locallyCompactSpace_of_isClosed (B.isClosed_intertwiningRadical n)
          mulEquivHaarChar C.symm = ((R.kind i).qRoot T.q : ℝ≥0) ^ 2 * (R.kind i).qHalf T.q)
    (J : Subgroup G) (hJ : J ≤ K) (hJo : IsOpen (J : Set G))
    (hi : (J.subgroupOf V).relIndex ((K).subgroupOf V) =
      (R.kind i).qRoot T.q * (R.kind i).qHalf T.q)
    (hCK : ∀ x : V, (x : G) ∈ K → (C x : G) ∈ J)
    (he : ∀ x : V, ∃ l : ℕ, (C^[l] x : G) ∈ K)
    (hopp : ∀ v ∈ B.opposite, v ∈ K →
      (t : G)⁻¹ * v * t ∈ B.opposite ∧ (t : G)⁻¹ * v * t ∈ K)
    (hnorm : ∀ v ∈ J, ∀ y ∈ K, y⁻¹ * v * y ∈ J)
    (hcell : ∀ g ∈ J, ∃ (q : B.borel.P) (w : G), (q : G) ∈ K ∧
      w ∈ B.opposite ∧ w ∈ K ∧ g = (q : G) * w)
    (hprim : ∀ x : V, (x : G) ∈ K → (x : G) ∉ J → Factor R i n K x 0)
    {Z : Type u} [Group Z] (D : Subgroup Z) (hD : D.index = (R.kind i).qRoot T.q)
    (s : Z →* V) (hs : ∀ z, (C (s z) : G) ∈ J)
    (hlong : ∀ z ∉ D, Factor R i n J (s z) 1) :
    ∃ d : V → ℕ,
      (∀ x : V, ∃ p : B.borel.P, ∃ κ : K,
        (n.element : G)⁻¹ * (x : G) = (p : G) * κ ∧
        T.valuation (B.borel.projection p) = Multiplicative.ofAdd (d x • R.coroot i)) ∧
      ∀ m : ℕ, MeasurableSet {x | d x ≤ m} ∧
        levelHaarOn B.level V (B.isClosed_intertwiningRadical n) {x | d x ≤ m} =
          ((R.kind i).qRoot T.q : ℝ≥0∞) ^ m * ((R.kind i).qHalf T.q : ℝ≥0∞) ^ (m / 2) := by
  have := locallyCompactSpace_of_isClosed (B.isClosed_intertwiningRadical n)
  let μ := levelHaarOn B.level V (B.isClosed_intertwiningRadical n)
  let A := (K).subgroupOf V
  let N := J.subgroupOf V
  let L := N.comap C.toMonoidHom
  have hA : μ A = 1 := levelHaarOn_level B.level (B.isClosed_intertwiningRadical n)
  have hAc : IsCompact (A : Set V) :=
    (BorelData.restrictLevel B.level V (B.isClosed_intertwiningRadical n)).isCompact
  have hAo : IsOpen (A : Set V) := B.level.openSubgroup.isOpen.preimage continuous_subtype_val
  have hNo : IsOpen (N : Set V) := hJo.preimage continuous_subtype_val
  have hNA : N ≤ A := fun _ h => hJ h
  have hAL : A ≤ L := fun x => hCK x
  have hcard : A.relIndex L = D.index :=
    (first_index μ C A N _ _ hA hAc hAo hNo hNA hi hc hAL).trans hD.symm
  have hne : D.index ≠ 0 := by
    rw [hD, RankOneKind.qRoot]
    exact pow_ne_zero _ (ne_of_gt (lt_trans Nat.zero_lt_one T.one_lt_q))
  have hsep : ∀ z w, (s z)⁻¹ * s w ∈ A → z⁻¹ * w ∈ D := by
    intro z w hz
    by_contra h
    apply factor_one_nonintegral R i n hJ (hlong _ h)
    rw [map_mul, map_inv]
    exact hz
  have hodd : ∀ x : V, x ∉ A → C x ∈ N → Factor R i n K x 1 := by
    intro x hx hxN
    obtain ⟨z, hz, hk⟩ := cover_first A L D s (map_one s) hs hsep hcard hne x hxN hx
    have h := factor_right R i n hnorm hcell (hlong z hz)
      (((s z)⁻¹ * x).property.1) hk
    simpa using h
  have step : ∀ (x : V) m, Factor R i n K (C x) m → Factor R i n K x (m + 2) := by
    intro x m hf
    have h := factor_step R i n hn t ht hopp hf
    rw [hC] at h
    simpa [mul_assoc] using h
  let P := fun (x : V) (m : ℕ) => (x ∈ A ∧ m = 0) ∨ Factor R i n K x m
  obtain ⟨d, hd, hvol⟩ := assemble μ C A N _ _ hA hAc hAo hNo hNA hi hc hAL he P
    (fun _ hx => .inl ⟨hx, rfl⟩) (fun x hx hy => .inr (hodd x hx hy))
    (fun x hx hy => .inr (step x 0 (hprim _ hx hy)))
    (fun x m hx hp => .inr (step x m (hp.resolve_left (fun h => hx h.1))))
  refine ⟨d, fun x => ?_, hvol⟩
  rcases hd x with ⟨hx, hm⟩ | ⟨p, v, _, hv, heq, hp⟩
  · refine ⟨1, ⟨_, (K).mul_mem ((K).inv_mem n.mem_level) hx⟩, ?_, ?_⟩ <;> simp [hm]
  · exact ⟨p, ⟨v, hv⟩, heq, hp⟩

end Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall
