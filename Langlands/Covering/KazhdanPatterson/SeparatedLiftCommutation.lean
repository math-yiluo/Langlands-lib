import Langlands.Covering.KazhdanPatterson.DeterminantBlockFactors

/-! # Unipotent and Weyl lifts commute with lifts from a disjoint block -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL transvection)

private theorem pow_left_commute_of_projectedCommute {G E : Type*} [Group G] [Group E]
    (e : ℕ) (q : E →* G) (hc : q.ker ≤ Subgroup.center E) (hk : ∀ z ∈ q.ker, z ^ e = 1)
    {u v : E} (h : Commute (q u) (q v)) : Commute (u ^ e) v := by
  have h₀ : q (v * u * v⁻¹) = q u := by
    rw [map_mul, map_mul, map_inv, ← h.eq, mul_assoc, mul_inv_cancel, mul_one]
  have h₁ := pow_eq_of_map_eq_of_central_kernel e q hc hk h₀
  rw [conj_pow] at h₁
  calc
    u ^ e * v = (v * u ^ e * v⁻¹) * v := congrArg (· * v) h₁.symm
    _ = v * u ^ e := inv_mul_cancel_right _ _

variable {m n s : ℕ} {F E : Type*} [Field F] [Group E]
  {q : E →* SpecialLinearGroup (Fin (s + 1)) F} (e : ℕ) (he : (e : F) ≠ 0)
  (hq : Function.Surjective q) (hc : q.ker ≤ Subgroup.center E) (hk : ∀ z ∈ q.ker, z ^ e = 1)
  (f : Fin m ↪ Fin s) (f' : Fin n ↪ Fin s) (hdis : Disjoint (Set.range f) (Set.range f'))

/-- The canonical upper-unipotent lift restricted to the inserted block. -/
noncomputable def determinantCoordinateUnipotentLift (hf : StrictMono f) :
    GeneralLinear.upperUnipotent m F →* E :=
  (powerBruhatLiftData e hq he hc hk).unipotent.comp (determinantCoordinateUnipotent f hf)

@[simp]
theorem determinantCoordinateUnipotentLift_project (hf : StrictMono f) (u : GeneralLinear.upperUnipotent m F) :
    q (determinantCoordinateUnipotentLift e he hq hc hk f hf u) = determinantCoordinateMap f u.val :=
  (powerBruhatLiftData e hq he hc hk).unipotent_projects (determinantCoordinateUnipotent f hf u)

include hdis in
/-- An upper-unipotent lift in one block commutes with any lift of an element of a disjoint block. -/
theorem determinantCoordinateUnipotentLift_commute (hf : StrictMono f) (u : GeneralLinear.upperUnipotent m F)
    (g : GeneralLinear n F) {z : E} (hz : q z = determinantCoordinateMap f' g) :
    Commute (determinantCoordinateUnipotentLift e he hq hc hk f hf u) z := by
  obtain ⟨v, rfl⟩ := (GeneralLinear.upperUnipotentPowerEquiv e he).surjective u
  change Commute (determinantCoordinateUnipotentLift e he hq hc hk f hf (v ^ e)) z
  rw [map_pow]
  apply pow_left_commute_of_projectedCommute e q hc hk
  rw [determinantCoordinateUnipotentLift_project, hz]
  exact determinantCoordinateMap_commute f f' hdis v.val g

include hc hk hdis in
/-- A canonical transvection lift on one block commutes with any lift on a disjoint block. -/
theorem determinantCoordinateTransvectionLift_commute {i j : Fin m} (hij : i ≠ j) (x : F)
    (g : GeneralLinear n F) {z : E} (hz : q z = determinantCoordinateMap f' g) :
    Commute (transvectionPowerLift e hq (i := (f i).castSucc) (j := (f j).castSucc)
      ((f.trans Fin.castSuccEmb).injective.ne hij) x) z := by
  let t := transvection (i := (f i).castSucc) (j := (f j).castSucc)
    ((f.trans Fin.castSuccEmb).injective.ne hij) ((e : F)⁻¹ * x)
  let u := (hq t).choose
  have hu : q u = t := (hq t).choose_spec
  change Commute (u ^ e) z
  apply pow_left_commute_of_projectedCommute e q hc hk
  rw [hu, hz]
  change Commute (transvection (i := (f i).castSucc) (j := (f j).castSucc)
    ((f.trans Fin.castSuccEmb).injective.ne hij) ((e : F)⁻¹ * x)) (determinantCoordinateMap f' g)
  rw [← determinantCoordinateMap_transvection f hij]
  exact determinantCoordinateMap_commute f f' hdis _ g

include hc hk hdis in
private theorem determinantCoordinateRootWeylLift_commute {i j : Fin m} (hij : i ≠ j) (x : Fˣ)
    (g : GeneralLinear n F) {z : E} (hz : q z = determinantCoordinateMap f' g) :
    Commute (rootWeylPowerLift e hq (f i).castSucc (f j).castSucc
      ((f.trans Fin.castSuccEmb).injective.ne hij) x) z := by
  have h := determinantCoordinateTransvectionLift_commute e hq hc hk f f' hdis hij (x : F) g hz
  have h' := determinantCoordinateTransvectionLift_commute e hq hc hk f f' hdis hij.symm (-(↑(x⁻¹) : F)) g hz
  exact h.mul_left (h'.mul_left h)

variable {r : ℕ} (a : ℕ) (ha : a + (r + 1) ≤ s)
  (hdis' : Disjoint (Set.range (intervalCoordinateEmbedding a ha)) (Set.range f'))

include hc hk hdis' in
/-- The whole normalized Weyl lift supported in a block commutes with any lift of an element
in a disjoint block. -/
theorem determinantCoordinateWeylLift_commute (w : Equiv.Perm (Fin (r + 1)))
    (g : GeneralLinear n F) {z : E} (hz : q z = determinantCoordinateMap f' g) :
    let L := powerMonomialLiftData e hq he
    let W := coordinatePermutationEmbedding (intervalCoordinateEmbedding a (by omega : a + (r + 1) ≤ s + 1)) w
    Commute (L.weylLift W) z := by
  let h₀ : a + (r + 1) ≤ s + 1 := by omega
  let L := powerMonomialLiftData e hq he
  have hbraid := powerSimpleWeyl_satisfiesBraidRelations e hq he hc hk
  change Commute (L.weylLift (coordinatePermutationEmbedding (intervalCoordinateEmbedding a h₀) w)) z
  rw [← L.simpleWeylLiftWord_eq_weylLift hbraid (intervalWeylWord_prod a h₀ w) (intervalWeylWord_length a h₀ w)]
  apply Commute.list_prod_left _ _
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
  rw [intervalWeylWord, List.mem_map] at hj
  obtain ⟨i, _, rfl⟩ := hj
  let I := intervalCoordinateEmbedding a ha
  have hi : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  change Commute (rootWeylPowerLift e hq (I i.castSucc).castSucc (I i.succ).castSucc
    ((I.trans Fin.castSuccEmb).injective.ne hi) (-1)) z
  exact determinantCoordinateRootWeylLift_commute e hq hc hk I f' hdis' hi (-1) g hz

end Langlands.KazhdanPatterson
