import Langlands.Covering.KazhdanPatterson.SeparatedLiftCommutation
import Langlands.Covering.KazhdanPatterson.SeparatedWeylLifts
import Langlands.Covering.KazhdanPatterson.IntervalBruhatSection

/-! # Mixed section products on separated blocks -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL)
open GeneralLinear (determinant)
open GeneralLinear.Iwasawa (diagonalUnits)

private theorem reorder_bruhatProduct {G : Type*} [Group G] {u t w v u' t' w' v' : G}
    (hu : Commute (t * w * v) u') (ht : Commute (w * v) t') (hw : Commute v w') :
    (u * (t * w) * v) * (u' * (t' * w') * v') = (u * u') * ((t * t') * (w * w')) * (v * v') := by
  calc
    _ = u * ((t * w * v) * u') * (t' * w') * v' := by simp only [mul_assoc]
    _ = (u * u') * t * ((w * v) * t') * w' * v' := by rw [hu.eq]; simp only [mul_assoc]
    _ = (u * u') * (t * t') * w * (v * w') * v' := by rw [ht.eq]; simp only [mul_assoc]
    _ = _ := by rw [hw.eq]; simp only [mul_assoc]

variable {s : ℕ} {F E : Type*} [Field F] [Group E]
  {q : E →* SpecialLinearGroup (Fin (s + 1)) F} (e : ℕ) (he : (e : F) ≠ 0)
  (hq : Function.Surjective q) (hc : q.ker ≤ Subgroup.center E) (hk : ∀ z ∈ q.ker, z ^ e = 1)

/-- The normalized ambient Bruhat section evaluated on the determinant image of a block. -/
noncomputable def determinantBlockSection {m : ℕ} (I : Fin m ↪ Fin s) (g : GeneralLinear m F) : E :=
  (powerBruhatLiftData e hq he hc hk).sectionMap (determinantCoordinateMap I g)

private theorem powerBruhatSection_diagonal (d : slDiagonalTorus s F) :
    (powerBruhatLiftData e hq he hc hk).sectionMap d.val = (powerMonomialLiftData e hq he).torusLift d := by
  simpa only [Subgroup.coe_one, weylMatrix_one, one_mul, mul_one, map_one, MonomialLiftData.weylLift_one] using
    powerBruhatSection_factors e he hq hc hk 1 d 1 1

variable {r : ℕ} (a : ℕ) (ha : a + (r + 1) ≤ s)

/-- The block section is the product of the lifts of its inserted Bruhat factors. -/
theorem determinantBlockSection_factors (w : Equiv.Perm (Fin (r + 1))) (d : Fin (r + 1) → Fˣ)
    (u v : GeneralLinear.upperUnipotent (r + 1) F) :
    let I := intervalCoordinateEmbedding a ha
    let l := determinantCoordinateUnipotentLift e he hq hc hk I (intervalCoordinateEmbedding_strictMono a ha)
    let M := powerMonomialLiftData e hq he
    let W := coordinatePermutationEmbedding (intervalCoordinateEmbedding a (by omega : a + (r + 1) ≤ s + 1)) w
    determinantBlockSection e he hq hc hk I (u.val * diagonalUnits d * toGL (weylMatrix w) * v.val) =
      l u * (M.torusLift (determinantCoordinateDiagonal I d) * M.weylLift W) * l v := by
  let I := intervalCoordinateEmbedding a ha
  let N := determinantCoordinateUnipotent (F := F) I (intervalCoordinateEmbedding_strictMono a ha)
  let T := determinantCoordinateDiagonal I d
  let W := coordinatePermutationEmbedding (intervalCoordinateEmbedding a (by omega : a + (r + 1) ≤ s + 1)) w
  have h : determinantCoordinateMap I (u.val * diagonalUnits d * toGL (weylMatrix w) * v.val) =
      (N u).val * T.val * weylMatrix W * (N v).val := by
    simp only [map_mul, N, T, determinantCoordinateUnipotent_val, determinantCoordinateDiagonal_val,
      I, determinantCoordinateMap_weyl, W]
  dsimp only
  rw [determinantBlockSection, h, powerBruhatSection_factors]
  rfl

variable {t : ℕ} (b : ℕ) (hb : b + (t + 1) ≤ s)

private theorem kernel_eq_of_orderedFactors
    (hdis : Disjoint (Set.range (intervalCoordinateEmbedding a ha)) (Set.range (intervalCoordinateEmbedding b hb)))
    (w : Equiv.Perm (Fin (r + 1))) (w' : Equiv.Perm (Fin (t + 1)))
    (u v : GeneralLinear.upperUnipotent (r + 1) F) (u' v' : GeneralLinear.upperUnipotent (t + 1) F)
    (d : Fin (r + 1) → Fˣ) (d' : Fin (t + 1) → Fˣ)
    (hw : let M := powerMonomialLiftData e hq he
      let W₀ := coordinatePermutationEmbedding (intervalCoordinateEmbedding a (by omega : a + (r + 1) ≤ s + 1)) w
      let W₁ := coordinatePermutationEmbedding (intervalCoordinateEmbedding b (by omega : b + (t + 1) ≤ s + 1)) w'
      M.weylLift (W₀ * W₁) = M.weylLift W₀ * M.weylLift W₁) :
    let S := (powerBruhatLiftData e hq he hc hk).sectionMap
    let I := intervalCoordinateEmbedding a ha
    let J := intervalCoordinateEmbedding b hb
    S.factorKernel (determinantCoordinateMap I (u.val * diagonalUnits d * toGL (weylMatrix w) * v.val))
        (determinantCoordinateMap J (u'.val * diagonalUnits d' * toGL (weylMatrix w') * v'.val)) =
      S.factorKernel (determinantCoordinateMap I (diagonalUnits d)) (determinantCoordinateMap J (diagonalUnits d')) := by
  let I := intervalCoordinateEmbedding a ha
  let J := intervalCoordinateEmbedding b hb
  let P := powerBruhatLiftData e hq he hc hk
  let M := powerMonomialLiftData e hq he
  let N₀ := determinantCoordinateUnipotent (F := F) I (intervalCoordinateEmbedding_strictMono a ha)
  let N₁ := determinantCoordinateUnipotent (F := F) J (intervalCoordinateEmbedding_strictMono b hb)
  let l₀ := determinantCoordinateUnipotentLift e he hq hc hk I (intervalCoordinateEmbedding_strictMono a ha)
  let l₁ := determinantCoordinateUnipotentLift e he hq hc hk J (intervalCoordinateEmbedding_strictMono b hb)
  let T₀ := determinantCoordinateDiagonal I d
  let T₁ := determinantCoordinateDiagonal J d'
  let W₀ := coordinatePermutationEmbedding (intervalCoordinateEmbedding a (by omega : a + (r + 1) ≤ s + 1)) w
  let W₁ := coordinatePermutationEmbedding (intervalCoordinateEmbedding b (by omega : b + (t + 1) ≤ s + 1)) w'
  let x := determinantCoordinateMap I (u.val * diagonalUnits d * toGL (weylMatrix w) * v.val)
  let y := determinantCoordinateMap J (u'.val * diagonalUnits d' * toGL (weylMatrix w') * v'.val)
  have hsx : P.sectionMap x = l₀ u * (M.torusLift T₀ * M.weylLift W₀) * l₀ v :=
    determinantBlockSection_factors e he hq hc hk a ha w d u v
  have hsy : P.sectionMap y = l₁ u' * (M.torusLift T₁ * M.weylLift W₁) * l₁ v' :=
    determinantBlockSection_factors e he hq hc hk b hb w' d' u' v'
  have hN₀ (z : GeneralLinear.upperUnipotent (r + 1) F) (g : GeneralLinear (t + 1) F) {p : E}
      (hp : q p = determinantCoordinateMap J g) : Commute (l₀ z) p :=
    determinantCoordinateUnipotentLift_commute e he hq hc hk I J hdis
      (intervalCoordinateEmbedding_strictMono a ha) z g hp
  have hN₁ (z : GeneralLinear.upperUnipotent (t + 1) F) (g : GeneralLinear (r + 1) F) {p : E}
      (hp : q p = determinantCoordinateMap I g) : Commute (l₁ z) p :=
    determinantCoordinateUnipotentLift_commute e he hq hc hk J I hdis.symm
      (intervalCoordinateEmbedding_strictMono b hb) z g hp
  have hW₀ (g : GeneralLinear (t + 1) F) {p : E} (hp : q p = determinantCoordinateMap J g) :
      Commute (M.weylLift W₀) p :=
    determinantCoordinateWeylLift_commute e he hq hc hk J a ha hdis w g hp
  have ht₀ : q (M.torusLift T₀) = determinantCoordinateMap I (diagonalUnits d) := M.torusLift_projects T₀
  have ht₁ : q (M.torusLift T₁) = determinantCoordinateMap J (diagonalUnits d') := M.torusLift_projects T₁
  have hw₁ : q (M.weylLift W₁) = determinantCoordinateMap J (toGL (weylMatrix w')) :=
    (M.weylLift_projects W₁).trans (determinantCoordinateMap_weyl b hb w').symm
  have hnu : q (l₁ u') = determinantCoordinateMap J u'.val :=
    determinantCoordinateUnipotentLift_project e he hq hc hk _ _ _
  have hcore : P.sectionMap x * P.sectionMap y =
      (l₀ u * l₁ u') * ((M.torusLift T₀ * M.torusLift T₁) * M.weylLift (W₀ * W₁)) * (l₀ v * l₁ v') := by
    rw [hsx, hsy, hw]
    exact reorder_bruhatProduct
      (((hN₁ u' _ ht₀).symm.mul_left (hW₀ _ hnu)).mul_left (hN₀ v _ hnu))
      ((hW₀ _ ht₁).mul_left (hN₀ v _ ht₁)) (hN₀ v _ hw₁)
  have hproj : x * y = ((N₀ u) * (N₁ u')).val * (T₀ * T₁).val * weylMatrix (W₀ * W₁) * ((N₀ v) * (N₁ v')).val := by
    have hh := congrArg q hcore
    change q (P.sectionMap x * P.sectionMap y) = q _ at hh
    simp only [map_mul, GroupExtensionPushout.Section.map_apply, l₀, l₁,
      determinantCoordinateUnipotentLift_project, MonomialLiftData.torusLift_projects,
      MonomialLiftData.weylLift_projects] at hh
    simpa only [Subgroup.coe_mul, mul_assoc, N₀, N₁, determinantCoordinateUnipotent_val] using hh
  have hSprod : P.sectionMap (x * y) =
      (l₀ u * l₁ u') * (M.torusLift (T₀ * T₁) * M.weylLift (W₀ * W₁)) * (l₀ v * l₁ v') := by
    rw [hproj, powerBruhatSection_factors, map_mul, map_mul]
    rfl
  let k := P.sectionMap.factorKernel T₀.val T₁.val
  have htor : M.torusLift T₀ * M.torusLift T₁ = k.val * M.torusLift (T₀ * T₁) := by
    change M.torusLift T₀ * M.torusLift T₁ = (P.sectionMap T₀.val * P.sectionMap T₁.val *
      (P.sectionMap ((T₀ * T₁).val))⁻¹) * M.torusLift (T₀ * T₁)
    rw [powerBruhatSection_diagonal e he hq hc hk T₀, powerBruhatSection_diagonal e he hq hc hk T₁,
      powerBruhatSection_diagonal e he hq hc hk (T₀ * T₁), inv_mul_cancel_right]
  have hcentral : (l₀ u * l₁ u') * k.val = k.val * (l₀ u * l₁ u') := Subgroup.mem_center_iff.mp (hc k.property) _
  have hprod : P.sectionMap x * P.sectionMap y = k.val * P.sectionMap (x * y) := by
    rw [hcore, hSprod, htor]
    simp only [← mul_assoc, hcentral]
  apply Subtype.ext
  change P.sectionMap x * P.sectionMap y * (P.sectionMap (x * y))⁻¹ = k.val
  rw [hprod, mul_assoc, mul_inv_cancel, mul_one]

variable (hab : a + (r + 1) ≤ b)

include hab in
/-- On two separated blocks the two orders of the mixed Bruhat defect each reduce to those
of the inserted diagonal factors, whose determinants are the original determinants. -/
theorem separatedBruhatFactorKernel (g : GeneralLinear (r + 1) F) (g' : GeneralLinear (t + 1) F) :
    let S := (powerBruhatLiftData e hq he hc hk).sectionMap
    let I := intervalCoordinateEmbedding a ha
    let J := intervalCoordinateEmbedding b hb
    ∃ (d : Fin (r + 1) → Fˣ) (d' : Fin (t + 1) → Fˣ),
      determinant g = determinant (diagonalUnits d) ∧ determinant g' = determinant (diagonalUnits d') ∧
      S.factorKernel (determinantCoordinateMap I g) (determinantCoordinateMap J g') =
        S.factorKernel (determinantCoordinateMap I (diagonalUnits d)) (determinantCoordinateMap J (diagonalUnits d')) ∧
      S.factorKernel (determinantCoordinateMap J g') (determinantCoordinateMap I g) =
        S.factorKernel (determinantCoordinateMap J (diagonalUnits d')) (determinantCoordinateMap I (diagonalUnits d)) := by
  obtain ⟨w, d, u, v, hg, hd⟩ := exists_signedBruhatFactors g
  obtain ⟨w', d', u', v', hg', hd'⟩ := exists_signedBruhatFactors g'
  refine ⟨d, d', hd, hd', ?_, ?_⟩
  · rw [hg, hg']
    exact kernel_eq_of_orderedFactors e he hq hc hk a ha b hb
      (intervalCoordinateEmbedding_disjoint a b ha hb hab) w w' u v u' v' d d'
      (separatedInterval_weylLift_mul a b hab (by omega) e he hq hc hk w w')
  · let J := intervalCoordinateEmbedding b hb
    let M := powerMonomialLiftData e hq he
    let W₀ := coordinatePermutationEmbedding (intervalCoordinateEmbedding a (by omega : a + (r + 1) ≤ s + 1)) w
    let W₁ := coordinatePermutationEmbedding (intervalCoordinateEmbedding b (by omega : b + (t + 1) ≤ s + 1)) w'
    have hbase : Commute W₀ W₁ :=
      coordinatePermutationEmbedding_commute _ _ (intervalCoordinateEmbedding_disjoint a b (by omega) (by omega) hab) w w'
    have hLift : Commute (M.weylLift W₀) (M.weylLift W₁) :=
      determinantCoordinateWeylLift_commute e he hq hc hk J a ha
        (intervalCoordinateEmbedding_disjoint a b ha hb hab) w (toGL (weylMatrix w'))
        ((M.weylLift_projects W₁).trans (determinantCoordinateMap_weyl b hb w').symm)
    have hforward : M.weylLift (W₀ * W₁) = M.weylLift W₀ * M.weylLift W₁ :=
      separatedInterval_weylLift_mul a b hab (by omega) e he hq hc hk w w'
    have hback : M.weylLift (W₁ * W₀) = M.weylLift W₁ * M.weylLift W₀ := by
      rw [← hbase.eq, hforward, hLift.eq]
    rw [hg, hg']
    exact kernel_eq_of_orderedFactors e he hq hc hk b hb a ha
      (intervalCoordinateEmbedding_disjoint a b ha hb hab).symm w' w u' v' u v d' d hback

end Langlands.KazhdanPatterson
