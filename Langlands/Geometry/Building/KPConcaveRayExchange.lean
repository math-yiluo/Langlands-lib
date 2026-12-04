import Langlands.Geometry.Building.KPConcaveSignCollection

/-! # Opposite-ray exchange at concave depths with a positive ray sum

For a concave depth function `f` and a root `a` with `0 < f a + f (-a)`, the ordinary and mixed
pairs of opposite root filtrations on the ray of `a` exchange across the torus term at depth
`f 0`. The doubled–doubled pair, and hence the full opposite blocks, exchange as well if in
addition `2a` is not a root or `0 < f (2a) + f (-2a)`; this condition is sufficient, not
necessary. No positivity of `f 0` is assumed: the
positivity of the valuation sums needed by the rank-one calculation comes from the ray sums,
while the torus bound comes from concavity at `0`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal Pointwise

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building.MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} [IsAffineHom G.X.hom]
  (B : BuildingData F G) (hT : IsTorus B.centralizer.Z)

/-- The minimal congruent torus term at a real depth lies in the augmented torus term at any
smaller augmented depth. -/
theorem minimalCongruentTorusFiltration_le_depthTorusFiltration_of_le
    {d : DepthIndex} {r : ℝ≥0} (hr : d ≤ DepthIndex.ord r) :
    B.minimalCongruentTorusFiltration hT r ≤ B.depthTorusFiltration hT d := by
  induction d using DepthIndex.ind with
  | ord s =>
    unfold depthTorusFiltration
    rw [dite_eq_right (DepthIndex.ord_ne_top s)]
    change B.minimalCongruentTorusFiltration hT r ≤
      B.minimalCongruentTorusFiltration hT s.toNNReal
    exact B.minimalCongruentTorusFiltration_antitone hT
      (Real.toNNReal_le_iff_le_coe.mpr (DepthIndex.ord_le_ord.mp hr))
  | strict s =>
    rw [depthTorusFiltration_strict]
    exact le_iSup_of_le r (le_iSup_of_le (DepthIndex.strict_le_ord.mp hr) le_rfl)
  | top => exact (DepthIndex.not_top_le_ord (r : ℝ) hr).elim

/-- Rank-one coordinates of a product `u v` of nontrivial elements of opposite root groups
with values `t` and `s` and `t + s > 0`: the opposite factor has value at least `s`, the
torus factor lies at depth `t + s` (at depth `2 (t + s)` if `u` is in the doubled root group)
and the root factor has value at least `t`. -/
theorem exists_rayCoordinates_at_values (x : B.Apartment)
    {a : characterLattice B.S} (ha : a ∈ relativeRoots B.i) (hna : -a ∈ relativeRoots B.i)
    {u v : rationalPoints G} (hu : u ∈ B.rootGroup a) (hv : v ∈ B.rootGroup (-a))
    (hu1 : u ≠ 1) (hv1 : v ≠ 1) {t s : ℝ}
    (ht : x.val a u = t) (hs : x.val (-a) v = s) (hpos : 0 < t + s) :
    ∃ v' ∈ B.filtration x (-a) s, ∃ z : rationalPoints B.centralizer.Z,
      ∃ u' ∈ B.filtration x a t,
        u * v = v' * rationalPoints.map B.centralizer.j z * u' ∧
          z ∈ B.minimalCongruentTorusFiltration hT ⟨t + s, hpos.le⟩ ∧
          (u ∈ B.doubleRootGroup a →
            z ∈ B.minimalCongruentTorusFiltration hT (2 * ⟨t + s, hpos.le⟩)) := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  have hS := B.isMaximalSplitTorus.isSplitSubtorus.1
  have hrank := rootRankOneFactorization (UnramifiedClosure F) G B.isConnectedReductive
    B.S B.i B.isMaximalSplitTorus
  have hspan := relativeRootsRestrictedCharactersSpan (UnramifiedClosure F) G
    B.isConnectedReductive B.S B.i B.isMaximalSplitTorus
  obtain ⟨v', hv', zG, hzG, u', hu', heq, hvt, hut, -⟩ :=
    B.apartment.exists_rankOne_factorization hS (hS.finite_relativeRoots B.i)
      hspan hrank x ha hna hu hu1 hv hv1 ht hs hpos
  let T : Over (Spec (CommRingCat.of (UnramifiedClosure F))) := Over.mk (𝟙 _)
  have hzG' : zG ∈ (torusCentralizer B.i).carrier T := by rwa [torusCentralizer_carrier_base]
  let z := (B.centralizer.isRepresentedBy.pointsEquiv T).symm ⟨zG, hzG'⟩
  have hz : rationalPoints.map B.centralizer.j z = zG :=
    SubgroupFunctor.IsRepresentedBy.pointsEquiv_symm_comp B.centralizer.isRepresentedBy _
  let depth : ℝ≥0 := ⟨t + s, hpos.le⟩
  have hdepth : 0 < depth := hpos
  have hvalue : ((depth : ℝ) : WithTop ℝ) = x.val a u + x.val (-a) v := by
    rw [ht, hs, ← WithTop.coe_add]
    rfl
  have hcomm : v⁻¹ * u * v * u⁻¹ =
      (v⁻¹ * v') * rationalPoints.map B.centralizer.j z * (u' * u⁻¹) := by
    rw [hz]
    calc v⁻¹ * u * v * u⁻¹ = v⁻¹ * (u * v) * u⁻¹ := by group
      _ = v⁻¹ * (v' * zG * u') * u⁻¹ := by rw [heq]
      _ = (v⁻¹ * v') * zG * (u' * u⁻¹) := by group
  have hvm : v⁻¹ * v' ∈ B.rootGroup (-a) := Subgroup.mul_mem _ (Subgroup.inv_mem _ hv) hv'
  have hum : u' * u⁻¹ ∈ B.rootGroup a := Subgroup.mul_mem _ hu' (Subgroup.inv_mem _ hu)
  refine ⟨v', ⟨hv', hvt⟩, z, u', ⟨hu', hut⟩, by rw [hz, heq], ?_, ?_⟩
  · exact B.minimalCongruentTorusFiltration_torusCommutatorFriendlyWith hT x ⟨a, ha⟩
      u v hu hu1 hv hv1 depth hdepth hvalue _ _ z hvm hum hcomm
  · intro hd
    exact B.minimalCongruentTorusFiltration_torusDoubleRootCommutatorFriendlyWith hT x ⟨a, ha⟩
      u v hu hu1 hv hv1 (Or.inl hd) depth hdepth hvalue _ _ z hvm hum hcomm

variable (x : B.Apartment) {f : characterLattice B.S → DepthIndex}

local notation "U(" a ")" => B.apartment.depthFiltration x a (f a)
local notation "Z" => B.depthTorusImage hT (f 0)

/-- **Ordinary exchange.** If `0 < f a + f (-a)`, then
`U_{a,x,f(a)} U_{-a,x,f(-a)} ⊆ U_{-a,x,f(-a)} Z_{f(0)} U_{a,x,f(a)}`. -/
theorem depthFiltration_mul_opposite_subset_of_pos
    (hf : KPApartmentData.IsDepthConcave (i := B.i) f)
    {a : characterLattice B.S} (ha : a ∈ relativeRoots B.i) (hna : -a ∈ relativeRoots B.i)
    (hray : 0 < f a + f (-a)) :
    (U(a) : Set (rationalPoints G)) * U(-a) ⊆ (U(-a) : Set (rationalPoints G)) * Z * U(a) := by
  rintro _ ⟨u, hu, v, hv, rfl⟩
  by_cases hu1 : u = 1
  · simpa only [hu1, one_mul, mul_one] using
      Set.mul_mem_mul (Set.mul_mem_mul hv (Subgroup.one_mem Z)) (Subgroup.one_mem U(a))
  by_cases hv1 : v = 1
  · simpa only [hv1, one_mul, mul_one] using
      Set.mul_mem_mul (Set.mul_mem_mul (Subgroup.one_mem U(-a)) (Subgroup.one_mem Z)) hu
  obtain ⟨t, htu, ht, hfa⟩ := B.apartment.exists_value_of_mem_depthFiltration ha hu hu1
  obtain ⟨s, hsv, hs, hfna⟩ := B.apartment.exists_value_of_mem_depthFiltration hna hv hv1
  have hsum : f a + f (-a) ≤ DepthIndex.ord (t + s) :=
    (add_le_add hfa hfna).trans_eq (DepthIndex.ord_add_ord _ _)
  have hpos : 0 < t + s := DepthIndex.ord_lt_ord.mp (hray.trans_le hsum)
  have hbound : f 0 ≤ DepthIndex.ord (t + s) := calc
    f 0 ≤ f a + f (-a) := by
      simpa only [add_neg_cancel] using hf a (Or.inl ha) (-a) (Or.inl hna) (Or.inr (by simp))
    _ ≤ _ := hsum
  obtain ⟨v', hv', z, u', hu', heq, hz, -⟩ :=
    B.exists_rayCoordinates_at_values hT x ha hna htu hsv hu1 hv1 ht hs hpos
  change u * v ∈ _
  rw [heq]
  exact Set.mul_mem_mul (Set.mul_mem_mul
    (B.apartment.filtration_le_depthFiltration x (-a) hfna hv')
    (Subgroup.mem_map_of_mem _ (B.minimalCongruentTorusFiltration_le_depthTorusFiltration_of_le
      hT (r := ⟨t + s, hpos.le⟩) hbound hz)))
    (B.apartment.filtration_le_depthFiltration x a hfa hu')

set_option maxHeartbeats 800000 in
/-- **Doubled–ordinary exchange.** If `0 < f a + f (-a)`, then the doubled-root term on the
ray of `a` times `U_{-a,x,f(-a)}` lies in `U_{-a,x,f(-a)} Z_{f(0)}` times the block of `a`. -/
theorem depthDoubleFiltration_mul_opposite_subset_of_pos
    (hf : KPApartmentData.IsDepthConcave (i := B.i) f)
    {a : characterLattice B.S} (ha : a ∈ relativeRoots B.i) (hna : -a ∈ relativeRoots B.i)
    (hray : 0 < f a + f (-a)) :
    (B.depthDoubleFiltration x f a : Set (rationalPoints G)) * U(-a) ⊆
      (U(-a) : Set (rationalPoints G)) * Z * B.depthRootBlock x f a := by
  rintro _ ⟨u, hu, v, hv, rfl⟩
  have huBlock : u ∈ B.depthRootBlock x f a :=
    (show B.depthDoubleFiltration x f a ≤ B.depthRootBlock x f a from le_sup_right) hu
  by_cases hu1 : u = 1
  · simpa only [hu1, one_mul, mul_one] using
      Set.mul_mem_mul (Set.mul_mem_mul hv (Subgroup.one_mem Z)) (B.depthRootBlock x f a).one_mem
  by_cases hv1 : v = 1
  · simpa only [hv1, one_mul, mul_one] using
      Set.mul_mem_mul (Set.mul_mem_mul (Subgroup.one_mem U(-a)) (Subgroup.one_mem Z)) huBlock
  unfold depthDoubleFiltration at hu
  split_ifs at hu with h2a
  · have hn2a : -(2 • a) ∈ relativeRoots B.i :=
      B.neg_mem_relativeRoots_of_hasOppositeFactorPairs B.hasOppositeFactorPairs ⟨_, h2a⟩
    obtain ⟨r, hru, hr, hf2a⟩ := B.apartment.exists_value_of_mem_depthFiltration h2a hu hu1
    obtain ⟨s, hsv, hs, hfna⟩ := B.apartment.exists_value_of_mem_depthFiltration hna hv hv1
    have huHalf : u ∈ B.filtration x a (r / 2) :=
      B.apartment.filtration_double_le_half x ha h2a r ⟨hru, hr.ge⟩
    obtain ⟨t, ht⟩ := KPApartmentData.exists_val_eq_coe x ha huHalf.1 hu1
    have hrt : r / 2 ≤ t := by
      have h := huHalf.2
      rwa [ht, WithTop.coe_le_coe] at h
    have hf2t : f (2 • a) ≤ DepthIndex.ord (2 * t) :=
      hf2a.trans (DepthIndex.ord_le_ord.mpr (by linarith))
    have hneg2 : f (-(2 • a)) ≤ f (-a) + f (-a) := by
      have he : -a + -a = -(2 • a) := by rw [two_nsmul, neg_add]
      simpa only [he] using hf (-a) (Or.inl hna) (-a) (Or.inl hna)
        (Or.inl (he.symm ▸ hn2a))
    have hconc : f a ≤ f (2 • a) + f (-a) := by
      have he : 2 • a + -a = a := by rw [two_nsmul, add_neg_cancel_right]
      simpa only [he] using hf (2 • a) (Or.inl h2a) (-a) (Or.inl hna) (Or.inl (he.symm ▸ ha))
    have hord : DepthIndex.ord (2 * t) + (DepthIndex.ord s + DepthIndex.ord s) =
        DepthIndex.ord (2 * (t + s)) := by
      simp only [DepthIndex.ord_add_ord]
      congr 1
      ring
    have hsum : f a + f (-a) ≤ DepthIndex.ord (2 * (t + s)) := calc
      f a + f (-a) ≤ f (2 • a) + f (-a) + f (-a) := add_le_add hconc le_rfl
      _ = f (2 • a) + (f (-a) + f (-a)) := add_assoc _ _ _
      _ ≤ DepthIndex.ord (2 * t) + (DepthIndex.ord s + DepthIndex.ord s) :=
        add_le_add hf2t (add_le_add hfna hfna)
      _ = _ := hord
    have hpos : 0 < t + s := by
      have h := DepthIndex.ord_lt_ord.mp (hray.trans_le hsum)
      linarith
    have hbound : f 0 ≤ DepthIndex.ord (2 * (t + s)) := calc
      f 0 ≤ f (2 • a) + f (-(2 • a)) := by
        simpa only [add_neg_cancel] using hf (2 • a) (Or.inl h2a) (-(2 • a)) (Or.inl hn2a)
          (Or.inr (by simp))
      _ ≤ f (2 • a) + (f (-a) + f (-a)) := add_le_add le_rfl hneg2
      _ ≤ DepthIndex.ord (2 * t) + (DepthIndex.ord s + DepthIndex.ord s) :=
        add_le_add hf2t (add_le_add hfna hfna)
      _ = _ := hord
    obtain ⟨v', hv', z, u', hu', heq, -, hzd⟩ :=
      B.exists_rayCoordinates_at_values hT x ha hna huHalf.1 hsv hu1 hv1 ht hs hpos
    have hud : u ∈ B.doubleRootGroup a := by
      change u ∈ doubleRootGroupPoints B.i a
      rw [doubleRootGroupPoints, ite_eq_left h2a]
      exact hru
    have hz : rationalPoints.map B.centralizer.j z ∈ Z :=
      Subgroup.mem_map_of_mem _ (B.minimalCongruentTorusFiltration_le_depthTorusFiltration_of_le
        hT (r := 2 * ⟨t + s, hpos.le⟩) (by
          rw [NNReal.coe_mul, NNReal.coe_two]
          exact hbound)
        (hzd hud))
    have hdelta := B.rankOne_double_positive_difference (exists_order_eq_one F) x ha h2a
      hru hu1 hsv hv1 hv'.1 (map_mem_centralizerPoints B.centralizer.isRepresentedBy z) hu'.1
      heq ht hs hpos
    have hbound' : f a ≤ DepthIndex.ord (2 * t + s) := calc
      f a ≤ f (2 • a) + f (-a) := hconc
      _ ≤ _ := DepthIndex.ord_add_ord _ _ ▸ add_le_add hf2t hfna
    have hdu : u' * u⁻¹ ∈ U(a) := B.apartment.filtration_le_depthFiltration x a hbound'
      ⟨Subgroup.mul_mem _ hu'.1 (Subgroup.inv_mem _ huHalf.1), hdelta⟩
    have hu'Block : u' ∈ B.depthRootBlock x f a := by
      simpa only [inv_mul_cancel_right] using
        (B.depthRootBlock x f a).mul_mem
          ((show U(a) ≤ B.depthRootBlock x f a from le_sup_left) hdu) huBlock
    change u * v ∈ _
    rw [heq]
    exact Set.mul_mem_mul (Set.mul_mem_mul
      (B.apartment.filtration_le_depthFiltration x (-a) hfna hv') hz) hu'Block
  · exact (hu1 (Subgroup.mem_bot.mp hu)).elim

set_option maxHeartbeats 800000 in
/-- **Ordinary–doubled exchange.** If `0 < f a + f (-a)`, then `U_{a,x,f(a)}` times the
doubled-root term on the ray of `-a` lies in the block of `-a` times `Z_{f(0)} U_{a,x,f(a)}`.
This is the doubled–ordinary exchange on the ray of `-a`, applied to inverses. -/
theorem depthFiltration_mul_opposite_double_subset_of_pos
    (hf : KPApartmentData.IsDepthConcave (i := B.i) f)
    {a : characterLattice B.S} (ha : a ∈ relativeRoots B.i) (hna : -a ∈ relativeRoots B.i)
    (hray : 0 < f a + f (-a)) :
    (U(a) : Set (rationalPoints G)) * B.depthDoubleFiltration x f (-a) ⊆
      (B.depthRootBlock x f (-a) : Set (rationalPoints G)) * Z * U(a) := by
  rintro _ ⟨u, hu, v, hv, rfl⟩
  have hui : u⁻¹ ∈ U(-(-a)) := by simpa only [neg_neg] using Subgroup.inv_mem U(a) hu
  have hray' : 0 < f (-a) + f (-(-a)) := by rw [neg_neg, add_comm]; exact hray
  obtain ⟨_, ⟨w, hw, z, hz, rfl⟩, b, hb, heq⟩ :=
    B.depthDoubleFiltration_mul_opposite_subset_of_pos hT x hf hna
      (by simpa only [neg_neg] using ha) hray'
      (Set.mul_mem_mul ((B.depthDoubleFiltration x f (-a)).inv_mem hv) hui)
  rw [neg_neg] at hw
  have he : b⁻¹ * z⁻¹ * w⁻¹ = u * v := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv heq
  change u * v ∈ _
  rw [← he]
  exact Set.mul_mem_mul (Set.mul_mem_mul ((B.depthRootBlock x f (-a)).inv_mem hb)
    (Subgroup.inv_mem Z hz)) (Subgroup.inv_mem U(a) hw)

/-- **Doubled–doubled exchange.** If `2a` is not a root, or `0 < f (2a) + f (-2a)`, then the
doubled-root terms on the rays of `a` and `-a` exchange across `Z_{f(0)}`. -/
theorem depthDoubleFiltration_mul_opposite_double_subset_of_pos
    (hf : KPApartmentData.IsDepthConcave (i := B.i) f) {a : characterLattice B.S}
    (hray2 : 2 • a ∈ relativeRoots B.i → 0 < f (2 • a) + f (-(2 • a))) :
    (B.depthDoubleFiltration x f a : Set (rationalPoints G)) * B.depthDoubleFiltration x f (-a) ⊆
      (B.depthDoubleFiltration x f (-a) : Set (rationalPoints G)) * Z *
        B.depthDoubleFiltration x f a := by
  have hNegDouble : 2 • (-a) ∈ relativeRoots B.i ↔ 2 • a ∈ relativeRoots B.i := by
    constructor <;> intro h
    · have hneg : -(2 • (-a)) ∈ relativeRoots B.i :=
        B.neg_mem_relativeRoots_of_hasOppositeFactorPairs B.hasOppositeFactorPairs ⟨_, h⟩
      simpa only [smul_neg, neg_neg] using hneg
    · simpa only [smul_neg] using
        B.neg_mem_relativeRoots_of_hasOppositeFactorPairs B.hasOppositeFactorPairs ⟨_, h⟩
  by_cases h2a : 2 • a ∈ relativeRoots B.i
  · have h2na := hNegDouble.mpr h2a
    rw [depthDoubleFiltration, ite_eq_left h2a, depthDoubleFiltration, ite_eq_left h2na]
    rw [smul_neg] at h2na ⊢
    exact B.depthFiltration_mul_opposite_subset_of_pos hT x hf h2a h2na (hray2 h2a)
  · rw [depthDoubleFiltration, ite_eq_right h2a, depthDoubleFiltration,
      ite_eq_right (mt hNegDouble.mp h2a)]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    change u * v ∈ _
    rw [Subgroup.mem_bot.mp hu, Subgroup.mem_bot.mp hv, mul_one]
    simpa only [mul_one] using Set.mul_mem_mul (Set.mul_mem_mul
      (Subgroup.one_mem (⊥ : Subgroup (rationalPoints G))) (Subgroup.one_mem Z))
      (Subgroup.one_mem (⊥ : Subgroup (rationalPoints G)))

set_option maxHeartbeats 800000 in
/-- **Block exchange with positive ray sums.** If `0 < f a + f (-a)` and, when `2a` is a root,
`0 < f (2a) + f (-2a)`, then the block of `a` times the block of `-a` lies in the block of
`-a` times `Z_{f(0)}` times the block of `a`. -/
theorem depthRootBlock_mul_opposite_subset_of_pos
    (hf : KPApartmentData.IsDepthConcave (i := B.i) f)
    {a : characterLattice B.S} (ha : a ∈ relativeRoots B.i)
    (hray : 0 < f a + f (-a))
    (hray2 : 2 • a ∈ relativeRoots B.i → 0 < f (2 • a) + f (-(2 • a))) :
    (B.depthRootBlock x f a : Set (rationalPoints G)) * B.depthRootBlock x f (-a) ⊆
      (B.depthRootBlock x f (-a) : Set (rationalPoints G)) * Z * B.depthRootBlock x f a := by
  have hna : -a ∈ relativeRoots B.i :=
    B.neg_mem_relativeRoots_of_hasOppositeFactorPairs B.hasOppositeFactorPairs ⟨a, ha⟩
  exact twoFactorBlockExchange (U(a)) (B.depthDoubleFiltration x f a)
    (U(-a)) (B.depthDoubleFiltration x f (-a)) _ _ Z
    (B.coe_depthRootBlock_eq_mul x f ha) (B.coe_depthRootBlock_eq_mul x f hna)
    le_sup_left le_sup_right le_sup_left
    (B.depthTorusImage_le_normalizer_depthRootBlock hT _ x f a)
    (B.depthTorusImage_le_normalizer_depthRootBlock hT _ x f (-a))
    (B.depthFiltration_mul_opposite_subset_of_pos hT x hf ha hna hray)
    (B.depthDoubleFiltration_mul_opposite_subset_of_pos hT x hf ha hna hray)
    (B.depthFiltration_mul_opposite_double_subset_of_pos hT x hf ha hna hray)
    (B.depthDoubleFiltration_mul_opposite_double_subset_of_pos hT x hf hray2)

end Langlands.Geometry.Building.MaximalUnramified.BuildingData
