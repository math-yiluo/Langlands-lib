import Langlands.Geometry.Building.KPLocalMoyPrasadPositiveProductProof

/-! # The positive-depth sign product for a supplied torus filtration

The positive-depth product cover of KP Lemma 7.3.11 and Proposition 7.3.12 at a constant
depth, for the groups `BuildingData.moyPrasadWith Zf` built from an arbitrary family `Zf` of
subgroups of the centralizer torus. The proof is that of
`BuildingData.moyPrasad_eq_negative_image_positive`: it uses of `Zf` only that it is
decreasing, that its terms have trivial character valuation, and the commutator clause of
KP Definition 7.2.1.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj Pointwise TensorProduct NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building.MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} [IsAffineHom H.X.hom]
    (B : BuildingData F H) (Zf : ℝ≥0 → Subgroup (rationalPoints B.centralizer.Z))

/-- The commutator clause of KP Definition 7.2.1 for a supplied torus filtration `Zf`: the
centralizer factor of a rank-one commutator of opposite root elements of total depth
`r > 0` lies in `Zf r`. For `Zf = B.centralizerTorusFiltration hZ` this is
`LocalTorusCommutatorFriendly`. -/
def TorusCommutatorFriendlyWith : Prop :=
  ∀ (x : B.Apartment) (a : relativeRoots B.i) (u u' : rationalPoints H),
    u ∈ B.rootGroup a.1 → u ≠ 1 → u' ∈ B.rootGroup (-a.1) → u' ≠ 1 →
    ∀ r : ℝ≥0, 0 < r → (((r : ℝ) : WithTop ℝ) = x.val a.1 u + x.val (-a.1) u') →
    ∀ (v' v : rationalPoints H) (z : rationalPoints B.centralizer.Z),
      v' ∈ B.rootGroup (-a.1) → v ∈ B.rootGroup a.1 →
      u'⁻¹ * u * u' * u⁻¹ = v' * rationalPoints.map B.centralizer.j z * v →
      z ∈ Zf r

/-- The image `j(Zf r)` of the supplied torus filtration in `H(K)`. -/
def torusImageWith (r : ℝ≥0) : Subgroup (rationalPoints H) :=
  (Zf r).map (rationalPoints.map B.centralizer.j)

theorem torusImageWith_antitone (hZa : Antitone Zf) : Antitone (B.torusImageWith Zf) :=
  fun _ _ h => Subgroup.map_mono (hZa h)

theorem moyPrasadWith_eq_sup (x : B.Apartment) (r : ℝ≥0) :
    B.moyPrasadWith Zf x r =
      B.torusImageWith Zf r ⊔ B.apartment.sharpFiltration x (fun _ => (r : ℝ)) :=
  rfl

theorem torusImageWith_le_moyPrasadWith (x : B.Apartment) (r : ℝ≥0) :
    B.torusImageWith Zf r ≤ B.moyPrasadWith Zf x r :=
  le_sup_left

theorem filtration_le_moyPrasadWith (x : B.Apartment) (b : relativeRoots B.i) (r : ℝ≥0) :
    B.filtration x b.1 r ≤ B.moyPrasadWith Zf x r := by
  refine le_trans ?_ (le_sup_right : B.apartment.sharpFiltration x (fun _ => (r : ℝ)) ≤ _)
  rw [B.apartment.sharpFiltration_eq_iSup]
  exact le_iSup (fun c : relativeRoots B.i => B.apartment.filtration x c.1 (r : ℝ)) b

variable {Zf}

set_option maxHeartbeats 800000 in
/-- A torus image with trivial character valuation normalizes every root-depth subgroup. -/
theorem torusImageWith_le_normalizer_filtration
    (hZk : ∀ r, Zf r ≤ characterValuationKernel (fixedFieldValuation F) B.centralizer.Z)
    (x : B.Apartment) (r : NNReal) (a : characterLattice B.S) (s : ℝ) :
    B.torusImageWith Zf r ≤
      Subgroup.normalizer (B.filtration x a s : Set (rationalPoints H)) := by
  apply Subgroup.le_normalizer_iff.mpr
  rintro _ ⟨z, hz, rfl⟩ g hg
  have hzker : z ∈ characterValuationKernel (valuation F) B.centralizer.Z := by
    rw [characterValuationKernel_eq_of_isEquiv (valuation_isEquiv F)]
    exact hZk r hz
  have h := B.apartment.conj_mem_filtration (B.centralizer.toNormalizer z) hg
  rw [B.isOmegaCompatible.smul_eq_self hzker x, CentralizerDatum.toNormalizer,
    weylAction_centralizerToNormalizer, coe_centralizerToNormalizer] at h
  exact h

/-- The same torus image normalizes the two-factor block subgroups. -/
theorem torusImageWith_le_normalizer_filtrationBlockSubgroup
    (hZk : ∀ r, Zf r ≤ characterValuationKernel (fixedFieldValuation F) B.centralizer.Z)
    (x : B.Apartment) (r : NNReal) (s : ℝ)
    {a : characterLattice B.S} (ha : a ∈ relativeRoots B.i) :
    B.torusImageWith Zf r ≤ Subgroup.normalizer
      (B.filtrationBlockSubgroup (exists_order_eq_one F) x s ha : Set (rationalPoints H)) := by
  apply Subgroup.le_normalizer_iff.mpr
  intro z hz g hg
  obtain ⟨v, hv, w, hw, rfl⟩ := hg
  have hv' := Subgroup.le_normalizer_iff.mp
    (B.torusImageWith_le_normalizer_filtration hZk x r a s) z hz v hv
  have hw' : z * w * z⁻¹ ∈ B.apartment.doubleFiltration x a s := by
    by_cases h2a : 2 • a ∈ relativeRoots B.i
    · rw [B.apartment.doubleFiltration_of_mem x a s h2a] at hw ⊢
      exact Subgroup.le_normalizer_iff.mp
        (B.torusImageWith_le_normalizer_filtration hZk x r (2 • a) s) z hz w hw
    · rw [B.apartment.doubleFiltration_of_not_mem x a s h2a] at hw ⊢
      rw [Subgroup.mem_bot.mp hw]
      simp
  exact ⟨z * v * z⁻¹, hv', z * w * z⁻¹, hw', by group⟩

/-- The torus image normalizes every span of root-depth subgroups. -/
theorem torusImageWith_le_normalizer_depthRootSpan
    (hZk : ∀ r, Zf r ≤ characterValuationKernel (fixedFieldValuation F) B.centralizer.Z)
    (x : B.Apartment) (r s : NNReal) (Ψ : Set (characterLattice B.S)) :
    B.torusImageWith Zf r ≤ Subgroup.normalizer
      (B.depthRootSpan x s Ψ : Set (rationalPoints H)) :=
  (le_iInf fun a : Ψ => B.torusImageWith_le_normalizer_filtration hZk x r a s).trans
    (Subgroup.iInf_normalizer_le_normalizer_iSup _)

/-- The opposite-root factorization retains both root depths, and its centralizer factor
lies in `Zf` at the sum of the depths. -/
theorem exists_rankOne_depth_factorization_with
    (hZa : Antitone Zf) (hZcomm : B.TorusCommutatorFriendlyWith Zf)
    (x : B.Apartment) {a : characterLattice B.S} (ha : a ∈ relativeRoots B.i)
    (r s : NNReal) (hpos : 0 < r + s)
    {u v : rationalPoints H}
    (hu : u ∈ B.filtration x a r) (hv : v ∈ B.filtration x (-a) s) :
    ∃ v' ∈ B.filtration x (-a) s,
      ∃ z ∈ Zf (r + s),
        ∃ u' ∈ B.filtration x a r,
          v' * rationalPoints.map B.centralizer.j z * u' = u * v := by
  by_cases hu1 : u = 1
  · subst u
    exact ⟨v, hv, 1, (Zf (r + s)).one_mem, 1, (B.filtration x a r).one_mem, by simp⟩
  by_cases hv1 : v = 1
  · subst v
    exact ⟨1, (B.filtration x (-a) s).one_mem, 1, (Zf (r + s)).one_mem, u, hu, by simp⟩
  let : Smooth H.X.hom := B.isConnectedReductive.smooth
  have hT := B.isMaximalSplitTorus.isSplitSubtorus.1
  have hrank := rootRankOneFactorization (UnramifiedClosure F) H B.isConnectedReductive
    B.S B.i B.isMaximalSplitTorus
  have hneg : -a ∈ relativeRoots B.i :=
    KPApartmentData.neg_mem_relativeRoots_of_rankOne hT hrank x ha
  obtain ⟨t, ht⟩ := KPApartmentData.exists_val_eq_coe x ha hu.1 hu1
  obtain ⟨t', ht'⟩ := KPApartmentData.exists_val_eq_coe x hneg hv.1 hv1
  have hrt : (r : ℝ) ≤ t := by
    have h := hu.2
    rw [ht, WithTop.coe_le_coe] at h
    exact h
  have hst : (s : ℝ) ≤ t' := by
    have h := hv.2
    rw [ht', WithTop.coe_le_coe] at h
    exact h
  have hsum : 0 < t + t' := by
    have hpos' : 0 < (r : ℝ) + (s : ℝ) := by exact_mod_cast hpos
    linarith
  have hspan := relativeRootsRestrictedCharactersSpan (UnramifiedClosure F) H
    B.isConnectedReductive B.S B.i B.isMaximalSplitTorus
  obtain ⟨v', hv', zG, hzG, u', hu', heq, hvt, hut, -⟩ :=
    B.apartment.exists_rankOne_factorization hT (hT.finite_relativeRoots B.i)
      hspan hrank x ha hneg hu.1 hu1 hv.1 hv1 ht ht' hsum
  let T : Over (Spec (CommRingCat.of (UnramifiedClosure F))) := Over.mk (𝟙 _)
  have hzG' : zG ∈ (torusCentralizer B.i).carrier T := by
    rwa [torusCentralizer_carrier_base]
  let z := (B.centralizer.isRepresentedBy.pointsEquiv T).symm ⟨zG, hzG'⟩
  have hz : rationalPoints.map B.centralizer.j z = zG :=
    SubgroupFunctor.IsRepresentedBy.pointsEquiv_symm_comp B.centralizer.isRepresentedBy _
  let depth : NNReal := ⟨t + t', hsum.le⟩
  have hdepth : 0 < depth := hsum
  have hvalue :
      (((depth : ℝ) : WithTop ℝ)) = x.val a u + x.val (-a) v := by
    rw [ht, ht', ← WithTop.coe_add]
    rfl
  have hcomm :
      v⁻¹ * u * v * u⁻¹ =
        (v⁻¹ * v') * rationalPoints.map B.centralizer.j z * (u' * u⁻¹) := by
    rw [hz]
    calc v⁻¹ * u * v * u⁻¹ = v⁻¹ * (u * v) * u⁻¹ := by group
      _ = v⁻¹ * (v' * zG * u') * u⁻¹ := by rw [heq]
      _ = (v⁻¹ * v') * zG * (u' * u⁻¹) := by group
  have hzdepth : z ∈ Zf depth :=
    hZcomm x ⟨a, ha⟩ u v hu.1 hu1 hv.1 hv1 depth hdepth hvalue
      (v⁻¹ * v') (u' * u⁻¹) z
      ((rootGroupPoints B.i (-a)).mul_mem ((rootGroupPoints B.i (-a)).inv_mem hv.1) hv')
      ((rootGroupPoints B.i a).mul_mem hu' ((rootGroupPoints B.i a).inv_mem hu.1)) hcomm
  have hrsdepth : r + s ≤ depth := by
    change (r + s : NNReal) ≤ ⟨t + t', hsum.le⟩
    apply NNReal.coe_le_coe.mp
    change (r : ℝ) + (s : ℝ) ≤ t + t'
    linarith
  refine ⟨v', ⟨hv', (WithTop.coe_le_coe.mpr hst).trans hvt⟩,
    z, hZa hrsdepth hzdepth,
    u', ⟨hu', (WithTop.coe_le_coe.mpr hrt).trans hut⟩, ?_⟩
  rw [hz]
  exact heq.symm

/-- Ordinary opposite-root exchange at one positive depth. -/
theorem filtration_mul_opposite_subset_torusImageWith
    (hZa : Antitone Zf) (hZcomm : B.TorusCommutatorFriendlyWith Zf) (x : B.Apartment)
    {a : characterLattice B.S} (ha : a ∈ relativeRoots B.i)
    (r : NNReal) (hr : 0 < r) :
    (B.filtration x a r : Set (rationalPoints H)) * B.filtration x (-a) r ⊆
      (B.filtration x (-a) r : Set (rationalPoints H)) *
        (B.torusImageWith Zf r : Set (rationalPoints H)) * B.filtration x a r := by
  rintro _ ⟨u, hu, v, hv, rfl⟩
  obtain ⟨v', hv', z, hz, u', hu', heq⟩ :=
    B.exists_rankOne_depth_factorization_with hZa hZcomm x ha r r (by positivity) hu hv
  change u * v ∈ _
  rw [← heq]
  exact Set.mul_mem_mul (Set.mul_mem_mul hv'
    (Subgroup.mem_map.mpr ⟨z, hZa (by simp) hz, rfl⟩)) hu'

/-- Exchange a doubled-root element with an opposite ordinary root element. The new
positive coordinate stays in the two-factor block at the doubled-root depth. -/
theorem exists_doublePositive_coordinates_with
    (hZa : Antitone Zf) (hZcomm : B.TorusCommutatorFriendlyWith Zf)
    (x : B.Apartment) {a : characterLattice B.S}
    (ha : a ∈ relativeRoots B.i) (h2a : 2 • a ∈ relativeRoots B.i)
    (r s : NNReal) (hpos : 0 < r / 2 + s)
    {u v : rationalPoints H} (hu : u ∈ B.filtration x (2 • a) r)
    (hv : v ∈ B.filtration x (-a) s) :
    ∃ v' ∈ B.filtration x (-a) s, ∃ z ∈ Zf (r / 2 + s),
      ∃ u' ∈ B.apartment.filtrationBlock x (fun _ => (r : ℝ)) a,
        v' * rationalPoints.map B.centralizer.j z * u' = u * v := by
  have huBlock : u ∈ B.apartment.filtrationBlock x (fun _ => (r : ℝ)) a := by
    refine ⟨1, (B.filtration x a r).one_mem, u, ?_, one_mul _⟩
    rw [B.apartment.doubleFiltration_of_mem x a r h2a]
    exact hu
  have hOneBlock : (1 : rationalPoints H) ∈
      B.apartment.filtrationBlock x (fun _ => (r : ℝ)) a :=
    ⟨1, (B.filtration x a r).one_mem, 1, (B.apartment.doubleFiltration x a r).one_mem,
      one_mul _⟩
  by_cases hu1 : u = 1
  · exact ⟨v, hv, 1, (Zf _).one_mem, 1, hOneBlock, by simp [hu1]⟩
  by_cases hv1 : v = 1
  · exact ⟨1, (B.filtration x (-a) s).one_mem, 1, (Zf _).one_mem, u, huBlock, by simp [hv1]⟩
  have huHalf : u ∈ B.filtration x a (r / 2 : NNReal) := by
    have h := B.apartment.filtration_double_le_half x ha h2a (r : ℝ) hu
    simpa only [NNReal.coe_div, NNReal.coe_ofNat] using h
  obtain ⟨v', hv', z, hz, u', hu', heq⟩ :=
    B.exists_rankOne_depth_factorization_with hZa hZcomm x ha (r / 2) s hpos huHalf hv
  obtain ⟨t, ht⟩ := KPApartmentData.exists_val_eq_coe x ha huHalf.1 hu1
  have hneg : -a ∈ relativeRoots B.i := by
    let : Smooth H.X.hom := B.isConnectedReductive.smooth
    exact KPApartmentData.neg_mem_relativeRoots_of_rankOne
      B.isMaximalSplitTorus.isSplitSubtorus.1
      (rootRankOneFactorization (UnramifiedClosure F) H B.isConnectedReductive B.S B.i
        B.isMaximalSplitTorus) x ha
  obtain ⟨t', ht'⟩ := KPApartmentData.exists_val_eq_coe x hneg hv.1 hv1
  have hrt : (r : ℝ) / 2 ≤ t := by
    have h := huHalf.2
    rw [ht, WithTop.coe_le_coe] at h
    exact h
  have hst : (s : ℝ) ≤ t' := by
    have h := hv.2
    rw [ht', WithTop.coe_le_coe] at h
    exact h
  have hsum : 0 < t + t' := by
    have hpos' : 0 < (r : ℝ) / 2 + (s : ℝ) := by exact_mod_cast hpos
    linarith
  have hdelta := B.rankOne_double_positive_difference (exists_order_eq_one F) x ha h2a
    hu.1 hu1 hv.1 hv1 hv'.1
    (map_mem_centralizerPoints B.centralizer.isRepresentedBy z) hu'.1 heq.symm ht ht' hsum
  have hdeltaFil : u' * u⁻¹ ∈ B.filtration x a r := by
    refine ⟨(rootGroupPoints B.i a).mul_mem hu'.1
      ((rootGroupPoints B.i a).inv_mem huHalf.1), ?_⟩
    apply le_trans (WithTop.coe_le_coe.mpr ?_) hdelta
    linarith [s.coe_nonneg]
  have hu'Block : u' ∈ B.apartment.filtrationBlock x (fun _ => (r : ℝ)) a := by
    refine ⟨u' * u⁻¹, hdeltaFil, u, ?_, inv_mul_cancel_right _ _⟩
    rw [B.apartment.doubleFiltration_of_mem x a r h2a]
    exact hu
  exact ⟨v', hv', z, hz, u', hu'Block, heq⟩

/-- The doubled positive factor exchanges with the negative ordinary factor while
retaining the entire positive block. -/
theorem doubleFiltration_mul_opposite_subset_block_with
    (hZa : Antitone Zf) (hZcomm : B.TorusCommutatorFriendlyWith Zf)
    (x : B.Apartment) {a : characterLattice B.S} (ha : a ∈ relativeRoots B.i)
    (r : NNReal) (hr : 0 < r) :
    (B.apartment.doubleFiltration x a r : Set (rationalPoints H)) *
        B.filtration x (-a) r ⊆
      (B.filtration x (-a) r : Set (rationalPoints H)) *
        (B.torusImageWith Zf r : Set (rationalPoints H)) *
          B.apartment.filtrationBlock x (fun _ => (r : ℝ)) a := by
  rintro _ ⟨u, hu, v, hv, rfl⟩
  change u * v ∈ _
  by_cases h2a : 2 • a ∈ relativeRoots B.i
  · rw [B.apartment.doubleFiltration_of_mem x a r h2a] at hu
    obtain ⟨v', hv', z, hz, u', hu', heq⟩ :=
      B.exists_doublePositive_coordinates_with hZa hZcomm x ha h2a r r (by positivity) hu hv
    have hz' : rationalPoints.map B.centralizer.j z ∈ B.torusImageWith Zf r :=
      Subgroup.mem_map.mpr ⟨z, hZa (by simp) hz, rfl⟩
    rw [← heq]
    exact Set.mul_mem_mul (Set.mul_mem_mul hv' hz') hu'
  · rw [B.apartment.doubleFiltration_of_not_mem x a r h2a] at hu
    rw [Subgroup.mem_bot.mp hu, one_mul]
    have h1 : (1 : rationalPoints H) ∈
        B.apartment.filtrationBlock x (fun _ => (r : ℝ)) a :=
      (B.filtrationBlockSubgroup (exists_order_eq_one F) x r ha).one_mem
    simpa only [mul_one] using
      Set.mul_mem_mul (Set.mul_mem_mul hv (B.torusImageWith Zf r).one_mem) h1

/-- Inversion of the mixed doubled-positive exchange gives the other mixed exchange,
retaining the negative block. -/
theorem filtration_mul_oppositeDouble_subset_block_with
    (hZa : Antitone Zf) (hZcomm : B.TorusCommutatorFriendlyWith Zf)
    (x : B.Apartment) {a : characterLattice B.S} (ha : a ∈ relativeRoots B.i)
    (r : NNReal) (hr : 0 < r) :
    (B.filtration x a r : Set (rationalPoints H)) *
        B.apartment.doubleFiltration x (-a) r ⊆
      B.apartment.filtrationBlock x (fun _ => (r : ℝ)) (-a) *
        (B.torusImageWith Zf r : Set (rationalPoints H)) * B.filtration x a r := by
  have hneg : -a ∈ relativeRoots B.i := by
    let : Smooth H.X.hom := B.isConnectedReductive.smooth
    exact KPApartmentData.neg_mem_relativeRoots_of_rankOne
      B.isMaximalSplitTorus.isSplitSubtorus.1
      (rootRankOneFactorization (UnramifiedClosure F) H B.isConnectedReductive B.S B.i
        B.isMaximalSplitTorus) x ha
  rintro _ ⟨u, hu, v, hv, rfl⟩
  have hinv : u⁻¹ ∈ B.filtration x (-(-a)) r := by
    rw [neg_neg]
    exact (B.filtration x a r).inv_mem hu
  have hex := B.doubleFiltration_mul_opposite_subset_block_with hZa hZcomm x hneg r hr
    (Set.mul_mem_mul ((B.apartment.doubleFiltration x (-a) r).inv_mem hv) hinv)
  obtain ⟨_, ⟨w, hw, z, hz, rfl⟩, b, hb, heq⟩ := hex
  rw [neg_neg] at hw
  have heq' : b⁻¹ * z⁻¹ * w⁻¹ = u * v := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv heq
  change u * v ∈ _
  rw [← heq']
  exact Set.mul_mem_mul (Set.mul_mem_mul
    ((B.filtrationBlockSubgroup (exists_order_eq_one F) x r hneg).inv_mem hb)
    ((B.torusImageWith Zf r).inv_mem hz)) ((B.filtration x a r).inv_mem hw)

/-- The two doubled factors exchange by ordinary rank-one exchange in the doubled-root
direction; absent factors are the identity subgroup. -/
theorem doubleFiltration_mul_oppositeDouble_subset_torusImageWith
    (hZa : Antitone Zf) (hZcomm : B.TorusCommutatorFriendlyWith Zf) (x : B.Apartment)
    {a : characterLattice B.S} (r : NNReal) (hr : 0 < r) :
    (B.apartment.doubleFiltration x a r : Set (rationalPoints H)) *
        B.apartment.doubleFiltration x (-a) r ⊆
      (B.apartment.doubleFiltration x (-a) r : Set (rationalPoints H)) *
        (B.torusImageWith Zf r : Set (rationalPoints H)) *
          B.apartment.doubleFiltration x a r := by
  by_cases h2a : 2 • a ∈ relativeRoots B.i
  · by_cases hneg2a : 2 • -a ∈ relativeRoots B.i
    · rw [B.apartment.doubleFiltration_of_mem x a r h2a,
        B.apartment.doubleFiltration_of_mem x (-a) r hneg2a]
      simpa only [smul_neg] using
        B.filtration_mul_opposite_subset_torusImageWith hZa hZcomm x h2a r hr
    · rw [B.apartment.doubleFiltration_of_not_mem x (-a) r hneg2a]
      rintro _ ⟨u, hu, v, hv, rfl⟩
      change u * v ∈ _
      rw [Subgroup.mem_bot.mp hv, mul_one]
      simpa only [one_mul] using Set.mul_mem_mul
        (Set.mul_mem_mul (Subgroup.one_mem (⊥ : Subgroup (rationalPoints H)))
          (B.torusImageWith Zf r).one_mem) hu
  · rw [B.apartment.doubleFiltration_of_not_mem x a r h2a]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    change u * v ∈ _
    rw [Subgroup.mem_bot.mp hu, one_mul]
    simpa only [mul_one] using Set.mul_mem_mul
      (Set.mul_mem_mul hv (B.torusImageWith Zf r).one_mem)
      (Subgroup.one_mem (⊥ : Subgroup (rationalPoints H)))

/-- Local exchange of the indivisible-root blocks at positive depth, including both factors
in a nonreduced root system. -/
theorem filtrationBlock_mul_opposite_subset_with
    (hZa : Antitone Zf)
    (hZk : ∀ r, Zf r ≤ characterValuationKernel (fixedFieldValuation F) B.centralizer.Z)
    (hZcomm : B.TorusCommutatorFriendlyWith Zf)
    (x : B.Apartment) {a : characterLattice B.S} (ha : a ∈ relativeRoots B.i)
    (r : NNReal) (hr : 0 < r) :
    B.apartment.filtrationBlock x (fun _ => (r : ℝ)) a *
        B.apartment.filtrationBlock x (fun _ => (r : ℝ)) (-a) ⊆
      B.apartment.filtrationBlock x (fun _ => (r : ℝ)) (-a) *
        (B.torusImageWith Zf r : Set (rationalPoints H)) *
          B.apartment.filtrationBlock x (fun _ => (r : ℝ)) a := by
  have hneg : -a ∈ relativeRoots B.i := by
    let : Smooth H.X.hom := B.isConnectedReductive.smooth
    exact KPApartmentData.neg_mem_relativeRoots_of_rankOne
      B.isMaximalSplitTorus.isSplitSubtorus.1
      (rootRankOneFactorization (UnramifiedClosure F) H B.isConnectedReductive B.S B.i
        B.isMaximalSplitTorus) x ha
  exact twoFactorBlockExchange
    (B.filtration x a r) (B.apartment.doubleFiltration x a r)
    (B.filtration x (-a) r) (B.apartment.doubleFiltration x (-a) r)
    (B.filtrationBlockSubgroup (exists_order_eq_one F) x r ha)
    (B.filtrationBlockSubgroup (exists_order_eq_one F) x r hneg)
    (B.torusImageWith Zf r) rfl rfl
    (B.filtration_le_filtrationBlockSubgroup (exists_order_eq_one F) x r ha)
    (B.doubleFiltration_le_filtrationBlockSubgroup (exists_order_eq_one F) x r ha)
    (B.filtration_le_filtrationBlockSubgroup (exists_order_eq_one F) x r hneg)
    (B.torusImageWith_le_normalizer_filtrationBlockSubgroup hZk x r r ha)
    (B.torusImageWith_le_normalizer_filtrationBlockSubgroup hZk x r r hneg)
    (B.filtration_mul_opposite_subset_torusImageWith hZa hZcomm x ha r hr)
    (B.doubleFiltration_mul_opposite_subset_block_with hZa hZcomm x ha r hr)
    (B.filtration_mul_oppositeDouble_subset_block_with hZa hZcomm x ha r hr)
    (B.doubleFiltration_mul_oppositeDouble_subset_torusImageWith hZa hZcomm x r hr)

/-- Global covering of the sharp constant-depth subgroup by the two sign spans and the
torus image. -/
theorem sharpFiltration_subset_signs_mul_torusImageWith
    (hZa : Antitone Zf)
    (hZk : ∀ r, Zf r ≤ characterValuationKernel (fixedFieldValuation F) B.centralizer.Z)
    (hZcomm : B.TorusCommutatorFriendlyWith Zf)
    (x : B.Apartment) (r : NNReal) (hr : 0 < r)
    (mu : cocharacterLattice B.S) (hmu : IsGenericCocharacter B.i mu) :
    (B.apartment.sharpFiltration x (fun _ => (r : ℝ)) : Set (rationalPoints H)) ⊆
      (B.depthRootSpan x r (positiveRelativeRoots B.i (-mu)) : Set (rationalPoints H)) *
        B.depthRootSpan x r (positiveRelativeRoots B.i mu) * B.torusImageWith Zf r := by
  let : Smooth H.X.hom := B.isConnectedReductive.smooth
  have hT := B.isMaximalSplitTorus.isSplitSubtorus.1
  have hneg : ∀ c ∈ relativeRoots B.i, -c ∈ relativeRoots B.i := fun c hc =>
    KPApartmentData.neg_mem_relativeRoots_of_rankOne hT
      (rootRankOneFactorization (UnramifiedClosure F) H B.isConnectedReductive B.S B.i
        B.isMaximalSplitTorus) x hc
  have hex (c : characterLattice B.S) (hc : c ∈ relativeRoots B.i) :
      B.apartment.filtrationBlock x (fun _ => (r : ℝ)) (-c) *
        B.apartment.filtrationBlock x (fun _ => (r : ℝ)) c ⊆
      B.apartment.filtrationBlock x (fun _ => (r : ℝ)) c *
        B.apartment.filtrationBlock x (fun _ => (r : ℝ)) (-c) * B.torusImageWith Zf r := by
    have he := B.filtrationBlock_mul_opposite_subset_with hZa hZk hZcomm x (hneg c hc) r hr
    simp only [neg_neg] at he
    refine he.trans (le_of_eq ?_)
    have hcZ := Subgroup.set_mul_normalizer_comm
      (B.torusImageWith Zf r : Set (rationalPoints H))
      (B.filtrationBlockSubgroup (exists_order_eq_one F) x r (hneg c hc))
      (B.torusImageWith_le_normalizer_filtrationBlockSubgroup hZk x r r (hneg c hc))
    change (B.torusImageWith Zf r : Set (rationalPoints H)) *
        B.apartment.filtrationBlock x (fun _ => (r : ℝ)) (-c) =
      B.apartment.filtrationBlock x (fun _ => (r : ℝ)) (-c) * B.torusImageWith Zf r at hcZ
    rw [mul_assoc, hcZ, ← mul_assoc]
  have h := B.sharpFiltration_subset_depthExchangeSet r hT
    (hT.finite_relativeRoots B.i)
    (B.isAffineRootSystemWithRankZero_extendedAffineRoots (exists_order_eq_one F))
    B.derivativeRoots_extendedAffineRoots hneg hex mu hmu
  have hpos : realPositiveRoots B.i ((1 : ℝ) ⊗ₜ[ℤ] mu) = positiveRelativeRoots B.i mu := by
    ext c
    simp only [realPositiveRoots, positiveRelativeRoots, Set.mem_ofPred_eq, eval_tmul,
      one_mul, Int.cast_pos]
  have hnegpos : realPositiveRoots B.i (-((1 : ℝ) ⊗ₜ[ℤ] mu)) =
      positiveRelativeRoots B.i (-mu) := by
    ext c
    simp only [realPositiveRoots, positiveRelativeRoots, Set.mem_ofPred_eq, map_neg,
      eval_tmul, one_mul, neg_pos]
    constructor
    · rintro ⟨hc, h⟩
      exact ⟨hc, by exact_mod_cast h⟩
    · rintro ⟨hc, h⟩
      exact ⟨hc, by exact_mod_cast h⟩
  simpa only [depthExchangeSet, hpos, hnegpos] using h

/-- **Positive-depth sign product for a supplied torus filtration.** For `r > 0` and a
generic cocharacter `mu`, `moyPrasadWith Zf x r` is the set product of the negative root
span, the torus image and the positive root span, all at depth `r`. -/
theorem moyPrasadWith_eq_negative_image_positive
    (hZa : Antitone Zf)
    (hZk : ∀ r, Zf r ≤ characterValuationKernel (fixedFieldValuation F) B.centralizer.Z)
    (hZcomm : B.TorusCommutatorFriendlyWith Zf)
    (x : B.Apartment) (r : NNReal) (hr : 0 < r)
    (mu : cocharacterLattice B.S) (hmu : IsGenericCocharacter B.i mu) :
    (B.moyPrasadWith Zf x r : Set (rationalPoints H)) =
      (B.rootFiltrationSpan x (positiveRelativeRoots B.i (-mu)) r : Set (rationalPoints H)) *
        (B.torusImageWith Zf r : Set (rationalPoints H)) *
          B.rootFiltrationSpan x (positiveRelativeRoots B.i mu) r := by
  simp only [← depthRootSpan_eq_rootFiltrationSpan]
  let N := B.depthRootSpan x r (positiveRelativeRoots B.i (-mu))
  let Q := B.depthRootSpan x r (positiveRelativeRoots B.i mu)
  let Z := B.torusImageWith Zf r
  have hnormal : B.torusImageWith Zf r ≤ Subgroup.normalizer
      (B.apartment.sharpFiltration x (fun _ => (r : ℝ)) : Set (rationalPoints H)) := by
    rw [B.apartment.sharpFiltration_eq_iSup]
    exact (le_iInf fun a : relativeRoots B.i =>
      B.torusImageWith_le_normalizer_filtration hZk x r a r).trans
        (Subgroup.iInf_normalizer_le_normalizer_iSup _)
  have hprod : (B.moyPrasadWith Zf x r : Set (rationalPoints H)) =
      (Z : Set (rationalPoints H)) *
        B.apartment.sharpFiltration x (fun _ => (r : ℝ)) :=
    Subgroup.coe_mul_of_left_le_normalizer_right _ _ hnormal
  have hZN : (Z : Set (rationalPoints H)) * N = (N : Set (rationalPoints H)) * Z :=
    Subgroup.set_mul_normalizer_comm _ _
      (B.torusImageWith_le_normalizer_depthRootSpan hZk x r r _)
  have hZQ : (Z : Set (rationalPoints H)) * Q = (Q : Set (rationalPoints H)) * Z :=
    Subgroup.set_mul_normalizer_comm _ _
      (B.torusImageWith_le_normalizer_depthRootSpan hZk x r r _)
  have hcollect : (Z : Set (rationalPoints H)) * ((N : Set (rationalPoints H)) * Q * Z) =
      (N : Set (rationalPoints H)) * Z * Q := by
    calc (Z : Set (rationalPoints H)) * ((N : Set (rationalPoints H)) * Q * Z)
        = ((Z : Set (rationalPoints H)) * N) * Q * Z := by
          simp only [mul_assoc]
      _ = ((N : Set (rationalPoints H)) * Z) * Q * Z := by rw [hZN]
      _ = (N : Set (rationalPoints H)) * ((Z : Set (rationalPoints H)) * Q) * Z := by
          rw [mul_assoc (N : Set (rationalPoints H))]
      _ = (N : Set (rationalPoints H)) * ((Q : Set (rationalPoints H)) * Z) * Z := by
          rw [hZQ]
      _ = ((N : Set (rationalPoints H)) * Q) * ((Z : Set (rationalPoints H)) * Z) := by
          simp only [mul_assoc]
      _ = ((N : Set (rationalPoints H)) * Q) * Z := by rw [coe_mul_coe]
      _ = (N : Set (rationalPoints H)) * Z * Q := by
          rw [mul_assoc, ← hZQ, ← mul_assoc]
  apply Set.Subset.antisymm
  · rw [hprod]
    exact (Set.mul_subset_mul_left
      (B.sharpFiltration_subset_signs_mul_torusImageWith hZa hZk hZcomm x r hr mu
        hmu)).trans (le_of_eq hcollect)
  · have hle (nu : cocharacterLattice B.S) :
        B.depthRootSpan x r (positiveRelativeRoots B.i nu) ≤ B.moyPrasadWith Zf x r :=
      iSup_le fun a => B.filtration_le_moyPrasadWith Zf x ⟨a, a.2.1⟩ r
    rintro g ⟨_, ⟨n, hn, z, hz, rfl⟩, q, hq, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hle (-mu) hn)
      (B.torusImageWith_le_moyPrasadWith Zf x r hz)) (hle mu hq)

end Langlands.Geometry.Building.MaximalUnramified.BuildingData
