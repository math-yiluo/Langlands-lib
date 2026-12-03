import Langlands.Geometry.Building.IntegerValuationExtendedAffineRoots
import Langlands.Geometry.Building.TameDescent.MoyPrasadDescent
import Langlands.Geometry.Building.TorusFiltration.LeftContinuity

/-! # Replacing finite strict depths by ordinary depths

Strict depths in a finite concave function can all be raised by one small positive
real number. The resulting ordinary function is concave and defines the same subgroup.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

private theorem exists_pos_le_on_finite {Index : Type*} {s : Set Index} (hs : s.Finite)
    {d : Index → ℝ} (hd : ∀ i ∈ s, 0 < d i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε ≤ d i := by
  by_cases h : s.Nonempty
  · obtain ⟨i, hi, hmin⟩ := Set.exists_min_image s d hs h
    exact ⟨d i, hd i hi, hmin⟩
  · exact ⟨1, zero_lt_one, fun i hi => (h ⟨i, hi⟩).elim⟩

/-- The real depth obtained from `d` by increasing its real value by `δ` at a strict depth
and retaining its real value at an ordinary depth. -/
def FiniteDepth.raiseStrict (δ : ℝ) (d : FiniteDepth) : ℝ :=
  d.re + if d.strict then δ else 0

private theorem exists_raisedDepth_add_le {d a b : FiniteDepth} (h : d ≤ a + b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ ε →
      FiniteDepth.raiseStrict δ d ≤ FiniteDepth.raiseStrict δ a + FiniteDepth.raiseStrict δ b := by
  rcases FiniteDepth.le_iff.mp h with h | ⟨hre, hflag⟩
  · change d.re < a.re + b.re at h
    refine ⟨a.re + b.re - d.re, sub_pos.mpr h, fun δ hδ hle => ?_⟩
    have h₁ : FiniteDepth.raiseStrict δ d ≤ d.re + δ := by
      unfold FiniteDepth.raiseStrict
      split <;> linarith
    have h₂ (z : FiniteDepth) : z.re ≤ FiniteDepth.raiseStrict δ z := by
      unfold FiniteDepth.raiseStrict
      split <;> linarith
    linarith [h₂ a, h₂ b]
  · change d.re = a.re + b.re at hre
    change d.strict ≤ (a.strict || b.strict) at hflag
    refine ⟨1, zero_lt_one, fun δ hδ _ => ?_⟩
    cases hd : d.strict <;> cases ha : a.strict <;> cases hb : b.strict <;>
      simp [hd, ha, hb, not_le_of_gt Bool.false_lt_true] at hflag <;>
      simp [FiniteDepth.raiseStrict, hd, ha, hb] <;> linarith

section Local

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem minimalCongruentPoints_eq_of_ceil_eq_of_le_one
    (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
    [IsAffine T.X.left] (hT : IsTorus T.toGrp)
    {u v : ℝ≥0} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1)
    (hc : ⌈(u : ℝ) * splittingDegree F T hT⌉ = ⌈(v : ℝ) * splittingDegree F T hT⌉) :
    minimalCongruentPoints F T hT u = minimalCongruentPoints F T hT v := by
  rcases hv.lt_or_eq with hv | rfl
  · have hu₁ := huv.trans_lt hv
    refine (minimalCongruentPoints_of_lt_one F T hT ⟨u, hu₁⟩).trans
      (Eq.trans ?_ (minimalCongruentPoints_of_lt_one F T hT ⟨v, hv⟩).symm)
    rw [minimalCongruentShallowSubgroup, minimalCongruentShallowSubgroup,
      ite_eq_right (show ((⟨u, hu₁⟩ : Set.Iio (1 : ℝ≥0)) : ℝ≥0) ≠ 0 from hu.ne'),
      ite_eq_right (show ((⟨v, hv⟩ : Set.Iio (1 : ℝ≥0)) : ℝ≥0) ≠ 0 from
        (hu.trans_le huv).ne')]
    exact congrArg _ (le_antisymm (inducedTorusStandardImages_le_of_ceil_eq F T hT hu
      (hu.trans_le huv) hc) (inducedTorusStandardImages_le_of_ceil_eq F T hT
      (hu.trans_le huv) hu hc.symm))
  · rcases huv.lt_or_eq with hu₁ | rfl
    · have h1 : minimalCongruentPoints F T hT 1 =
          (connectedNeronModel F T hT).congruenceSubgroup := by
        simpa using minimalCongruentPoints_pnat F T hT 1
      refine (minimalCongruentPoints_of_lt_one F T hT ⟨u, hu₁⟩).trans ?_
      rw [h1, minimalCongruentShallowSubgroup,
        ite_eq_right (show ((⟨u, hu₁⟩ : Set.Iio (1 : ℝ≥0)) : ℝ≥0) ≠ 0 from hu.ne')]
      exact sup_eq_left.mpr (inducedTorusStandardImages_le_congruenceSubgroup F T hT hu hc)
    · rfl

/-- Immediately to the right of any nonnegative depth the minimal congruent points are
constant on some interval. The next ceiling endpoint at the finite splitting degree
gives such an interval for the fractional part. -/
theorem minimalCongruentPoints_exists_right_const
    (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
    [IsAffine T.X.left] (hT : IsTorus T.toGrp) (r : ℝ≥0) :
    ∃ s > r, ∀ u : ℝ≥0, r < u → u ≤ s →
      minimalCongruentPoints F T hT u = minimalCongruentPoints F T hT s := by
  obtain ⟨q, n, rfl⟩ := exists_depthParts r
  let N := splittingDegree F T hT
  have hN : (0 : ℝ) < N := by exact_mod_cast splittingDegree_pos F T hT
  let y := ((q : ℝ≥0) : ℝ) * N
  let m : ℤ := ⌊y⌋ + 1
  have hym : y < (m : ℝ) := by simpa only [m, Int.cast_add, Int.cast_one] using Int.lt_floor_add_one y
  have hmy : (m : ℝ) - 1 ≤ y := by
    simpa only [m, Int.cast_add, Int.cast_one, add_sub_cancel_right] using Int.floor_le y
  let y' : ℝ := (m : ℝ) / N
  have hqy : ((q : ℝ≥0) : ℝ) < y' := (lt_div_iff₀ hN).2 hym
  have hq₁ : ((q : ℝ≥0) : ℝ) < 1 := by exact_mod_cast q.2
  have hmN : m ≤ (N : ℤ) := by
    apply Int.add_one_le_iff.mpr
    apply Int.floor_lt.mpr
    simpa only [y, Int.cast_natCast, one_mul] using mul_lt_mul_of_pos_right hq₁ hN
  have hy₁ : y' ≤ 1 := (div_le_iff₀ hN).2 (by
    rw [one_mul]
    exact_mod_cast hmN)
  let q' : ℝ≥0 := ⟨y', (NNReal.coe_nonneg _).trans hqy.le⟩
  have hqq' : (q : ℝ≥0) < q' := hqy
  have hq'₁ : q' ≤ 1 := hy₁
  have hq'prod : (q' : ℝ) * N = (m : ℝ) := div_mul_cancel₀ _ hN.ne'
  have hceil (a : ℝ≥0) (ha : (q : ℝ≥0) < a) (ha' : a ≤ q') :
      ⌈(a : ℝ) * N⌉ = m := by
    rw [Int.ceil_eq_iff]
    have hal : ((q : ℝ≥0) : ℝ) < (a : ℝ) := ha
    have har : (a : ℝ) ≤ (q' : ℝ) := ha'
    exact ⟨hmy.trans_lt (mul_lt_mul_of_pos_right hal hN),
      (mul_le_mul_of_nonneg_right har hN.le).trans_eq hq'prod⟩
  refine ⟨q' + n, add_lt_add_left hqq' _, fun u hu hus => ?_⟩
  have hnu : (n : ℝ≥0) ≤ u := (le_add_self : (n : ℝ≥0) ≤ (q : ℝ≥0) + n).trans hu.le
  let a := u - (n : ℝ≥0)
  have ha : (q : ℝ≥0) < a := (lt_tsub_iff_right).mpr hu
  have ha' : a ≤ q' := tsub_le_iff_right.mpr hus
  have hca := (hceil a ha ha').trans (hceil q' hqq' le_rfl).symm
  have he := minimalCongruentPoints_eq_of_ceil_eq_of_le_one F T hT
    ((zero_le : 0 ≤ (q : ℝ≥0)).trans_lt ha) ha' hq'₁ hca
  have he' := minimalCongruentPoints_add_natCast_eq F T hT he n
  rwa [show a + n = u from tsub_add_cancel_of_le hnu] at he'

variable {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B : MaximalUnramified.BuildingData F H)

/-- Bounded finiteness of the extended affine roots gives an interval of ordinary depths
realizing the strict root filtration. -/
theorem filtrationPlus_eq_filtration_add_small (x : B.Apartment) (a : relativeRoots B.i)
    (r : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      B.apartment.filtrationPlus x a r = B.apartment.filtration x a (r + δ) := by
  let S := (fun ψ : B.Apartment →ᵃ[ℝ] ℝ => ψ x) ''
    {ψ | ψ ∈ B.apartment.extendedAffineRoots ∧ |ψ x| ≤ |r| + 1}
  have hS : S.Finite := (B.finite_bounded_extendedAffineRoots x (|r| + 1)).image _
  obtain ⟨ε, hε, hgap⟩ := exists_pos_le_on_finite (hS.inter_of_left (t := Set.Ioi r))
    (d := fun t => t - r) (fun _ ht => sub_pos.mpr ht.2)
  refine ⟨min 1 ε, lt_min zero_lt_one hε, fun δ hδ hδε => ?_⟩
  ext z
  rw [KPApartmentData.mem_filtrationPlus, KPApartmentData.mem_filtration]
  refine and_congr_right fun hz => ⟨fun h => ?_, fun h => ?_⟩
  · by_cases ht : x.val a z = ⊤
    · rw [ht]
      exact le_top
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp ht
      rw [← ht, WithTop.coe_lt_coe] at h
      rw [← ht, WithTop.coe_le_coe]
      by_cases hle : r + δ ≤ t
      · exact hle
      · exfalso
        have hδ₁ := hδε.trans (min_le_left 1 ε)
        have hbound : |t| ≤ |r| + 1 := abs_le.mpr
          ⟨by linarith [neg_abs_le r], by linarith [lt_of_not_ge hle, le_abs_self r]⟩
        let ψ := B.apartment.affineFunctional a x t
        have hψx : ψ x = t := by simp [ψ, KPApartmentData.affineFunctional_apply]
        have hψ : ψ ∈ B.apartment.extendedAffineRoots :=
          B.apartment.affineFunctional_mem_extendedAffineRoots hz ht.symm
        have htS : t ∈ S := ⟨ψ, ⟨hψ, by rw [hψx]; exact hbound⟩, hψx⟩
        linarith [hgap t ⟨htS, h⟩, hδε.trans (min_le_right 1 ε)]
  · exact (WithTop.coe_lt_coe.mpr (lt_add_of_pos_right r hδ)).trans_le h

private theorem depthTorusFiltration_strict_eq_ord_add_small (hT : IsTorus B.centralizer.Z)
    (r : ℝ) (hr : 0 ≤ r) : ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      B.depthTorusFiltration hT (DepthIndex.strict r) =
        B.depthTorusFiltration hT (DepthIndex.ord (r + δ)) := by
  let q : ℝ≥0 := ⟨r, hr⟩
  obtain ⟨s, hs, hconst⟩ :=
    minimalCongruentPoints_exists_right_const F (B.centralizerTorus hT) hT q
  have hqs : r < (s : ℝ) := hs
  refine ⟨(s : ℝ) - r, sub_pos.mpr hqs, fun δ hδ hδs => ?_⟩
  let t : ℝ≥0 := ⟨r + δ, add_nonneg hr hδ.le⟩
  have hqt : r < (t : ℝ) := lt_add_of_pos_right r hδ
  have hts : t ≤ s := by
    change r + δ ≤ (s : ℝ)
    linarith
  change B.depthTorusFiltration hT (DepthIndex.strict r) =
    B.depthTorusFiltration hT (DepthIndex.ord (t : ℝ))
  rw [B.depthTorusFiltration_strict, B.depthTorusFiltration_ord]
  refine le_antisymm (iSup_le fun u => iSup_le fun hu => ?_) (le_iSup_of_le t (le_iSup_of_le hqt le_rfl))
  rcases le_total u t with hut | htu
  · exact ((hconst u hu (hut.trans hts)).trans (hconst t hqt hts).symm).le
  · exact minimalCongruentPoints_antitone F (B.centralizerTorus hT) hT htu

/-- A finite concave depth function has an ordinary concave representative defining
the same subgroup. -/
theorem exists_ordinary_depthMoyPrasad_eq
    (hT : IsTorus B.centralizer.Z) (x : B.Apartment) (f : characterLattice B.S → DepthIndex)
    (hconc : KPApartmentData.IsDepthConcave (i := B.i) f)
    (hfin : ∀ a ∈ relativeRoots B.i ∪ {0}, f a ≠ ⊤) :
    ∃ g : characterLattice B.S → ℝ,
      KPApartmentData.IsDepthConcave (i := B.i) (fun a => DepthIndex.ord (g a)) ∧
      B.depthMoyPrasad hT x f = B.depthMoyPrasad hT x (fun a => DepthIndex.ord (g a)) := by
  classical
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  let R : Set (characterLattice B.S) := relativeRoots B.i ∪ {0}
  let d (a : characterLattice B.S) : FiniteDepth :=
    if h : f a ≠ ⊤ then WithTop.untop (f a) h else 0
  have hd (a : characterLattice B.S) (ha : a ∈ R) : DepthIndex.ofFinite (d a) = f a := by
    dsimp only [d]
    rw [dite_eq_left (hfin a ha)]
    exact WithTop.coe_untop _ _
  have hadd (a b : characterLattice B.S) (ha : a ∈ R) (hb : b ∈ R) (hab : a + b ∈ R) :
      d (a + b) ≤ d a + d b := by
    apply DepthIndex.ofFinite_le_ofFinite.mp
    rw [DepthIndex.ofFinite_add, hd _ hab, hd _ ha, hd _ hb]
    exact hconc a ha b hb hab
  have hd0 : 0 ≤ (d 0).re := by
    have h := hadd 0 0 (Or.inr rfl) (Or.inr rfl) (by simp [R])
    rw [zero_add] at h
    have hle : (d 0).re ≤ (d 0).re + (d 0).re := by
      rcases FiniteDepth.le_iff.mp h with h | ⟨h, -⟩
      · exact h.le
      · exact h.le
    linarith
  have hfR : R.Finite := (B.isMaximalSplitTorus.1.1.finite_relativeRoots B.i).union
    (Set.finite_singleton 0)
  have hroot (a : relativeRoots B.i) : ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      B.apartment.depthFiltration x a (f a) =
        B.apartment.depthFiltration x a (DepthIndex.ord (FiniteDepth.raiseStrict δ (d a))) := by
    rw [← hd _ (Or.inl a.2)]
    cases hda : d a with
    | mk r flag =>
      cases flag with
      | false => exact ⟨1, zero_lt_one, fun δ _ _ => by simp [FiniteDepth.raiseStrict, DepthIndex.ord]⟩
      | true =>
        obtain ⟨ε, hε, hfil⟩ := filtrationPlus_eq_filtration_add_small F B x a r
        refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
        change B.apartment.depthFiltration x a (DepthIndex.strict r) =
          B.apartment.depthFiltration x a (DepthIndex.ord (r + δ))
        rw [KPApartmentData.depthFiltration_strict, KPApartmentData.depthFiltration_ord]
        exact hfil δ hδ hδε
  have htorus : ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      B.depthTorusFiltration hT (f 0) =
        B.depthTorusFiltration hT (DepthIndex.ord (FiniteDepth.raiseStrict δ (d 0))) := by
    rw [← hd 0 (Or.inr rfl)]
    cases hd0' : d 0 with
    | mk r flag =>
      have hr : 0 ≤ r := by simpa only [hd0'] using hd0
      cases flag with
      | false => exact ⟨1, zero_lt_one, fun δ _ _ => by simp [FiniteDepth.raiseStrict, DepthIndex.ord]⟩
      | true =>
        obtain ⟨ε, hε, hfil⟩ := depthTorusFiltration_strict_eq_ord_add_small F B hT r hr
        refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
        change B.depthTorusFiltration hT (DepthIndex.strict r) =
          B.depthTorusFiltration hT (DepthIndex.ord (r + δ))
        exact hfil δ hδ hδε
  let C := {p : characterLattice B.S × characterLattice B.S |
    p ∈ R ×ˢ R ∧ p.1 + p.2 ∈ R}
  have hC : C.Finite := (hfR.prod hfR).subset fun _ h => h.1
  have hineq (p : C) := exists_raisedDepth_add_le (hadd p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
  choose er her hr using hroot
  choose ec hec hc using hineq
  obtain ⟨et, het, ht⟩ := htorus
  obtain ⟨r, hr0, hre⟩ := exists_pos_le_on_finite (B.isMaximalSplitTorus.1.1.finite_relativeRoots B.i)
    (d := fun a => if h : a ∈ relativeRoots B.i then er ⟨a, h⟩ else 1)
    (fun a ha => by simpa only [dite_eq_left ha] using her ⟨a, ha⟩)
  obtain ⟨c, hc0, hce⟩ := exists_pos_le_on_finite hC
    (d := fun p => if h : p ∈ C then ec ⟨p, h⟩ else 1)
    (fun p hp => by simpa only [dite_eq_left hp] using hec ⟨p, hp⟩)
  let δ := min r (min c et)
  have hδ : 0 < δ := lt_min hr0 (lt_min hc0 het)
  refine ⟨fun a => FiniteDepth.raiseStrict δ (d a), ?_, ?_⟩
  · intro a ha b hb hab
    rw [DepthIndex.ord_add_ord, DepthIndex.ord_le_ord]
    let p : C := ⟨(a, b), ⟨ha, hb⟩, hab⟩
    have hle : c ≤ ec p := by simpa only [dite_eq_left p.2] using hce p.1 p.2
    exact hc p δ hδ.le ((min_le_right _ _).trans ((min_le_left _ _).trans hle))
  · unfold MaximalUnramified.BuildingData.depthMoyPrasad
    rw [ht δ hδ ((min_le_right _ _).trans (min_le_right _ _))]
    congr 1
    exact iSup_congr fun a => by
      have hle : r ≤ er a := by simpa only [dite_eq_left a.2] using hre a a.2
      exact hr a δ hδ ((min_le_left _ _).trans hle)

end Local

end Langlands.Geometry.Building
