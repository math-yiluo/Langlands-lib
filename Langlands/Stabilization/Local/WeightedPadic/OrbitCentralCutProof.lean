import Langlands.Stabilization.Local.WeightedPadic.OrbitCentralCut
import Langlands.Stabilization.Local.WeightedPadic.OrbitSectionPairingProof
import Langlands.Stabilization.Local.WeightedPadic.OrbitHeightSupportProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSplitCenterCompactRemainder
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SchwartzCharacterSymmetry
import Langlands.Representation.Plancherel.SplitComponentLatticeBridge
import Langlands.Representation.Plancherel.RationalNormKernelCentralCover
import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.GroupScheme.CorepresentedComultiplication
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof
import Langlands.Representation.Plancherel.RationalTwistStabilizer
import Langlands.Endoscopy.SimultaneousTransfer.RegularOrbit

/-! # Moving central directions in ordinary character integrals -/
noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

open HarishChandraSchwartz HarishChandraSchwartz.RationalSemistandard
open HarishChandraSchwartz.RationalSourceFourierData
attribute [local instance] dim_nonempty centerTorus_affine centerNormal rangeNormal
  quotientMeasurable quotientBorel quotientHaar_haar quotientHaar_inv

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (X : SourceSpace F)

open Plancherel RenardCartan Langlands.AlgebraicGeometry.PointTopology
open scoped Pointwise

namespace OrbitCut

/-- The full center is compact modulo a twist-stable central subgroup on
which the rational valuation is injective. -/
private theorem central_lattice :
    ∃ (A : Subgroup (rationalPoints X.G)) (D : Set (rationalPoints X.G)),
      A ≤ Subgroup.center _ ∧ (∀ a ∈ A, rationalPoints.mapEquiv X.α a ∈ A) ∧
      Set.InjOn (rationalValuationImageProjection X.G) (A : Set (rationalPoints X.G)) ∧
      IsCompact D ∧ (Subgroup.center (rationalPoints X.G) : Set _) ⊆ D * (A : Set _) := by
  obtain ⟨T, i, hi⟩ := exists_isSplitComponent X.G
  have hi' : IsCentralSplitTorus (i ≫ X.α.hom) :=
    ⟨hi.1.1.comp (IsClosedSubgroup.of_iso X.α), hi.1.2.comp_iso X.α⟩
  obtain ⟨φ, hφ⟩ := hi.exists_comp_eq (finiteType_coordinateAlgebra X.G) hi'
  let A := C0 T i
  have hA : A ≤ Subgroup.center _ := by
    intro a ha
    obtain ⟨c, rfl⟩ := (mem_C0 T i a).mp ha
    exact hi.1.2.range_le_center ⟨_, rfl⟩
  have hstable (a) (ha : a ∈ A) : rationalPoints.mapEquiv X.α a ∈ A := by
    obtain ⟨c, rfl⟩ := (mem_C0 T i a).mp ha
    let Φ : T ⟶ T := Additive.ofMul φ
    apply (mem_C0 T i _).mpr
    refine ⟨c ≫ Φ, ?_⟩
    rw [← uniformizerSection_naturality]
    change rationalPoints.map i (rationalPoints.map φ _) = rationalPoints.map X.α.hom _
    have he (x : rationalPoints T.toGrp) : rationalPoints.map i (rationalPoints.map φ x) =
        rationalPoints.map X.α.hom (rationalPoints.map i x) := by
      simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using
        congrArg (fun j => rationalPoints.map j x) hφ
    exact he _
  have hv := bijOn_C0_splitValuationImage i hi.1.1.1 (hi.finiteIndex_range_characterRestrict X.D.reductive)
  let B := rationalCommonNormKernel X.G ⊓ Subgroup.center (rationalPoints X.G)
  obtain ⟨R, hR, _, cover⟩ := exists_isCompact_rationalSplitCenter_remainder X.D.reductive i hi
  refine ⟨A, R * (B : Set _), hA, hstable, hv.2.1,
    hR.mul (isCompact_rationalCommonNormKernel_inf_center X.G X.D.reductive), ?_⟩
  intro z hz
  obtain ⟨r, hr, _, ⟨t, rfl⟩, rfl⟩ := cover z hz
  obtain ⟨c, hc⟩ := exists_rationalCharacterValuation_map_eq i hi.1.1.1 t
  let a := rationalPoints.map i (uniformizerSection T (Multiplicative.ofAdd c))
  have ha : a ∈ A := (mem_C0 T i _).mpr ⟨c, rfl⟩
  have hb : rationalPoints.map i t * a⁻¹ ∈ B := by
    refine ⟨?_, (Subgroup.center _).mul_mem (hi.1.2.range_le_center ⟨t, rfl⟩)
      ((Subgroup.center _).inv_mem (hA ha))⟩
    rw [← rationalCharacterValuation_ker]
    change rationalCharacterValuation X.G (rationalPoints.map i t * a⁻¹) = 1
    rw [map_mul, map_inv]
    exact mul_inv_eq_one.mpr hc.symm
  exact ⟨r * (rationalPoints.map i t * a⁻¹), ⟨r, hr, _, hb, rfl⟩, a, ha,
    by simp only [mul_assoc, inv_mul_cancel, mul_one]⟩

/-- Change of valuation under twisted conjugation by `g`. -/
private def shift : rationalPoints X.G →* rationalDiscreteValuationImage X.G where
  toFun g := rationalValuationImageProjection X.G (g⁻¹ * rationalPoints.mapEquiv X.α g)
  map_one' := by simp
  map_mul' g h := by simp only [mul_inv_rev, map_mul]; ac_rfl

private theorem continuous_shift : Continuous (shift X) :=
  (continuous_rationalValuationImageProjection X.G).comp
    (continuous_id.inv.mul (continuous_rationalPointMap F X.α.hom.hom.hom))

/-- Within the cutoff region, finitely many shifts suffice to bound the
classes modulo the fixed center by a compact set. -/
private theorem class_cover (K : Set (rationalPoints X.G)) (hK : IsCompact K)
    (E : Finset (rationalDiscreteValuationImage X.G)) :
    ∃ C : Set (rationalPoints X.G ⧸ fixedCenter X), IsCompact C ∧
      ∀ q ∈ centralRegion X K, shift X q.out ∈ E → q ∈ C := by
  obtain ⟨A, D, hc, hs, hi, hD, hcover⟩ := central_lattice X
  let R := K * D
  have hR := hK.mul hD
  let L := (shift X '' R)⁻¹ * (E : Set _)
  have hL : L.Finite := ((hR.image (continuous_shift X)).finite_of_discrete).inv.mul E.finite_toSet
  let r := QuotientGroup.mk (s := fixedCenter X)
  have he (a b) (ha : a ∈ A) (hb : b ∈ A) (hab : shift X a = shift X b) : r a = r b := by
    have hm := A.mul_mem (A.inv_mem ha) hb
    have hz : shift X (a⁻¹ * b) = 1 := by rw [map_mul, map_inv, hab, inv_mul_cancel]
    have hf : (a⁻¹ * b)⁻¹ * rationalPoints.mapEquiv X.α (a⁻¹ * b) = 1 := by
      apply hi (A.mul_mem (A.inv_mem hm) (hs _ hm)) A.one_mem
      rw [map_one]
      exact hz
    apply QuotientGroup.eq.mpr
    refine ⟨hc hm, ?_⟩
    change (a⁻¹ * b)⁻¹ * 1 * rationalPoints.mapEquiv X.α (a⁻¹ * b) = 1
    rwa [mul_one]
  let lift := fun t => if h : ∃ a ∈ A, shift X a = t then h.choose else 1
  let C := (fun x : rationalPoints X.G × rationalPoints X.G => r (x.1 * x.2)) ''
    (R ×ˢ (lift '' L))
  refine ⟨C, (hR.prod (hL.image lift).isCompact).image
    (QuotientGroup.continuous_mk.comp (continuous_fst.mul continuous_snd)), ?_⟩
  intro q hq hE
  obtain ⟨k, hk, hke⟩ := hq
  obtain ⟨d, hd, a, ha, hda⟩ := hcover (QuotientGroup.eq.mp hke)
  change d * a = k⁻¹ * q.out at hda
  have hqa : k * d * a = q.out := by rw [mul_assoc, hda, mul_inv_cancel_left]
  have hRk : k * d ∈ R := ⟨k, hk, d, hd, rfl⟩
  have hLa : shift X a ∈ L := by
    refine ⟨(shift X (k * d))⁻¹, Set.inv_mem_inv.mpr ⟨_, hRk, rfl⟩, shift X q.out, hE, ?_⟩
    change (shift X (k * d))⁻¹ * shift X q.out = shift X a
    rw [← hqa, map_mul (shift X) (k * d) a, inv_mul_cancel_left]
  have hl : r (lift (shift X a)) = r a := by
    have hx : ∃ b ∈ A, shift X b = shift X a := ⟨_, ha, rfl⟩
    dsimp only [lift]
    rw [dite_eq_left hx]
    exact he _ _ hx.choose_spec.1 ha hx.choose_spec.2
  refine ⟨(k * d, lift (shift X a)), ⟨hRk, _, hLa, rfl⟩, ?_⟩
  have hrel : (lift (shift X a))⁻¹ * a ∈ fixedCenter X := QuotientGroup.eq.mp hl
  change r (k * d * lift (shift X a)) = q
  apply Eq.trans _ (show r q.out = q from Quotient.out_eq _)
  apply QuotientGroup.eq.mpr
  rw [← hqa, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  exact hrel

private theorem proj_mk (g : rationalPoints X.G) :
    QuotientGroup.mk (s := Subgroup.center _)
      (QuotientGroup.mk (s := fixedCenter X) g).out = QuotientGroup.mk g := by
  apply QuotientGroup.eq.mpr
  have h := QuotientGroup.eq.mp (show QuotientGroup.mk (s := fixedCenter X)
    (QuotientGroup.mk (s := fixedCenter X) g).out = QuotientGroup.mk g from Quotient.out_eq _)
  exact h.1

private theorem closed_region (K : Set (rationalPoints X.G)) (hK : IsCompact K) :
    IsClosed (centralRegion X K) := by
  have : IsClosed (Subgroup.center (rationalPoints X.G) : Set (rationalPoints X.G)) := by
    change IsClosed (Set.center (rationalPoints X.G))
    rw [← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have hp : Continuous (fun q : rationalPoints X.G ⧸ fixedCenter X =>
      QuotientGroup.mk (s := Subgroup.center _) q.out) := by
    apply QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr
    exact QuotientGroup.continuous_mk.congr (fun g => (proj_mk X g).symm)
  exact (hK.image QuotientGroup.continuous_mk).isClosed.preimage hp

private lemma center_closed {G : Type} [Group G] [TopologicalSpace G]
    [T2Space G] [IsTopologicalGroup G] (B : Endoscopy.TwistedSpace G G) (hB : B.IsTopological) :
    IsClosed (↑(Subgroup.center G ⊓ B.centralizer 1) : Set G) := by
  have hZ : IsClosed (Subgroup.center G : Set G) := by
    change IsClosed (Set.center G)
    rw [← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have hc := Endoscopy.SimultaneousTransfer.TwistedSpace.continuous_conj B hB
  have hconj : Continuous fun g : G => B.conj g 1 :=
    hc.comp (continuous_id.prodMk (continuous_const (y := (1 : G))))
  have hfix : IsClosed {g : G | B.conj g 1 = 1} := isClosed_eq hconj continuous_const
  exact hZ.inter hfix

open Aubert.General Langlands.AlgebraicGeometry.PointTopology in
private lemma center_measure : Nonempty (OrbitMeasure X.D.dg (fixedCenter X)) := by
  have hC : IsClosed (fixedCenter X : Set (rationalPoints X.G)) :=
    center_closed _ (rationalTwist_isTopological X.α)
  let := X.D.reductive.smooth
  let : NonarchimedeanGroup (rationalPoints X.G) := Plancherel.rationalPoints_nonarchimedeanGroup X.G
  have : X.D.dg.IsMulRightInvariant :=
    HarishChandraSchwartz.isMulRightInvariant_of_modularCharacter_eq_one _
      (RationalPointFamily.rationalReductiveUnimodularity F X.G X.D.reductive standardCocharacter)
  have : LocallyCompactSpace (fixedCenter X) := hC.locallyCompactSpace
  have : (Measure.haar (G := fixedCenter X)).IsMulRightInvariant := by
    constructor
    intro g
    have hcomm : (fun x : fixedCenter X => x * g) = (g * ·) :=
      funext fun x => Subtype.ext (Subgroup.mem_center_iff.mp g.property.1 x.val)
    rw [hcomm, map_mul_left_eq_self]
  obtain ⟨ν, hν⟩ := compatibleMeasureExists (fixedCenter X) hC X.D.dg Measure.haar
  exact ⟨{ closed := hC, dh := Measure.haar, ν := ν, compat := hν }⟩

private theorem compact_fiber (Z : Subgroup (rationalPoints X.G)) :
    CompactSpace (LeftQuotient (Z.subgroupOf Z)) := by
  rw [Subgroup.subgroupOf_self]
  let : Subsingleton (LeftQuotient (⊤ : Subgroup Z)) := ⟨by
    intro a b
    induction a, b using Quotient.inductionOn₂ with
    | h x y => exact Quotient.sound (QuotientGroup.rightRel_apply.mpr (Subgroup.mem_top _))⟩
  infer_instance

private theorem sequence :
    ∃ K : ℤ → Set (rationalPoints X.G), (∀ x, IsCompact (K x)) ∧
      ∀ (x : ℤ) (C : Set (LeftQuotient (fixedCenter X))), IsCompact C →
        ∀ᶠ n : ℕ in atTop, ∀ q ∈ C, centralCut X (K (x + n • (1 : ℤ)))
          (Induction.quotientInversion (fixedCenter X) q) = 1 := by
  let S := CompactExhaustion.choice (rationalPoints X.G)
  let r := QuotientGroup.mk (s := fixedCenter X)
  let e := Induction.quotientInversion (fixedCenter X)
  let U := fun n => r '' interior (S n)
  have ho : ∀ n, IsOpen (U n) := fun n => QuotientGroup.isOpenQuotientMap_mk.isOpenMap _ isOpen_interior
  refine ⟨fun x => S x.toNat, fun x => S.isCompact _, fun x C hC => ?_⟩
  have hcov : e '' C ⊆ ⋃ n, U n := by
    intro q _
    obtain ⟨n, hn⟩ := S.exists_superset_of_isCompact (isCompact_singleton (x := q.out))
    exact Set.mem_iUnion.mpr ⟨n+1, q.out, S.subset_interior_succ n (hn (Set.mem_singleton _)),
      Quotient.out_eq _⟩
  obtain ⟨I, hI⟩ := (hC.image e.continuous).elim_finite_subcover U ho hcov
  filter_upwards [eventually_ge_atTop (I.sup id + (-x).toNat)] with n hn
  intro q hq
  obtain ⟨j, hj, g, hg, he⟩ := Set.mem_iUnion₂.mp (hI ⟨q, hq, rfl⟩)
  have hj' : j ≤ I.sup id := Finset.le_sup (f := id) hj
  have hle : j ≤ (x + n • (1 : ℤ)).toNat := by simp only [nsmul_eq_mul, mul_one]; omega
  unfold centralCut
  apply Set.indicator_of_mem
  change e q ∈ centralRegion X _
  rw [← he]
  exact ⟨g, S.subset hle (interior_subset hg), (proj_mk X g).symm⟩

end OrbitCut

/-- Truncation modulo the full center gives uniform compact support and
integrability on the quotient by the fixed center. -/
theorem orbitCentralCut : OrbitCentralCut := by
  intro F _ _ _ _ _ X hX
  obtain ⟨m⟩ := OrbitCut.center_measure X
  refine ⟨m, OrbitCut.compact_fiber _ _, ?_, OrbitCut.sequence X⟩
  let : MeasurableSpace (rationalPoints X.G ⧸ fixedCenter X) := borel _
  let : BorelSpace (rationalPoints X.G ⧸ fixedCenter X) := ⟨rfl⟩
  let : IsClosed (fixedCenter X : Set (rationalPoints X.G)) := m.closed
  let : m.ν.Regular := m.compat.regular
  let e := Induction.quotientInversion (fixedCenter X)
  have : IsFiniteMeasureOnCompacts (m.ν.map e) := by
    constructor
    intro K hK
    rw [Measure.map_apply e.continuous.measurable hK.measurableSet]
    exact (e.isCompact_preimage.mpr hK).measure_lt_top
  intro K hK h f
  obtain ⟨E, hE⟩ := (orbitHeightSupport X).2 h f
  obtain ⟨C, hC, hcover⟩ := OrbitCut.class_cover X K hK E
  refine ⟨C, hC, fun s t => ?_⟩
  let H := fun q : rationalPoints X.G ⧸ fixedCenter X => ∫ y, star (f y) *
    ((X.D.ω q.out : ℂ) * orbitCharacter X s t h ((rationalTwist X.α).conj q.out y)) ∂X.D.dg
  have hsupp : Function.support (fun q => centralCut X K q * H q) ⊆ C := by
    intro q hq
    by_cases hr : q ∈ centralRegion X K
    · apply hcover q hr
      by_contra hz
      exact hq (by simp only [show H q = 0 from hE s t q.out hz, mul_zero])
    · exact (hq (by simp [centralCut, hr])).elim
  refine ⟨hsupp, ?_⟩
  obtain ⟨heq, hcont, _⟩ := orbitSectionPairing X hX s t h f
  have hc : Continuous H := hcont.congr (fun q => (heq q.out).symm)
  have hi : IntegrableOn H C (m.ν.map e) := hc.continuousOn.integrableOn_compact hC
  have hind : (fun q => centralCut X K q * H q) = (centralRegion X K ∩ C).indicator H := by
    funext q
    by_cases hq : q ∈ C
    · by_cases hr : q ∈ centralRegion X K <;> simp [hq, hr, centralCut]
    · rw [Set.indicator_of_notMem (fun hk => hq hk.2)]
      exact not_ne_iff.mp fun hn => hq (hsupp hn)
  change Integrable (fun q => centralCut X K q * H q) (m.ν.map e)
  rw [hind]
  exact (hi.mono_set Set.inter_subset_right).integrable_indicator
    ((OrbitCut.closed_region X K hK).measurableSet.inter hC.measurableSet)

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
