import Langlands.Endoscopy.Weighted.FacetComparison
import Langlands.Endoscopy.Weighted.LocalLieFamily
import Langlands.TraceFormula.CompactOpenOrbitalIntegral
import Langlands.Analysis.Local.CompactOpenIndexHaarProof
import Langlands.AlgebraicGeometry.PointTopology.RationalPointHaarProof

/-! # Weighted counts of integral double cosets -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open MeasureTheory QuotientIntegration ActionOrbital MulAction TopologicalSpace
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace LieSumData

section Quotient

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Subgroup G) (K : OpenSubgroup G)
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]

/-- Integrate a nonnegative right invariant weight over the quotient by summing
over double cosets. The conversion to real numbers is after the sum. -/
theorem integral_doubleCosets [SeparableSpace G] (ν : Measure (LeftQuotient H))
    (f : LeftQuotient H → ℝ) (hf : ∀ q, 0 ≤ f q)
    (hk : ∀ g k : G, k ∈ K → f (leftQuotientMap H (g * k)) = f (leftQuotientMap H g)) :
    (∫ q, f q ∂ν) =
      (∑' d : DoubleCoset.Quotient (H : Set G) (K : Set G),
        ENNReal.ofReal (f (leftQuotientMap H d.out)) * ν (compactOpenDoubleCoset H K d)).toReal := by
  let : Countable (DoubleCoset.Quotient (H : Set G) (K : Set G)) :=
    countable_compactOpenDoubleCosets H K
  have hcell (d : DoubleCoset.Quotient (H : Set G) (K : Set G)) :
      ∀ q ∈ compactOpenDoubleCoset H K d, f q = f (leftQuotientMap H d.out) := by
    intro q hq
    rw [← DoubleCoset.out_eq' d, compactOpenDoubleCoset_mk] at hq
    obtain ⟨k, h, rfl⟩ := hq
    exact hk _ k h
  have cover : (⋃ d, compactOpenDoubleCoset H K d) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    induction q using Quotient.inductionOn with
    | h g =>
      exact Set.mem_iUnion.mpr ⟨_, (leftQuotientMap_mem_compactOpenDoubleCoset H K g _).mpr rfl⟩
  have lc : IsLocallyConstant f := by
    intro s
    refine isOpen_iff_forall_mem_open.mpr ?_
    intro q hq
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp (cover.symm ▸ Set.mem_univ q :
      q ∈ ⋃ d, compactOpenDoubleCoset H K d)
    refine ⟨_, ?_, isOpen_compactOpenDoubleCoset H K d, hd⟩
    intro x hx
    change f x ∈ s
    rw [(hcell d x hx).trans (hcell d q hd).symm]
    exact hq
  have hm := fun d => (isOpen_compactOpenDoubleCoset H K d).measurableSet
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf)
    lc.continuous.aestronglyMeasurable]
  congr 1
  have hsum := lintegral_iUnion (μ := ν) hm (pairwiseDisjoint_compactOpenDoubleCoset H K)
    (fun q => ENNReal.ofReal (f q))
  rw [cover, Measure.restrict_univ] at hsum
  refine hsum.trans (tsum_congr fun d => ?_)
  rw [← setLIntegral_const]
  exact setLIntegral_congr_fun (hm d) fun q hq => congrArg _ (hcell d q hq)

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The mass of a double coset in the quotient with both compact masses one. -/
theorem mass_eq_index (hc : IsClosed (H : Set G)) (hK : IsCompact (K : Set G))
    (dg : Measure G) [dg.IsHaarMeasure] (dt : Measure H) [dt.IsHaarMeasure]
    [dt.IsMulRightInvariant] (ν : Measure (LeftQuotient H)) (hν : IsCompatible H dg dt ν)
    (hkg : dg (K : Set G) = 1)
    (T : Subgroup H) (ht : IsCompact (T : Set H))
    (hmax : ∀ J : Subgroup H, IsCompact (J : Set H) → J ≤ T)
    (htm : dt (T : Set H) = 1) (g : G) :
    ν (compactOpenDoubleCoset H K (DoubleCoset.mk H K.toSubgroup g)) =
      ((cosetStabilizer G H K.toSubgroup g).relIndex T : ℝ≥0∞) := by
  let J := cosetStabilizer G H K.toSubgroup g
  have e : (J : Set H) = {h : H | g⁻¹ * (h : G) * g ∈ K} := by
    ext a
    change g⁻¹ * a.val * (g⁻¹)⁻¹ ∈ K ↔ _
    rw [inv_inv]
    rfl
  have ho : IsOpen (J : Set H) := by
    rw [e]
    exact K.isOpen.preimage (show Continuous (fun a : H => g⁻¹ * a.val * g) by fun_prop)
  have hj : J ≤ T := hmax J (by
    rw [e]
    exact hc.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((Homeomorph.mulLeft g⁻¹).isCompact_preimage.mpr
        ((Homeomorph.mulRight g).isCompact_preimage.mpr hK)))
  have hm := Langlands.Haar.relIndex_mul_measure dt T J ht (Subgroup.isOpen_mono hj ho) ho hj
  rw [htm] at hm
  let : LocallyCompactSpace H := hc.locallyCompactSpace
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology _
  have : SigmaCompactSpace H := inferInstance
  have : PseudoMetrizableSpace H := inferInstance
  have : dt.Regular := inferInstance
  rw [IsCompatible.measure_compactOpenDoubleCoset H dg dt hc K hK ν hν, hkg,
    ← e, one_div]
  exact (ENNReal.eq_inv_of_mul_eq_one_left hm).symm

end Quotient

variable {F : Type*} [Field F] (D : LieSumData F) (c : D.C)

/-- Real height weight on the support of the unit. -/
def weightedUnit (q : LeftQuotient (stabilizer D.G (D.point c))) : ℝ :=
  arthurWeight D.μ (D.Y c q) *
    orbitFunction D.G (D.point c) (D.U.indicator fun _ => (1 : ℝ)) q

theorem weightedUnit_nonneg (q : LeftQuotient (stabilizer D.G (D.point c))) :
    0 ≤ D.weightedUnit c q := by
  refine mul_nonneg measureReal_nonneg ?_
  induction q using Quotient.inductionOn with
  | h g => exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- Sum over integral double cosets with multiplicity the index in the
largest compact subgroup `T` of the stabilizer. -/
def weightedCount (K : OpenSubgroup D.G) (T : Subgroup (stabilizer D.G (D.point c))) : ℝ≥0∞ :=
  let H := stabilizer D.G (D.point c)
  ∑' d : DoubleCoset.Quotient (H : Set D.G) (K : Set D.G),
    ENNReal.ofReal (D.weightedUnit c (leftQuotientMap H d.out)) *
      ((cosetStabilizer D.G H K.toSubgroup d.out).relIndex T : ℝ≥0∞)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem unitTerm_eq_count [T2Space D.G] [SecondCountableTopology D.G]
    (m : D.Measures) (K : OpenSubgroup D.G) (hK : IsCompact (K : Set D.G))
    (hkg : D.dg (K : Set D.G) = 1)
    (T : Subgroup (stabilizer D.G (D.point c)))
    (ht : IsCompact (T : Set (stabilizer D.G (D.point c))))
    (hmax : ∀ J : Subgroup (stabilizer D.G (D.point c)),
      IsCompact (J : Set (stabilizer D.G (D.point c))) → J ≤ T)
    (htm : m.dt c (T : Set (stabilizer D.G (D.point c))) = 1)
    (hk : ∀ g k : D.G, k ∈ K → D.weightedUnit c (Quotient.mk _ (g * k)) =
      D.weightedUnit c (Quotient.mk _ g)) :
    D.unitTerm m c = (lieDiscriminantFactor F (D.point c) : ℂ) *
      ((D.weightedCount c K T).toReal : ℂ) := by
  have hfun :
      arthurIntegrand D.μ (D.Y c) (orbitFunction D.G (D.point c) (unitTest D.U)) =
      fun q => (D.weightedUnit c q : ℂ) := by
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      change _ * D.U.indicator (fun _ => (1 : ℂ)) (g⁻¹ • D.point c) =
        ((arthurWeight D.μ (D.Y c (Quotient.mk _ g)) *
          D.U.indicator (fun _ => (1 : ℝ)) (g⁻¹ • D.point c) : ℝ) : ℂ)
      by_cases h : g⁻¹ • D.point c ∈ D.U
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
  unfold unitTerm weightedLieIntegral arthurIntegral
  rw [hfun, integral_complex_ofReal, integral_doubleCosets _ K (m.ν c)
    (D.weightedUnit c) (D.weightedUnit_nonneg c) hk]
  congr 3
  refine tsum_congr fun d => congrArg _ ?_
  have hd := mass_eq_index _ K (D.closed c) hK D.dg (m.dt c) (m.ν c) (m.compatible c)
    hkg T ht hmax htm d.out
  rwa [DoubleCoset.out_eq'] at hd

end LieSumData

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj Pointwise RationalLie

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem LocalParabolic.height_mul_integral
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {B : IntegralModel ↥𝒪[F] F G} {i : M ⟶ G}
    (P : LocalParabolic B i) (g k : rationalPoints G) (hk : k ∈ B.integralPoints) :
    P.height (g * k) = P.height g := by
  obtain ⟨_, ⟨b, rfl⟩, a, ha, rfl⟩ := Set.eq_univ_iff_forall.mp P.covering g
  rw [P.height_eq _ b (by rw [mul_assoc, inv_mul_cancel_left]; exact B.integralPoints.mul_mem ha hk),
    P.height_eq _ b (by rwa [inv_mul_cancel_left])]

namespace LocalLieFamily

variable {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
  (U : LocalLieFamily C e) (b : RegularParameter π ρ S) (c : (U.family.data b).C)

theorem weightedUnit_mul_integral (g k : rationalPoints C.G) (hk : k ∈ C.B.integralPoints) :
    (U.family.data b).weightedUnit c (Quotient.mk _ (g * k)) =
      (U.family.data b).weightedUnit c (Quotient.mk _ g) := by
  unfold LieSumData.weightedUnit
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [U.weight b c, U.weight b c]
    simp only [LocalParabolic.height_mul_integral _ g k hk]
  · let x : RationalLie.Space C.G := (U.family.data b).point c
    change (RationalLie.lattice C.B).indicator (fun _ => (1 : ℝ)) ((g * k)⁻¹ • x) =
      (RationalLie.lattice C.B).indicator (fun _ => (1 : ℝ)) (g⁻¹ • x)
    classical
    rw [mul_inv_rev, mul_smul, Set.indicator_apply, Set.indicator_apply,
      RationalLie.smul_mem_lattice C.B (C.B.integralPoints.inv_mem hk)]

/-- The geometric count for a normalized ordinary class. The centralizer
measure supplies its largest compact subgroup, but no measure occurs in the
summands except the Euclidean measure defining the weight. -/
def count (hs : U.Standard) : ℝ≥0∞ :=
  (U.family.data b).weightedCount c
    ⟨C.B.integralPoints, C.B.isOpen_integralPoints_localField⟩ (hs b c).choose

theorem unitTerm_eq_count (hs : U.Standard) :
    (U.family.data b).unitTerm (U.family.measures b) c =
      (lieDiscriminantFactor F ((U.family.data b).point c) : ℂ) *
        ((U.count b c hs).toReal : ℂ) := by
  have : T2Space (U.family.data b).G := rationalPoint_t2Space F C.G
  have : SecondCountableTopology (U.family.data b).G := rationalPoint_secondCountableTopology F C.G
  obtain ⟨ht, hmax, htm⟩ := (hs b c).choose_spec
  exact (U.family.data b).unitTerm_eq_count c (U.family.measures b)
    ⟨C.B.integralPoints, C.B.isOpen_integralPoints_localField⟩
    C.B.isCompact_integralPoints_localField (RationalLie.groupHaar_self C.B)
    (hs b c).choose ht hmax htm (U.weightedUnit_mul_integral b c)

end LocalLieFamily
end Langlands.Endoscopy.Weighted
