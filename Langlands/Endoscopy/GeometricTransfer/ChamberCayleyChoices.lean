import Langlands.Endoscopy.GeometricTransfer.ChamberCayleyImaginary
import Langlands.HarmonicAnalysis.HaarLine.Quotient
import Langlands.Representation.RealReductive.InvariantIntegralPositiveSystemTransfer

/-! # Changing the normalizations in a measured Cartan chart -/

noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.Cayley.Source
open ArchOrbital.Chamber Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] haar haarH right
universe u v w p q
variable {A : ArchOrbital.{u,v,w}} {D : Type} {charts : D → A.Chamber}
  {B : EllipticFamily charts}
  {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type q} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H : LieSubalgebra ℝ R.lieAlgebra}
  {P Q : Finset (H →ₗ[ℝ] ℂ)} (T : Source R H P) (S : Source R H Q)

def quotientRatio : ℂ := (haarScalarFactor S.μ T.μ : ℂ) / haarScalarFactor S.h T.h

theorem quotientRatio_ne : T.quotientRatio S ≠ 0 := by
  apply div_ne_zero
  · exact_mod_cast (haarScalarFactor_pos_of_isHaarMeasure S.μ T.μ).ne'
  · exact_mod_cast (haarScalarFactor_pos_of_isHaarMeasure S.h T.h).ne'

theorem change_measure (f : R.zeroGroup → ℂ) (x : R.rhoCover H P) :
    R.invariantIntegral H P S.ν f x = T.quotientRatio S * R.invariantIntegral H P T.ν f x := by
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  have : LocallyCompactSpace (R.cartanSubgroup H) := (R.isClosed_cartanSubgroup H).locallyCompactSpace
  unfold invariantIntegral cartanOrbitalIntegral quotientRatio
  rw [IsCompatible.integral_haar_change (R.isClosed_cartanSubgroup H) T.compatible S.compatible,
    mul_left_comm]

/-- Transfer back to the first positive system before comparing the two lifts. -/
def lift : R.rhoCover H P :=
  rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan T.cartan) S.pos T.pos S.x

def liftRatio : ℂ := ((T.lift S).val.2 : ℂ) / (T.x.val.2 : ℂ)

theorem liftRatio_ne : T.liftRatio S ≠ 0 := div_ne_zero (Units.ne_zero _) (Units.ne_zero _)

theorem change_lift (hx : S.x.val.1.val = T.x.val.1.val) (f : R.zeroGroup → ℂ)
    (z : R.rhoCover H P) :
    R.invariantIntegral H P T.ν f (T.lift S * z) =
      T.liftRatio S * R.invariantIntegral H P T.ν f (T.x * z) := by
  have he : ((T.lift S * z).val.1) = (T.x * z).val.1 :=
    congrArg (fun y : R.cartanSubgroup H => y * z.val.1) (Subtype.ext hx)
  have hz : ((T.lift S * z).val.2 : ℂ) = T.liftRatio S * ((T.x * z).val.2 : ℂ) := by
    change ((T.lift S).val.2 : ℂ) * (z.val.2 : ℂ) = T.liftRatio S * ((T.x.val.2 : ℂ) * (z.val.2 : ℂ))
    rw [liftRatio, ← mul_assoc, div_mul_cancel₀ _ (Units.ne_zero _)]
  unfold invariantIntegral weylDenominator
  rw [he, hz, mul_assoc (T.liftRatio S), mul_left_comm _ (T.liftRatio S), mul_assoc]

def signRatio (_T : Source R H P) (S : Source R H Q) : ℂ :=
  R.imaginarySignature H P Q * R.realComplexSign H P Q S.x.val.1

theorem signRatio_ne : T.signRatio S ≠ 0 := by
  intro h
  have he : ‖T.signRatio S‖ = 1 := norm_imaginarySignature_mul_realComplexSign T.cartan P Q _
  rw [h, norm_zero] at he
  exact zero_ne_one he

def ratio : ℂ := T.signRatio S * (T.quotientRatio S * T.liftRatio S)

theorem ratio_ne : T.ratio S ≠ 0 :=
  mul_ne_zero (T.signRatio_ne S) (mul_ne_zero (T.quotientRatio_ne S) (T.liftRatio_ne S))

set_option maxHeartbeats 1200000

/-- The scalar is the same for all displacements, tests, and sectors. -/
theorem change_value (hx : S.x.val.1.val = T.x.val.1.val) (f : R.zeroGroup → ℂ)
    (z : R.cartanZeroLieAlgebra H) :
    R.invariantIntegral H Q S.ν f (S.x * R.rhoCoverExp S.connected S.cartan S.pos z) =
      T.ratio S * R.invariantIntegral H P T.ν f (T.x * R.rhoCoverExp T.connected T.cartan T.pos z) := by
  rw [invariantIntegral_eq_mul_rhoCoverTransfer T.cartan T.pos S.pos,
    rhoCoverExtend_rhoCoverTransfer T.cartan T.pos S.pos,
    rhoCoverTransferMap_mul_rhoCoverExp S.connected S.cartan T.pos S.pos]
  have he : R.imaginarySignature H P Q * R.realComplexSign H P Q
      (S.x * R.rhoCoverExp S.connected S.cartan S.pos z).val.1 = T.signRatio S :=
    signFactor_mul_cartanZeroExpToSubgroup S.connected S.cartan P Q S.x.val.1 z
  rw [he, T.change_measure S]
  change T.signRatio S * (T.quotientRatio S * R.invariantIntegral H P T.ν f
    (T.lift S * R.rhoCoverExp T.connected T.cartan T.pos z)) = _
  rw [T.change_lift S hx, ratio, mul_assoc, mul_assoc]

theorem change_regular (hx : S.x.val.1.val = T.x.val.1.val) (z : R.cartanZeroLieAlgebra H)
    (hz : S.x * R.rhoCoverExp S.connected S.cartan S.pos z ∈ R.rhoCoverRegularSet H Q) :
    T.x * R.rhoCoverExp T.connected T.cartan T.pos z ∈ R.rhoCoverRegularSet H P := by
  have he : (T.x * R.rhoCoverExp T.connected T.cartan T.pos z).val.1 =
      (S.x * R.rhoCoverExp S.connected S.cartan S.pos z).val.1 :=
    congrArg (fun y : R.cartanSubgroup H => y * R.cartanZeroExpToSubgroup T.connected T.cartan.1 z)
      (Subtype.ext hx.symm)
  intro α ha
  rw [he]
  exact rhoCoverTransferMap_mem_rhoCoverRegularSet T.cartan T.pos S.pos hz α ha

theorem change_form (hx : S.x.val.1.val = T.x.val.1.val) (i : T.ImaginaryIndex) :
    ∃ j : S.ImaginaryIndex, T.imaginaryForm i = S.imaginaryForm j ∨
      T.imaginaryForm i = -S.imaginaryForm j := by
  have he := T.singular i
  rw [← show S.x.val.1 = T.x.val.1 from Subtype.ext hx] at he
  rcases (S.pos.1 _).mp i.property.1 with h | h
  · obtain ⟨j, hj⟩ := S.exists_index h he
    refine ⟨⟨j, hj.symm ▸ i.property⟩, Or.inl ?_⟩
    simp only [imaginaryForm, hj]
  · have hn : (R.cartanRootCharacter H (-(T.root i)) S.x.val.1 : ℂ) = 1 := by
      rw [cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan T.cartan),
        Units.val_inv_eq_inv_val, he, inv_one]
    obtain ⟨j, hj⟩ := S.exists_index h hn
    refine ⟨⟨j, hj.symm ▸ IsImaginaryCartanRoot.neg T.pos i.property⟩, Or.inr ?_⟩
    ext z
    change (T.root i (R.cartanZeroToCartan H z)).im = -(S.root j (R.cartanZeroToCartan H z)).im
    simp [hj]

theorem change_sector (hx : S.x.val.1.val = T.x.val.1.val)
    {c : Set S.imaginaryWalls.I} (hc : (S.imaginaryWalls.sector c).Nonempty) :
    ∃ e, (T.imaginaryWalls.sector e).Nonempty ∧
      S.imaginaryWalls.sector c ⊆ T.imaginaryWalls.sector e := by
  obtain ⟨z, hz⟩ := hc
  have hs : S.imaginaryWalls.sector c ⊆ T.imaginaryWalls.sector (T.imaginaryWalls.sign z) := by
    intro y hy
    have hr : ∀ i : T.ImaginaryIndex, T.imaginaryForm i y ≠ 0 ∧
        (0 < T.imaginaryForm i y ↔ 0 < T.imaginaryForm i z) := by
      intro i
      obtain ⟨j, hj⟩ := T.change_form S hx i
      have h : 0 < S.imaginaryForm j y ↔ 0 < S.imaginaryForm j z :=
        Set.ext_iff.mp (hy.2.trans hz.2.symm) j
      have hn : S.imaginaryForm j y ≠ 0 := hy.1 j
      have hm : S.imaginaryForm j z ≠ 0 := hz.1 j
      rcases hj with hj | hj
      · rw [hj]
        exact ⟨hn, h⟩
      · simp only [hj, _root_.neg_apply, neg_ne_zero, Left.neg_pos_iff]
        exact ⟨hn, by grind⟩
    exact ⟨fun i => (hr i).1, Set.ext fun i => (hr i).2⟩
  exact ⟨_, ⟨z, hs hz⟩, hs⟩

theorem change_charted (hx : S.x.val.1.val = T.x.val.1.val) {φ : A.Q → R.zeroGroup → ℂ}
    (h : T.Charted B φ) : S.Charted B φ := by
  intro c hc
  obtain ⟨e, he, hs⟩ := T.change_sector S hx hc
  obtain ⟨d, hd, N, hN⟩ := h e he
  refine ⟨d, hd, N, fun x => ?_⟩
  obtain ⟨a, ha⟩ := hN x
  refine ⟨T.ratio S * a, ?_⟩
  filter_upwards [ha] with z hz
  intro y hreg hc'
  unfold y
  rw [T.change_value S hx, hz (T.change_regular S hx z hreg) (hs hc'), mul_assoc]

/-- One measured chart choice on a given Cartan over a given group element. -/
def ChartedAt (B : EllipticFamily charts) (R : RealReductiveGroup 𝔸 G)
    (φ : A.Q → R.zeroGroup → ℂ) (H : LieSubalgebra ℝ R.lieAlgebra) (g : R.zeroGroup) : Prop :=
  ∃ (P : Finset (H →ₗ[ℝ] ℂ)) (T : Source R H P), T.x.val.1.val = g ∧ T.Charted B φ

theorem charted_of_chartedAt {φ : A.Q → R.zeroGroup → ℂ}
    (h : ChartedAt B R φ H T.x.val.1.val) : T.Charted B φ := by
  obtain ⟨_, U, he, hu⟩ := h
  exact U.change_charted T he.symm hu

open scoped ContDiff

theorem Coordinates.across_of_choices {T : Source R H P}
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (C : T.Coordinates U) {F : Set C.walls.I → A.Q → U → ℂ}
    (φ : A.Q → R.zeroGroup → ℂ) (hs : ∀ x, R.schwartzSpace T.d (φ x))
    (hf : ∀ c x, ContDiffAt ℝ ∞ (F c x) 0)
    (he : ∀ x, ∃ a : ℂ, a ≠ 0 ∧ ∀ c,
      SectorValue T.connected T.cartan T.pos T.x T.ν (φ x) C.M C.walls c a (F c x))
    (ht : ∀ K, R.IsThetaStableCartan K → R.splitRank K = R.splitRank H + 1 →
      T.x.val.1.val ∈ R.cartanSubgroup K → ChartedAt B R φ K T.x.val.1.val) :
    Across B C.walls F := by
  apply C.across_of_charted φ hs hf he
  intro K Q S hr _ _ hx
  apply S.charted_of_chartedAt
  rw [hx]
  exact ht K S.cartan hr (hx ▸ S.x.val.1.property)

end Langlands.Endoscopy.GeometricTransfer.Cayley.Source
