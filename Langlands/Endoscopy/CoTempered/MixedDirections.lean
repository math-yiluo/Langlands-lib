import Langlands.Endoscopy.CoTempered.RationalValuations
import Langlands.Endoscopy.CoTempered.RationalRegion

/-! # Strict directions in the six families of the mixed diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open BlockOrders Plancherel TensorProduct

section Orders
variable {b : ℕ+} {k N : ℕ} (labels : Fin N → Coordinate b k) (e : Fin k → ℝ)
  {s t : Fin N → ℤ}

/-- Simultaneously increase all the moving exponents, holding the
residual blocks fixed. -/
def horizontal : Parameters b k := Sum.elim (fun _ => 1) (fun _ => 0)

theorem Coordinate.horizontal_weight (c : Coordinate b k) :
    (c.weight horizontal).re = -(c.wing : ℝ) := by
  cases c <;> simp [horizontal, Coordinate.weight, Coordinate.wing]

/-- The five steps regular at the marked point, together with the
bottom reflection, in common matrix coordinates. -/
def DiagramStep (s t : Fin N → ℤ) : Prop :=
  RegularStep (exponent labels e) (wings labels) s t ∨
    (s = bottom (exponent labels e) (wings labels) ∧
      t = bottom (exponent labels e) (-(wings labels)))

/-- The four vertical steps admit the marked direction. Both
reflections admit the horizontal direction, including at ties. -/
theorem DiagramStep.gap (step : DiagramStep labels e s t) :
    ∃ x : Parameters b k, (x = exponents b e 0 ∨ x = horizontal) ∧
      ∀ i j, Crossing s t i j → ((labels j).weight x).re < ((labels i).weight x).re := by
  let a := wings labels
  let w := exponent labels e
  have ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1 := fun i => (labels i).bounds
  have hb : ∀ i, -1 ≤ (-a) i ∧ (-a) i ≤ 1 := by
    intro i
    have := ha i
    simp only [Pi.neg_apply]
    omega
  have hw (i j) (h : a i < a j) : ((labels j).weight horizontal).re <
      ((labels i).weight horizontal).re := by
    rw [Coordinate.horizontal_weight, Coordinate.horizontal_weight, neg_lt_neg_iff]
    exact_mod_cast (show (labels i).wing < (labels j).wing from h)
  rcases step with step | ⟨rfl,rfl⟩
  · cases step with
    | left => exact ⟨_, Or.inl rfl, fun i j h => ((reorder_inversion w a ha i j).mp h).1⟩
    | long => exact ⟨_, Or.inl rfl, fun i j h => ((long_inversion w a i j).mp h).1⟩
    | top => exact ⟨_, Or.inr rfl, fun i j h => hw i j ((top_crossing w a ha i j).mp h).2⟩
    | right => exact ⟨_, Or.inl rfl, fun i j h => ((reorder_inversion w (-a) hb i j).mp h).1⟩
    | translated => exact ⟨_, Or.inl rfl, fun i j h => ((long_inversion w (-a) i j).mp h).1⟩
  · exact ⟨_, Or.inr rfl, fun i j h => hw i j ((bottom_crossing w a i j).mp h)⟩

end Orders

universe u
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M P P' Q U U' V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left]
  {p : P ⟶ G} {l : M ⟶ P} {p' : P' ⟶ G} {l' : M ⟶ P'}
  {a : A.toGrp ⟶ M} {n : U ⟶ P} {n' : U' ⟶ P'} {q : Q ⟶ G} {z : V ⟶ Q}
  (r : ParabolicRootPresentation p l a) (r' : ParabolicRootPresentation p' l' a)
  [Mono r.data.i.hom.hom.left]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    (hG : IsConnectedReductive G) (hM : l ≫ p = l' ≫ p')
    (hu : LeviSubgroup.IsGeometricUnipotentRadical n)
    (hu' : LeviSubgroup.IsGeometricUnipotentRadical n')
    (hQ : (Dynamic.parabolic
      (CommGroupScheme.groupHom (-r'.splitComponentCocharacter) ≫ a ≫ l' ≫ p')).IsRepresentedBy q)
    (hv : LeviSubgroup.IsGeometricUnipotentRadical z)

local notation "B₀" => weylInducedCharacterForm r.isCompatible.splitComponent.1.isSplitSubtorus.1
  r.isCompatible.maximalSplit.isSplitSubtorus.1 r.data.f r.data.i
local notation "cone" => parabolicPointUnramifiedIntertwiningRegion r B₀ n q z

variable {b : ℕ+} {k N : ℕ} (labels : Fin N → Coordinate b k)
  (δ : Index b k → rationalCharacters M) (s t : Fin N → ℤ)
  (ρ : MatrixRepresentation G (Fin N))

/-- Block restrictions and the two orders for a pair of parabolics.
The form identity can be obtained from `BlockBasis.dual`. -/
structure DiagonalBlocks where
  f : A ⟶ splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift.{u} (Fin N))
  diag : (a ≫ l ≫ p) ≫ ρ = CommGroupScheme.groupHom f ≫
    GeneralLinear.diagonalTorus (Fin N) (CommRingCat.of F)
  first : ∀ i, latticePairing A (matrixWeight f i) r.splitComponentCocharacter = -s i
  second : ∀ i, latticePairing A (matrixWeight f i) r'.splitComponentCocharacter = -t i
  y : Fin N → cocharacterLattice A
  m : Fin N → ℤ
  nonzero : ∀ i, m i ≠ 0
  pair : ∀ i j, latticePairing A (rationalCharacters.equivCharacterLattice A
    (characterRestrict a (δ j))) (y i) = m i * Valuations.coefficient (labels i) j
  dual : ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ ξ : characterLattice A,
    (m i : ℝ) * B₀ ((1 : ℝ) ⊗ₜ[ℤ] ξ) ((1 : ℝ) ⊗ₜ[ℤ] matrixWeight f i) =
      c * (latticePairing A ξ (y i) : ℝ)

variable {r r' labels δ s t ρ} [Mono ρ.hom.hom]
  (D : DiagonalBlocks r r' labels δ s t ρ)

include hM hu hQ hv D in
/-- Only differences of coordinates appearing in inversions are tested. -/
theorem DiagonalBlocks.strict (x : Parameters b k)
    (gap : ∀ i j, Crossing s t i j → ((labels j).weight x).re < ((labels i).weight x).re) :
    Valuations.onLevi r δ x ∈ cone 0 := by
  let χ := Valuations.onLevi r δ x
  obtain ⟨c, hc, dual⟩ := D.dual
  have realPart (i : Fin N) : B₀ (SplitTorus.normalizedRealPart
      r.isCompatible.splitComponent.1.isSplitSubtorus.1
      (χ.val.toMonoidHom.comp (parabolicSplitComponentPointHom r)))
        ((1 : ℝ) ⊗ₜ[ℤ] matrixWeight D.f i) = c * ((labels i).weight x).re := by
    have hn : (D.m i : ℝ) ≠ 0 := by exact_mod_cast D.nonzero i
    refine coordinate_realPart _ B₀ _ (matrixWeight D.f i) (D.y i) (div_ne_zero hn hc.ne') ?_ ?_
    · intro ξ
      rw [div_mul_eq_mul_div, dual i, mul_div_cancel_left₀ _ hc.ne']
    · rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']
      exact Valuations.block_norm r δ _ _ _ (D.pair i) x
  apply (mem_parabolicPointUnramifiedIntertwiningRegion r r' hM hu hQ hv B₀ 0 χ).mpr
  intro α hα h₁ h₂
  obtain ⟨i, j, rfl⟩ := exists_weight_difference D.f _
    r.isCompatible.splitComponent.1.isSplitSubtorus.1 ρ D.diag hα
  rw [map_sub, LinearMap.sub_apply, D.first, D.first] at h₁
  rw [map_sub, LinearMap.sub_apply, D.second, D.second] at h₂
  rw [tmul_sub, map_sub, realPart, realPart, sub_pos]
  exact mul_lt_mul_of_pos_left (gap i j ⟨by omega, by omega⟩) hc

include hM hu hQ hv D in
theorem DiagonalBlocks.direction (e : Fin k → ℝ) (step : DiagramStep labels e s t) :
    ∃ x : Parameters b k, (x = exponents b e 0 ∨ x = horizontal) ∧
      Valuations.onLevi r δ x ∈ cone 0 := by
  obtain ⟨x, hx, gap⟩ := step.gap labels e
  exact ⟨x, hx, D.strict hM hu hQ hv x gap⟩

open Aubert.General Induction Plancherel.StandardIntertwining Filter
universe v
local notation "pts(" j ")" => (SubgroupFunctor.range j).rationalPoints
variable [LocallyOfFiniteType M.X.hom]
    (d : IsSemidirectDecomposition (pts(p)) (parabolicLeviPointSubgroup p l) (pts(n ≫ p)))
    (c : IsClosed (pts(n ≫ p) : Set (rationalPoints G)))
    (d' : IsSemidirectDecomposition (pts(p')) (parabolicLeviPointSubgroup p l) (pts(n' ≫ p')))
    (c' : IsClosed (pts(n' ≫ p') : Set (rationalPoints G)))
    (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    (hP : IsClosed (pts(p) : Set (rationalPoints G)))
    (hP' : IsClosed (pts(p') : Set (rationalPoints G)))
    (hPK : ∀ g : rationalPoints G, ∃ x : pts(p), ∃ k : K,
      g = (x : rationalPoints G) * (k : rationalPoints G))
    (hP'K : ∀ g : rationalPoints G, ∃ x : pts(p'), ∃ k : K,
      g = (x : rationalPoints G) * (k : rationalPoints G))
    (hr : Continuous d.projection) (hr' : Continuous d'.projection)
    [MeasurableSpace (pts(n' ≫ p'))] [BorelSpace (pts(n' ≫ p'))]
    [MeasurableSpace ((pts(n ≫ p)).subgroupOf (pts(n' ≫ p')))]
    [BorelSpace ((pts(n ≫ p)).subgroupOf (pts(n' ≫ p')))]
    [MeasurableSpace (QuotientSpace (U := pts(n ≫ p)) (pts(n' ≫ p')))]
    [BorelSpace (QuotientSpace (U := pts(n ≫ p)) (pts(n' ≫ p')))]
    (vol : Measure (QuotientSpace (U := pts(n ≫ p)) (pts(n' ≫ p'))))
    (mu : Measure (pts(n' ≫ p'))) (muI : Measure ((pts(n ≫ p)).subgroupOf (pts(n' ≫ p'))))
    [IsHaarMeasure mu] [mu.Regular] [IsMulRightInvariant mu]
    [IsHaarMeasure muI] [muI.Regular] [IsMulRightInvariant muI]
    (compat : QuotientIntegration.IsCompatible ((pts(n ≫ p)).subgroupOf (pts(n' ≫ p'))) mu muI vol)
    (π : SmoothRep.{0,u,v} ℂ (parabolicLeviPointSubgroup p l))
    (admissible : π.IsAdmissible) (length : π.HasFiniteLength)

include hG hM hu hu' hQ hv admissible length D in
/-- A nonempty open region for the finite norm list of any diagram step.
For every fixed shift the same direction enters the region. -/
theorem DiagonalBlocks.region (e : Fin k → ℝ) (step : DiagramStep labels e s t) :
    let := (isClosed_parabolicLeviPointSubgroup r).locallyCompactSpace
    let data := Valuations.rational r δ
    ∃ (x : Parameters b k) (Ω : Set (unramifiedCharacters data.ν)),
      (x = exponents b e 0 ∨ x = horizontal) ∧ IsOpen Ω ∧
      (∀ shift : Parameters b k, ∀ᶠ j : ℕ in atTop, data.twist (j • x + shift) ∈ Ω) ∧
      FullRegion d c d' c' K hK hP hP' hPK hP'K hr hr' vol mu muI compat
        (isClosed_parabolicLeviPointSubgroup r) π data.ν data.continuous Ω := by
  let := (isClosed_parabolicLeviPointSubgroup r).locallyCompactSpace
  let data := Valuations.rational r δ
  let h := Valuations.rational_kernel r δ
  obtain ⟨x, hx, strict⟩ := D.direction hM hu hQ hv e step
  obtain ⟨R, _, ho, full⟩ := rationalRegion r r' hG hM hu hu' hQ hv d c d' c'
    K hK hP hP' hPK hP'K hr hr' vol mu muI compat π admissible length
  refine ⟨x, NormList.includeChar h ⁻¹' cone R, hx, ho.preimage (NormList.continuous_includeChar h),
    ?_, FullRegion.restrict data.ν data.continuous full h (fun _ hz => hz)⟩
  intro shift
  filter_upwards [TemperedIntegral.eventually_region r r' hM hu hQ hv B₀
    (Valuations.onLevi r δ x) (Valuations.onLevi r δ shift) strict R] with j hj
  change Valuations.onLevi r δ (j • x + shift) ∈ cone R
  rwa [Valuations.onLevi_ray]

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
