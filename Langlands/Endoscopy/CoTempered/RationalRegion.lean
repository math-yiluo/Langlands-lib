import Langlands.Endoscopy.CoTempered.FullRegion
import Langlands.Endoscopy.CoTempered.StrictReorder
import Langlands.Representation.Plancherel.ConditionalParabolicIntertwiningProof

/-! # The open root cone for rational standard integrals -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.BlockOrders
open GenericIntertwining
open Aubert.General Induction Plancherel Plancherel.StandardIntertwining

set_option quotPrecheck false
local notation "pts(" j ")" => (SubgroupFunctor.range j).rationalPoints

universe u v w k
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
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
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
    (ρ : Measure (QuotientSpace (U := pts(n ≫ p)) (pts(n' ≫ p'))))
    (mu : Measure (pts(n' ≫ p'))) (muI : Measure ((pts(n ≫ p)).subgroupOf (pts(n' ≫ p'))))
    [IsHaarMeasure mu] [mu.Regular] [IsMulRightInvariant mu]
    [IsHaarMeasure muI] [muI.Regular] [IsMulRightInvariant muI]
    (compat : QuotientIntegration.IsCompatible ((pts(n ≫ p)).subgroupOf (pts(n' ≫ p'))) mu muI ρ)
    (π : SmoothRep.{0,u,v} ℂ (parabolicLeviPointSubgroup p l))
    (admissible : π.IsAdmissible) (length : π.HasFiniteLength)

local notation "B₀" => weylInducedCharacterForm r.isCompatible.splitComponent.1.isSplitSubtorus.1
  r.isCompatible.maximalSplit.isSplitSubtorus.1 r.data.f r.data.i
local notation "cone" => parabolicPointUnramifiedIntertwiningRegion r B₀ n q z
local notation "ν₀" => parabolicLeviRationalNormCharacters r

include hG hM hu hu' hQ hv admissible length in
/-- The same compact family and quotient integral on the open root cone
before passing to isomorphism classes of twists. -/
theorem rationalRegion :
    ∃ R : ℝ, (cone R).Nonempty ∧ IsOpen (cone R) ∧
      FullRegion d c d' c' K hK hP hP' hPK hP'K hr hr' ρ mu muI compat
        (isClosed_parabolicLeviPointSubgroup r) π ν₀
          (continuous_parabolicLeviRationalNormCharacters r) (cone R) := by
  obtain ⟨src, tgt, sq, R, hne, ho, _, full, rat, _⟩ :=
    Plancherel.conditionalParabolicIntertwining.{u,v,v} F G hG A M P P' Q U U' V
      p l p' l' a n n' q z r r' hM hu hu' hQ hv d c d' c' hP hP' K hK hPK hP'K hr hr'
      ρ mu muI compat π admissible length
  have sat : FullRegion d c d' c' K hK hP hP' hPK hP'K hr hr' ρ mu muI compat
      (isClosed_parabolicLeviPointSubgroup r) π ν₀
        (continuous_parabolicLeviRationalNormCharacters r)
        (unramifiedTwistOrbitSaturation ν₀ π (cone R)) := ⟨src, tgt, sq, full, rat⟩
  exact ⟨R, hne, ho, FullRegion.restrict ν₀ (continuous_parabolicLeviRationalNormCharacters r)
    sat le_rfl (fun _ hx => subset_unramifiedTwistOrbitSaturation ν₀ π (cone R) hx)⟩

open Filter

/-- Pull the full root cone back to the characters of the chosen norm list. -/
def rayRegion {I : Type k}
    {tau : I → (parabolicLeviPointSubgroup p l →* ℝ≥0ˣ)}
    (h : commonNormKernel ν₀ ≤ commonNormKernel tau) (R : ℝ) :
    Set (unramifiedCharacters tau) :=
  NormList.includeChar h ⁻¹' cone R

include hG hM hu hu' hQ hv admissible length in
/-- A shifted strict ray of twists from a norm list eventually lies in
one open region with full domain and rational compact operators. -/
theorem rationalRegionAlong {I : Type k}
    (tau : I → (parabolicLeviPointSubgroup p l →* ℝ≥0ˣ)) (htau : ∀ j, Continuous (tau j))
    (h : commonNormKernel ν₀ ≤ commonNormKernel tau)
    (path : ℕ → unramifiedCharacters tau) (dir shift : unramifiedCharacters ν₀)
    (strict : dir ∈ cone 0)
    (ray : ∀ j : ℕ, NormList.includeChar h (path j) = dir ^ j * shift) :
    ∃ Ω : Set (unramifiedCharacters tau), IsOpen Ω ∧ (∀ᶠ j in atTop, path j ∈ Ω) ∧
      FullRegion d c d' c' K hK hP hP' hPK hP'K hr hr' ρ mu muI compat
        (isClosed_parabolicLeviPointSubgroup r) π tau htau Ω := by
  obtain ⟨R, _, ho, full⟩ := rationalRegion r r' hG hM hu hu' hQ hv d c d' c'
    K hK hP hP' hPK hP'K hr hr' ρ mu muI compat π admissible length
  refine ⟨rayRegion (n := n) (q := q) (z := z) r h R, ho.preimage (NormList.continuous_includeChar h),
    ?_, FullRegion.restrict tau htau full h (fun _ hx => hx)⟩
  filter_upwards [TemperedIntegral.eventually_region r r' hM hu hQ hv B₀ dir shift strict R]
    with j hj
  change NormList.includeChar h (path j) ∈ cone R
  rwa [ray j]

omit [LocallyOfFiniteType M.X.hom] in
include hM hu hQ hv in
/-- The diagonal flag tests give an admissible direction for the ray. -/
theorem DiagonalChange.strict {N : ℕ} (reprG : MatrixRepresentation G (Fin N)) [Mono reprG.hom.hom]
    (dir : unramifiedCharacters ν₀) (D : DiagonalChange r r' reprG dir) : dir ∈ cone 0 := by
  let := D.finite
  exact strict_weyl_region D.f r r' hM hu hQ hv reprG D.diag dir D.b D.wing D.source D.target
    D.change D.first D.second D.y D.m D.nonzero D.basis D.values

end Langlands.Endoscopy.CoTempered.MainDiagram.BlockOrders
