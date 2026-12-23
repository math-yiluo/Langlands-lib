import Langlands.Endoscopy.CoTempered.ReorderDomain
import Langlands.Endoscopy.CoTempered.StrictReorder
import Langlands.Representation.Exponents.NormalizedTemperedSubrepresentation

/-! # The pair of standard integrals from rational point data -/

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
  {N : ℕ} (ρ : MatrixRepresentation G (Fin N))

variable [Mono ρ.hom.hom] [Nonempty (Fin N)]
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
    (special : WeakExpansion.IsSpecialVertexCompact r.data.ν r.isCompatible.maximalSplit K)
    (hPK : ∀ g : rationalPoints G, ∃ x : pts(p), ∃ k : K,
      g = (x : rationalPoints G) * (k : rationalPoints G))
    (s : SemistandardLeviCompactTrace (temperedOppositeIndex hG r) K r.data.ν)
    (hρ : IsClosedSubgroup ρ)
    [MeasurableSpace (pts(n' ≫ p'))] [BorelSpace (pts(n' ≫ p'))]
    [MeasurableSpace ((pts(n ≫ p)).subgroupOf (pts(n' ≫ p')))]
    [BorelSpace ((pts(n ≫ p)).subgroupOf (pts(n' ≫ p')))]
    [MeasurableSpace (QuotientSpace (U := pts(n ≫ p)) (pts(n' ≫ p')))]
    [BorelSpace (QuotientSpace (U := pts(n ≫ p)) (pts(n' ≫ p')))]
    (ν : Measure (QuotientSpace (U := pts(n ≫ p)) (pts(n' ≫ p'))))
    (m : ReorderDomain.Measures (pts(n ≫ p)) (pts(n' ≫ p')) ν)
    (π : SmoothRep.{0,u,v} ℂ (parabolicLeviPointSubgroup p l))
    (admissible : π.IsAdmissible) (length : π.HasFiniteLength)
    (tempered : HasTemperedCoefficients (s.model.literalXi s.isCompact s.iwasawa ∘
      (RepresentedParabolic.subgroupCongrContinuous (temperedOppositeIndex_levi hG r)).symm)
      (fun m : (parabolicLeviPointSubgroup p l) => rationalHeight (F := F) ρ (m : rationalPoints G)) π.representation)
    (χ : unramifiedCharacters (parabolicLeviRationalNormCharacters r))
    (D : DiagonalChange r r' ρ χ)

local notation "W" => π.twist χ.val.toMonoidHom
  (unramifiedCharacter_isOpen_ker (parabolicLeviRationalNormCharacters r) χ)

include hM hu hu' hQ hv hK special hPK hρ m admissible length tempered D in
/-- The radical exhaustion and full integral domain on rational points. -/
theorem DiagonalChange.onPoints : ReorderDomain d c d' c' W ν := by
  let := m.haar
  let := m.regular
  let := m.right
  let := m.haarI
  let := m.regularI
  let := m.rightI
  exact ⟨RepresentedParabolic.pointImage_radical_isLimitOfCompactSubgroups_of_presentation hG r hu,
    RepresentedParabolic.pointImage_radical_isLimitOfCompactSubgroups_of_presentation hG r' hu',
    DiagonalChange.converges r r' ρ hG hM hu hu' hQ hv d c d' c' K hK special hPK s hρ ν
      m.radical m.intersection m.compatible π admissible length tempered χ D⟩

variable {X : Type u} [Group X] [TopologicalSpace X] [LocallyCompactSpace X]
  [NonarchimedeanGroup X] [T2Space X] {J : OpenSubgroup X}
  [J.toSubgroup.Normal] [J.toSubgroup.FiniteIndex]
  [LocallyCompactSpace J.toSubgroup] [NonarchimedeanGroup J.toSubgroup]
  {R S : Parabolic X} (w : Lift R S) [MeasurableSpace w.domain]
  [MeasurableSpace w.pullback.N] [BorelSpace w.pullback.N]
  [MeasurableSpace (R.N.subgroupOf w.pullback.N)] [BorelSpace (R.N.subgroupOf w.pullback.N)]
  [MeasurableSpace (QuotientSpace (U := R.N) w.pullback.N)]
  [BorelSpace (QuotientSpace (U := R.N) w.pullback.N)]

/-- Both columns at the marked parameter. All three measures come from the
point model and the same conjugation by the lift is used in each column. -/
def DiagonalChange.matched (i : R.N ≤ J.toSubgroup) (j : w.pullback.N ≤ J.toSubgroup)
    (e : rationalPoints G ≃ₜ* J.toSubgroup)
    (hU : ∀ x : rationalPoints G, x ∈ pts(n ≫ p) ↔
      e x ∈ R.N.subgroupOf J.toSubgroup)
    (hV : ∀ x : rationalPoints G, x ∈ pts(n' ≫ p') ↔
      e x ∈ w.pullback.N.subgroupOf J.toSubgroup)
    (hP : ∀ x : rationalPoints G, x ∈ pts(p) ↔
      e x ∈ R.P.subgroupOf J.toSubgroup)
    (hL : ∀ x : rationalPoints G, x ∈ parabolicLeviPointSubgroup p l ↔
      e x ∈ R.M.subgroupOf J.toSubgroup)
    (σ : SmoothRep.{0,u,k} ℂ R.M)
    (inducing : (W).representation.Equiv (SmoothRep.pullback (GroupTransport.subgroupEquiv e hL)
      (ConnectedReorder.restrict J σ)).representation)
    (closed : IsClosed (R.M : Set X)) (τ : Representation ℂ R.M σ) (smooth : IsSmooth τ)
    (Φ : τ.Equiv σ.representation) (scalar : ℂ) (ne : scalar ≠ 0) : MatchedReorder w σ := by
  have B := DiagonalChange.onPoints r r' ρ hG hM hu hu' hQ hv d c d' c' K hK special hPK s hρ
    ν m π admissible length tempered χ D
  let a := ReorderDomain.chart j e hU hV
  have hν : MeasurePreserving a ν (ν.map a) := ⟨a.measurable, rfl⟩
  have B' := ReorderDomain.extend i j e hU hV R.split R.closed w.pullback.split w.pullback.closed
    hP hL σ (ν.map a) hν inducing B
  exact ReorderDomain.matched (w := w) B' (ReorderDomain.Measures.map j e hU hV m)
    closed τ smooth Φ scalar ne

end Langlands.Endoscopy.CoTempered.MainDiagram.BlockOrders
