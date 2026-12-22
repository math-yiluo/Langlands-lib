import Langlands.Endoscopy.CoTempered.StrictChamber
import Langlands.Representation.Plancherel.TemperedIntertwiningProof

/-! # Full convergence at the block orders of the standard module -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.BlockOrders
open Aubert.General Induction Plancherel Plancherel.StandardIntertwining

universe u v w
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
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {p : P ⟶ G} {l : M ⟶ P} {p' : P' ⟶ G} {l' : M ⟶ P'}
  {a : A.toGrp ⟶ M} {n : U ⟶ P} {n' : U' ⟶ P'} {q : Q ⟶ G} {z : V ⟶ Q}
  (r : ParabolicRootPresentation p l a) (r' : ParabolicRootPresentation p' l' a)
  [Mono r.data.i.hom.hom.left]
  {N : ℕ} (ρ : MatrixRepresentation G (Fin N))

/-- Diagonal coordinates and uniformizer tests for either change of flag. -/
structure DiagonalChange (χ : unramifiedCharacters (parabolicLeviRationalNormCharacters r)) where
  f : A ⟶ splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift.{u} (Fin N))
  diag : (a ≫ l ≫ p) ≫ ρ = CommGroupScheme.groupHom f ≫
    GeneralLinear.diagonalTorus (Fin N) (CommRingCat.of F)
  b : Fin N → ℝ
  wing : Fin N → ℤ
  source : Fin N → ℤ
  target : Fin N → ℤ
  change : FlagChange b wing source target
  first : ∀ i, splitTorus.cocharacterLatticeEquiv F (ULift.{u} (Fin N))
    (r.splitComponentCocharacter ≫ f) (ULift.up i) = -source i
  second : ∀ i, splitTorus.cocharacterLatticeEquiv F (ULift.{u} (Fin N))
    (r'.splitComponentCocharacter ≫ f) (ULift.up i) = -target i
  y : Fin N → cocharacterLattice A
  m : Fin N → ℝ
  nonzero : ∀ i, m i ≠ 0
  I : Type w
  [finite : Fintype I]
  basis : BlockBasis r.data.i r.data.f (matrixWeight f) y m I
  values : ∀ i, ‖(χ.val (parabolicSplitComponentPointHom r
    (CocharacterUniformizer.latticeSection F A (Multiplicative.ofAdd (y i)))) : ℂ)‖ =
      (LocalField.residueCardinality F : ℝ) ^ (-(m i * b i))

local notation "P₀" => (SubgroupFunctor.range p).rationalPoints
local notation "P₁" => (SubgroupFunctor.range p').rationalPoints
local notation "M₀" => parabolicLeviPointSubgroup p l
local notation "U₀" => (SubgroupFunctor.range (n ≫ p)).rationalPoints
local notation "U₁" => (SubgroupFunctor.range (n' ≫ p')).rationalPoints

/-- On both changes of flag, block coordinate tests suffice for the full
standard integral domain and the squared modulus equality. -/
theorem DiagonalChange.converges [Mono ρ.hom.hom] [Nonempty (Fin N)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    (hG : IsConnectedReductive G) (hM : l ≫ p = l' ≫ p')
    (hu : LeviSubgroup.IsGeometricUnipotentRadical n)
    (hu' : LeviSubgroup.IsGeometricUnipotentRadical n')
    (hQ : (Dynamic.parabolic
      (CommGroupScheme.groupHom (-r'.splitComponentCocharacter) ≫ a ≫ l' ≫ p')).IsRepresentedBy q)
    (hv : LeviSubgroup.IsGeometricUnipotentRadical z)
    (d : IsSemidirectDecomposition P₀ M₀ U₀) (c : IsClosed (U₀ : Set (rationalPoints G)))
    (d' : IsSemidirectDecomposition P₁ M₀ U₁) (c' : IsClosed (U₁ : Set (rationalPoints G)))
    (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    (special : WeakExpansion.IsSpecialVertexCompact r.data.ν r.isCompatible.maximalSplit K)
    (hPK : ∀ g : rationalPoints G, ∃ x : P₀, ∃ k : K, g = (x : rationalPoints G) * (k : rationalPoints G))
    (s : SemistandardLeviCompactTrace (temperedOppositeIndex hG r) K r.data.ν)
    (hρ : IsClosedSubgroup ρ)
    [MeasurableSpace U₁] [BorelSpace U₁]
    [MeasurableSpace ((U₀).subgroupOf U₁)] [BorelSpace ((U₀).subgroupOf U₁)]
    [MeasurableSpace (QuotientSpace (U := U₀) U₁)] [BorelSpace (QuotientSpace (U := U₀) U₁)]
    (ν : Measure (QuotientSpace (U := U₀) U₁)) (mu : Measure U₁) (muI : Measure ((U₀).subgroupOf U₁))
    [IsHaarMeasure mu] [mu.Regular] [IsMulRightInvariant mu]
    [IsHaarMeasure muI] [muI.Regular] [IsMulRightInvariant muI]
    (compatible : QuotientIntegration.IsCompatible ((U₀).subgroupOf U₁) mu muI ν)
    (π : SmoothRep.{0,u,v} ℂ M₀) (admissible : π.IsAdmissible) (length : π.HasFiniteLength)
    (tempered : HasTemperedCoefficients (s.model.literalXi s.isCompact s.iwasawa ∘
      (RepresentedParabolic.subgroupCongrContinuous (temperedOppositeIndex_levi hG r)).symm)
      (fun m : M₀ => rationalHeight (F := F) ρ (m : rationalPoints G)) π.representation)
    (χ : unramifiedCharacters (parabolicLeviRationalNormCharacters r)) (D : DiagonalChange r r' ρ χ) :
    SquaredModulusCompatibility d c d' c' ∧ domain d c U₁
      (π.twist χ.val.toMonoidHom (unramifiedCharacter_isOpen_ker (parabolicLeviRationalNormCharacters r) χ))
        ν = ⊤ := by
  let := D.finite
  have member := strict_weyl_region D.f r r' hM hu hQ hv ρ D.diag χ D.b D.wing D.source D.target
    D.change D.first D.second D.y D.m D.nonzero D.basis D.values
  obtain ⟨hsq, hfull, _⟩ := temperedIntertwining F G hG A M P P' Q U U' V p l p' l' a n n' q z
    r r' hM hu hu' hQ hv d c d' c' K hK special hPK s N ρ hρ ν mu muI compatible π admissible length
    tempered χ member
  exact ⟨hsq, hfull⟩

end Langlands.Endoscopy.CoTempered.MainDiagram.BlockOrders
