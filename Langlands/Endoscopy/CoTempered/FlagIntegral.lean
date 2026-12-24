import Langlands.Endoscopy.CoTempered.PointFlags
import Langlands.GroupScheme.Rational.ParabolicOppositeRootModel

/-! # Weyl integrals between two rational flags -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining

universe u
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

universe v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {A A' : CommGroupScheme (Spec (CommRingCat.of F))}
  {M M' P P' : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [IsAffine M'.X.left]
  {p : P ⟶ G} {l : M ⟶ P} {p' : P' ⟶ G} {l' : M' ⟶ P'}
  {a : A.toGrp ⟶ M} {a' : A'.toGrp ⟶ M'}
  (r : ParabolicRootPresentation p l a) (t : ParabolicRootPresentation p' l' a')
  {b : ℕ+} {k : ℕ}

namespace FlagCompact

variable (C : FlagCompact G) (g : rationalPoints G) (i : M ≅ M')
  (hi : i.hom ≫ l' ≫ p' = (l ≫ p) ≫ (G.innerIso g).hom)
  (δ : Index b k → rationalCharacters M) (δ' : Index b k → rationalCharacters M')
  (hδ : ∀ j, characterRestrict i.hom (δ' j) = δ j)
  (π : SmoothRep.{0,u,v} ℂ (parabolicLeviPointSubgroup p l))
  (σ : SmoothRep.{0,u,v} ℂ (parabolicLeviPointSubgroup p' l'))

local notation "u₁" => r.leviSubgroup_isGeometricUnipotentRadical_radicalHom
local notation "u₂" => t.leviSubgroup_isGeometricUnipotentRadical_radicalHom
local notation "X₀" => series r C δ π
local notation "Y₀" => series t C δ' σ

variable (E : ((Valuations.pointLift
  (split r r.leviSubgroup_isGeometricUnipotentRadical_radicalHom)
  (radical_closed r r.leviSubgroup_isGeometricUnipotentRadical_radicalHom)
  (split t t.leviSubgroup_isGeometricUnipotentRadical_radicalHom)
  (radical_closed t t.leviSubgroup_isGeometricUnipotentRadical_radicalHom)
  g i hi).act π.representation).Equiv σ.representation)

/-- The change of flags for a lift identifying the two Levi embeddings,
indexed characters and inducing representations. -/
def change : (X₀).WeylChange (Y₀) := by
  unfold series
  exact Valuations.pointChange r t (split r u₁) (radical_closed r u₁)
    (split t u₂) (radical_closed t u₂) g i hi δ δ' hδ C.K C.compact
    (parabolic_closed r) (parabolic_closed t) (iwasawa r C) (iwasawa t C)
    (projection r u₁) (projection t u₂) π σ E

local notation "J₀" => change r t C g i hi δ δ' hδ π σ E
local notation "pts(" j ")" => (SubgroupFunctor.range j).rationalPoints

theorem change_rep : (J₀).w.rep = g := rfl

theorem change_apply (x : Parameters b k) (v : π) : (J₀).identify x v = E v := rfl

theorem change_parabolic :
    (J₀).w.pullback.P = pts(p' ≫ (G.innerIso g).inv) :=
  Valuations.pointChange_parabolic r t (split r u₁) (radical_closed r u₁)
    (split t u₂) (radical_closed t u₂) g i hi δ δ' hδ C.K C.compact
    (parabolic_closed r) (parabolic_closed t) (iwasawa r C) (iwasawa t C)
    (projection r u₁) (projection t u₂) π σ E

theorem change_radical :
    (J₀).w.pullback.N = pts(t.radicalHom ≫ p' ≫ (G.innerIso g).inv) :=
  Valuations.pointChange_radical r t (split r u₁) (radical_closed r u₁)
    (split t u₂) (radical_closed t u₂) g i hi δ δ' hδ C.K C.compact
    (parabolic_closed r) (parabolic_closed t) (iwasawa r C) (iwasawa t C)
    (projection r u₁) (projection t u₂) π σ E

variable [LocallyOfFiniteType M.X.hom]
  [Mono r.data.i.hom.hom.left] [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  [Fintype (relativeWeylGroup r.data.i)] (hG : IsConnectedReductive G)
  (admissible : π.IsAdmissible) (length : π.HasFiniteLength)
  {N : ℕ} {labels : Fin N → Coordinate b k} {s s' : Fin N → ℤ}
  {ρ : MatrixRepresentation G (Fin N)} [Mono ρ.hom.hom]
  {r' : ParabolicRootPresentation (p' ≫ (G.innerIso g).inv) (i.hom ≫ l') a}
  (D : DiagonalBlocks r r' labels δ s s' ρ) (e : Fin k → ℝ) (step : DiagramStep labels e s s')
  [mN : MeasurableSpace (change r t C g i hi δ δ' hδ π σ E).w.pullback.N] [bN : BorelSpace (change r t C g i hi δ δ' hδ π σ E).w.pullback.N]
  [mI : MeasurableSpace ((SubgroupFunctor.range (r.radicalHom ≫ p)).rationalPoints.subgroupOf
    (change r t C g i hi δ δ' hδ π σ E).w.pullback.N)]
  [bI : BorelSpace ((SubgroupFunctor.range (r.radicalHom ≫ p)).rationalPoints.subgroupOf
    (change r t C g i hi δ δ' hδ π σ E).w.pullback.N)]
  [mQ : MeasurableSpace (QuotientSpace (U := (SubgroupFunctor.range (r.radicalHom ≫ p)).rationalPoints)
    (change r t C g i hi δ δ' hδ π σ E).w.pullback.N)]
  [bQ : BorelSpace (QuotientSpace (U := (SubgroupFunctor.range (r.radicalHom ≫ p)).rationalPoints)
    (change r t C g i hi δ δ' hδ π σ E).w.pullback.N)]
  (vol : Measure (QuotientSpace (U := (SubgroupFunctor.range (r.radicalHom ≫ p)).rationalPoints)
    (change r t C g i hi δ δ' hδ π σ E).w.pullback.N))
  (mu : Measure (change r t C g i hi δ δ' hδ π σ E).w.pullback.N)
  (muI : Measure ((SubgroupFunctor.range (r.radicalHom ≫ p)).rationalPoints.subgroupOf
    (change r t C g i hi δ δ' hδ π σ E).w.pullback.N))
  [haar : IsHaarMeasure mu] [reg : mu.Regular] [right : IsMulRightInvariant mu]
  [haarI : IsHaarMeasure muI] [regI : muI.Regular] [rightI : IsMulRightInvariant muI]
  (compat : QuotientIntegration.IsCompatible ((SubgroupFunctor.range (r.radicalHom ≫ p)).rationalPoints.subgroupOf
    (change r t C g i hi δ δ' hδ π σ E).w.pullback.N) mu muI vol)
  [finiteVol : IsLocallyFiniteMeasure vol] [posVol : vol.IsOpenPosMeasure]
  (num den : unramifiedRegularFunctions (series r C δ π).ν) (hd : ∃ x, den.val ((series r C δ π).χ x) ≠ 0)

/-- The continued integral for the change of flags, using the canonical
opposite of the pulled-back target to test the convergence chamber. -/
def integral : (X₀).IntegralData (Y₀) :=
  DiagonalBlocks.integral (mN := mN) (bN := bN) (mI := mI) (bI := bI) (mQ := mQ) (bQ := bQ)
    (haar := haar) (reg := reg) (right := right) (haarI := haarI) (regI := regI) (rightI := rightI)
    (finiteVol := finiteVol) (posVol := posVol) hG (Valuations.pointLift_commonLevi g i hi) u₁ u₂
    r'.oppositeDecompositionModel.parabolic_rep
    r'.leviSubgroup_isGeometricUnipotentRadical_oppositeModel
    (split r u₁) (radical_closed r u₁) C.K C.compact (parabolic_closed r)
    (iwasawa r C) (projection r u₁) π admissible length D e step J₀
    (change_parabolic r t C g i hi δ δ' hδ π σ E) (change_radical r t C g i hi δ δ' hδ π σ E)
    vol mu muI compat num den hd

local notation "I₀" => integral (mN := mN) (bN := bN) (mI := mI) (bI := bI)
  (mQ := mQ) (bQ := bQ) r t C g i hi δ δ' hδ π σ E hG admissible length D e step
  vol mu muI compat num den hd

theorem integral_change : (I₀).change = J₀ := rfl

theorem integral_measure (w : (I₀).Ω) : ((I₀).J w).ν = vol := rfl

theorem integral_scalar (w : (I₀).Ω) :
    (I₀).scalar w = num.val w.val / den.val w.val := rfl

theorem integral_nonzero (w : (I₀).Ω) : den.val w.val ≠ 0 := w.property.2

end FlagCompact
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
