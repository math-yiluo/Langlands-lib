import Langlands.Endoscopy.CoTempered.MixedDirections
import Langlands.Endoscopy.CoTempered.OpenIntegral

/-! # Standard Weyl integrals from diagonal block data -/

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

variable {b : ℕ+} {k N : ℕ} (δ : Index b k → rationalCharacters M)
universe v
local notation "pts(" j ")" => (SubgroupFunctor.range j).rationalPoints
variable [LocallyOfFiniteType M.X.hom]
    (d : IsSemidirectDecomposition (pts(p)) (parabolicLeviPointSubgroup p l) (pts(n ≫ p)))
    (c : IsClosed (pts(n ≫ p) : Set (rationalPoints G)))
    (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    (hP : IsClosed (pts(p) : Set (rationalPoints G)))
    (hPK : ∀ g : rationalPoints G, ∃ x : pts(p), ∃ k : K,
      g = (x : rationalPoints G) * (k : rationalPoints G))
    (hr : Continuous d.projection)
    (π : SmoothRep.{0,u,v} ℂ (parabolicLeviPointSubgroup p l))
    (admissible : π.IsAdmissible) (length : π.HasFiniteLength)

local notation "lev" => parabolicLeviPointSubgroup p l
local notation "src" => (⟨pts(p), lev, pts(n ≫ p), d, c⟩ : Parabolic (rationalPoints G))

/-- The actual normalized induction series from the parabolic point
subgroup and the indicated rational characters of the Levi. -/
def Valuations.pointSeries : Series.{u,v,0} (Parameters b k) K :=
  (Valuations.rational r δ).series src hP (isClosed_parabolicLeviPointSubgroup r) hr hK hPK π

local notation "X₀" => Valuations.pointSeries r δ d c K hK hP hPK hr π

variable {r r' δ} {labels : Fin N → Coordinate b k} {s t : Fin N → ℤ}
  {ρ : MatrixRepresentation G (Fin N)} [Mono ρ.hom.hom]
  (D : DiagonalBlocks r r' labels δ s t ρ) (e : Fin k → ℝ) (step : DiagramStep labels e s t)

section
variable {Y Z : Subgroup (rationalPoints G)} (eqP : Y = pts(p')) (eqU : Z = pts(n' ≫ p'))
    (d' : IsSemidirectDecomposition (Y) (parabolicLeviPointSubgroup p l) (Z))
    (c' : IsClosed (Z : Set (rationalPoints G)))
    (hP' : IsClosed (Y : Set (rationalPoints G)))
    (hP'K : ∀ g : rationalPoints G, ∃ x : Y, ∃ k : K,
      g = (x : rationalPoints G) * (k : rationalPoints G))
    (hr' : Continuous d'.projection)
    [MeasurableSpace (Z)] [BorelSpace (Z)]
    [MeasurableSpace ((pts(n ≫ p)).subgroupOf (Z))]
    [BorelSpace ((pts(n ≫ p)).subgroupOf (Z))]
    [MeasurableSpace (QuotientSpace (U := pts(n ≫ p)) (Z))]
    [BorelSpace (QuotientSpace (U := pts(n ≫ p)) (Z))]
    (vol : Measure (QuotientSpace (U := pts(n ≫ p)) (Z)))
    (mu : Measure (Z)) (muI : Measure ((pts(n ≫ p)).subgroupOf (Z)))
    [IsHaarMeasure mu] [mu.Regular] [IsMulRightInvariant mu]
    [IsHaarMeasure muI] [muI.Regular] [IsMulRightInvariant muI]
    (compat : QuotientIntegration.IsCompatible ((pts(n ≫ p)).subgroupOf (Z)) mu muI vol)

include hG hM hu hu' hQ hv admissible length D step eqP eqU in
private theorem meets :
    ∃ Ω : Set (unramifiedCharacters (X₀).ν), IsOpen Ω ∧ (∃ x, (X₀).χ x ∈ Ω) ∧
      FullRegion d c d' c' K hK hP hP' hPK hP'K hr hr' vol mu muI compat
        (isClosed_parabolicLeviPointSubgroup r) π (X₀).ν (X₀).continuous Ω := by
  subst Y Z
  obtain ⟨x, Ω, _, ho, hits, reg⟩ := D.region hG hM hu hu' hQ hv d c d' c' K hK hP hP'
    hPK hP'K hr hr' vol mu muI compat π admissible length e step
  obtain ⟨j, hj⟩ := (hits 0).exists
  exact ⟨Ω, ho, ⟨j • x + 0, hj⟩, reg⟩

end

variable {B : Series.{u,v,0} (Parameters b k) K}
    (J : (Valuations.pointSeries r δ d c K hK hP hPK hr π).WeylChange B)
    (eqP : J.w.pullback.P = pts(p')) (eqU : J.w.pullback.N = pts(n' ≫ p'))
    [mN : MeasurableSpace (J.w.pullback.N)] [bN : BorelSpace (J.w.pullback.N)]
    [mI : MeasurableSpace ((pts(n ≫ p)).subgroupOf (J.w.pullback.N))]
    [bI : BorelSpace ((pts(n ≫ p)).subgroupOf (J.w.pullback.N))]
    [mQ : MeasurableSpace (QuotientSpace (U := pts(n ≫ p)) (J.w.pullback.N))]
    [bQ : BorelSpace (QuotientSpace (U := pts(n ≫ p)) (J.w.pullback.N))]
    (vol : Measure (QuotientSpace (U := pts(n ≫ p)) (J.w.pullback.N)))
    (mu : Measure (J.w.pullback.N)) (muI : Measure ((pts(n ≫ p)).subgroupOf (J.w.pullback.N)))
    [haar : IsHaarMeasure mu] [reg : mu.Regular] [right : IsMulRightInvariant mu]
    [haarI : IsHaarMeasure muI] [regI : muI.Regular] [rightI : IsMulRightInvariant muI]
    (compat : QuotientIntegration.IsCompatible ((pts(n ≫ p)).subgroupOf (J.w.pullback.N)) mu muI vol)
    [finiteVol : IsLocallyFiniteMeasure vol] [posVol : vol.IsOpenPosMeasure]
    (num den : unramifiedRegularFunctions (Valuations.pointSeries r δ d c K hK hP hPK hr π).ν)
    (hd : ∃ x, den.val ((Valuations.pointSeries r δ d c K hK hP hPK hr π).χ x) ≠ 0)

/-- Construct the continued integral for a diagram step directly from
the rational point data for its source and pulled-back target. -/
def DiagonalBlocks.integral : (X₀).IntegralData B :=
  @Series.WeylChange.fromOpen _ _ _ _ _ _ K b k X₀ B J mN bN mI bI mQ bQ
    vol finiteVol posVol mu muI haar reg right haarI regI rightI compat
    (isClosed_parabolicLeviPointSubgroup r)
    ((Valuations.rational r δ).entireTwists src hP (isClosed_parabolicLeviPointSubgroup r)
      hr hK hPK π)
    (meets hG hM hu hu' hQ hv d c K hK hP hPK hr π admissible length D e step eqP eqU
      J.w.pullback.split J.w.pullback.closed J.closed J.iwasawa J.projection vol mu muI compat)
    num den hd

local notation "I₀" => DiagonalBlocks.integral hG hM hu hu' hQ hv d c K hK hP hPK hr π
  admissible length D e step J eqP eqU vol mu muI compat num den hd

theorem DiagonalBlocks.integral_change : (I₀).change = J := rfl

theorem DiagonalBlocks.integral_measure (w : (I₀).Ω) : ((I₀).J w).ν = vol := rfl

theorem DiagonalBlocks.integral_scalar (w : (I₀).Ω) :
    (I₀).scalar w = num.val w.val / den.val w.val := rfl

theorem DiagonalBlocks.integral_nonzero (w : (I₀).Ω) : den.val w.val ≠ 0 := w.property.2

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
