import Langlands.Endoscopy.CoTempered.DiagonalIntegral
import Langlands.Endoscopy.CoTempered.OrderedDiagonalBlocks

/-! # Standard Weyl integrals from relative-root order comparisons -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open BlockOrders Filter _root_.Topology

universe u v
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false

section
variable {H : Type u} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
  [NonarchimedeanGroup H] [T2Space H] {K : OpenSubgroup H} {b : ℕ+} {k N : ℕ}
  {X Y : Series.{u,v,0} (Parameters b k) K} {labels : Fin N → Coordinate b k} {s t : Fin N → ℤ}

/-- Every strict ray with a fixed shift eventually enters this region. -/
def ContainsRays (labels : Fin N → Coordinate b k) (s t : Fin N → ℤ)
    (U : Set (Parameters b k)) : Prop :=
  ∀ x : Parameters b k, (∀ i j, Crossing s t i j →
    ((labels j).weight x).re < ((labels i).weight x).re) →
    ∀ y : Parameters b k, ∀ᶠ j : ℕ in atTop, j • x + y ∈ U

/-- Separate the open convergence region from the scalar denominator. -/
def RayChamber (labels : Fin N → Coordinate b k) (s t : Fin N → ℤ)
    (X : Series.{u,v,0} (Parameters b k) K) (Ω : Set (unramifiedCharacters X.ν))
    (d : unramifiedRegularFunctions X.ν) : Prop :=
  ∃ U : Set (Parameters b k), IsOpen U ∧ ContainsRays labels s t U ∧
    ∀ p, X.χ p ∈ Ω ↔ p ∈ U ∧ d.val (X.χ p) ≠ 0

variable (J : X.WeylChange Y)
  [MeasurableSpace J.w.pullback.N] [BorelSpace J.w.pullback.N]
  [MeasurableSpace (X.D.N.subgroupOf J.w.pullback.N)]
  [BorelSpace (X.D.N.subgroupOf J.w.pullback.N)]
  [MeasurableSpace (QuotientSpace (U := X.D.N) J.w.pullback.N)]
  [BorelSpace (QuotientSpace (U := X.D.N) J.w.pullback.N)]
  (vol : Measure (QuotientSpace (U := X.D.N) J.w.pullback.N))
  [IsLocallyFiniteMeasure vol] [vol.IsOpenPosMeasure]
  (mu : Measure J.w.pullback.N) (muI : Measure (X.D.N.subgroupOf J.w.pullback.N))
  [IsHaarMeasure mu] [mu.Regular] [IsMulRightInvariant mu]
  [IsHaarMeasure muI] [muI.Regular] [IsMulRightInvariant muI]
  (compat : QuotientIntegration.IsCompatible (X.D.N.subgroupOf J.w.pullback.N) mu muI vol)
  (closed : IsClosed (X.D.M : Set H)) (hX : X.EntireTwists)
  (reg : ∃ Ω : Set (unramifiedCharacters X.ν), IsOpen Ω ∧ (∃ p, X.χ p ∈ Ω) ∧
    ContainsRays labels s t (X.χ ⁻¹' Ω) ∧
    FullRegion X.D.split X.D.closed J.w.pullback.split J.w.pullback.closed
      K X.compact X.closed J.closed X.iwasawa J.iwasawa X.projection J.projection
      vol mu muI compat closed X.A X.ν X.continuous Ω)
  (a d : unramifiedRegularFunctions X.ν) (hd : ∃ p, d.val (X.χ p) ≠ 0)

private def fromRays : X.IntegralData Y := by
  have hs := reg.choose_spec
  have chamber := hX.meets closed hs.1 hs.2.1 d hd
  have sub := FullRegion.restrict X.ν X.continuous hs.2.2.2 le_rfl
    (Δ := reg.choose ∩ {z | d.val z ≠ 0}) (fun _ hz => hz.1)
  exact Series.IntegralData.ofFull J hX chamber.choose chamber.choose_spec sub.src sub.tgt
    vol mu muI compat closed sub.sq sub.full sub.rat a d (fun z => z.property.2)

private theorem fromRays_chamber :
    RayChamber labels s t X (fromRays J vol mu muI compat closed hX reg a d hd).Ω d :=
  ⟨_, reg.choose_spec.1.preimage (hX.continuous closed), reg.choose_spec.2.2.1, fun _ => Iff.rfl⟩

end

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

local notation "X₀" => Valuations.pointSeries r δ d c K hK hP hPK hr π

variable {r r' δ} {labels : Fin N → Coordinate b k} {s t : Fin N → ℤ}
  {ρ : MatrixRepresentation G (Fin N)} [Mono ρ.hom.hom]
  (D : OrderedDiagonalBlocks r r' labels δ s t ρ) (e : Fin k → ℝ) (step : DiagramStep labels e s t)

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
private theorem orderedMeets :
    ∃ Ω : Set (unramifiedCharacters (X₀).ν), IsOpen Ω ∧ (∃ x, (X₀).χ x ∈ Ω) ∧
      ContainsRays labels s t ((X₀).χ ⁻¹' Ω) ∧
      FullRegion d c d' c' K hK hP hP' hPK hP'K hr hr' vol mu muI compat
        (isClosed_parabolicLeviPointSubgroup r) π (X₀).ν (X₀).continuous Ω := by
  subst Y Z
  let := (isClosed_parabolicLeviPointSubgroup r).locallyCompactSpace
  let h := Valuations.rational_kernel r δ
  let B₀ := weylInducedCharacterForm r.isCompatible.splitComponent.1.isSplitSubtorus.1
    r.isCompatible.maximalSplit.isSplitSubtorus.1 r.data.f r.data.i
  obtain ⟨R, _, ho, full⟩ := rationalRegion r r' hG hM hu hu' hQ hv d c d' c'
    K hK hP hP' hPK hP'K hr hr' vol mu muI compat π admissible length
  let Ω := NormList.includeChar h ⁻¹' parabolicPointUnramifiedIntertwiningRegion r B₀ n q z R
  have rays : ContainsRays labels s t ((X₀).χ ⁻¹' Ω) := by
    intro x gap y
    filter_upwards [TemperedIntegral.eventually_region r r' hM hu hQ hv B₀
      (Valuations.onLevi r δ x) (Valuations.onLevi r δ y) (D.strict hM hu hQ hv x gap) R] with j hj
    change Valuations.onLevi r δ (j • x + y) ∈ parabolicPointUnramifiedIntertwiningRegion r B₀ n q z R
    rwa [Valuations.onLevi_ray]
  obtain ⟨x,_,gap⟩ := step.gap labels e
  obtain ⟨j,hj⟩ := (rays x gap 0).exists
  exact ⟨Ω, ho.preimage (NormList.continuous_includeChar h), ⟨j • x + 0,hj⟩, rays,
    FullRegion.restrict (X₀).ν (X₀).continuous full h (fun _ hz => hz)⟩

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
def OrderedDiagonalBlocks.integral : (X₀).IntegralData B :=
  @fromRays _ _ _ _ _ _ K b k N X₀ B labels s t J mN bN mI bI mQ bQ
    vol finiteVol posVol mu muI haar reg right haarI regI rightI compat
    (isClosed_parabolicLeviPointSubgroup r)
    ((Valuations.rational r δ).entireTwists src hP (isClosed_parabolicLeviPointSubgroup r)
      hr hK hPK π)
    (orderedMeets hG hM hu hu' hQ hv d c K hK hP hPK hr π admissible length D e step eqP eqU
      J.w.pullback.split J.w.pullback.closed J.closed J.iwasawa J.projection vol mu muI compat)
    num den hd

local notation "I₀" => OrderedDiagonalBlocks.integral hG hM hu hu' hQ hv d c K hK hP hPK hr π
  admissible length D e step J eqP eqU vol mu muI compat num den hd

theorem OrderedDiagonalBlocks.integral_change : (I₀).change = J := rfl

theorem OrderedDiagonalBlocks.integral_measure (w : (I₀).Ω) : ((I₀).J w).ν = vol := rfl

theorem OrderedDiagonalBlocks.integral_scalar (w : (I₀).Ω) :
    (I₀).scalar w = num.val w.val / den.val w.val := rfl

theorem OrderedDiagonalBlocks.integral_nonzero (w : (I₀).Ω) : den.val w.val ≠ 0 := w.property.2

theorem OrderedDiagonalBlocks.integral_chamber : RayChamber labels s t (X₀) (I₀).Ω den :=
  @fromRays_chamber _ _ _ _ _ _ K b k N X₀ B labels s t J mN bN mI bI mQ bQ
    vol finiteVol posVol mu muI haar reg right haarI regI rightI compat
    (isClosed_parabolicLeviPointSubgroup r)
    ((Valuations.rational r δ).entireTwists src hP (isClosed_parabolicLeviPointSubgroup r)
      hr hK hPK π)
    (orderedMeets hG hM hu hu' hQ hv d c K hK hP hPK hr π admissible length D e step eqP eqU
      J.w.pullback.split J.w.pullback.closed J.closed J.iwasawa J.projection vol mu muI compat)
    num den hd

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
