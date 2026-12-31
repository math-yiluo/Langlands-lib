import Langlands.Endoscopy.CoTempered.FlagScales
import Langlands.Endoscopy.CoTempered.MaximalRegularity

/-! # Identifying the integral of the regular maximal operator -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open MeasureTheory MeasureTheory.Measure Filter _root_.Topology
open GenericIntertwining Plancherel Aubert.General Plancherel.StandardIntertwining
open OrderedSubgroupFactorization Haar QuotientIntegration HarmonicAnalysis.SmoothWeakIntegral
open scoped NNReal ENNReal

universe g r
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency.types false

namespace Mixed.LineChamber

theorem inter {U V : Set ℂ} (h : LineChamber U) (k : LineChamber V) : LineChamber (U ∩ V) := by
  filter_upwards [h,k] with n hn kn
  exact hn.and kn

theorem right (c : ℝ) : LineChamber {s | c < s.re} := by
  obtain ⟨m,hm⟩ := exists_nat_gt c
  filter_upwards [eventually_ge_atTop m] with n hn
  have hc : c < (n : ℂ).re := by
    rw [Complex.natCast_re]
    exact hm.trans_le (by exact_mod_cast hn)
  exact (Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hc)).filter_mono
    nhdsWithin_le_nhds

end Mixed.LineChamber

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [T2Space G] {K : OpenSubgroup G}
  {D : Parabolic G} {w : Lift D D}

namespace StandardIntegral

omit [LocallyCompactSpace G] [T2Space G] in
/-- At an opposite pair the quotient map of the target radical is a homeomorphism. -/
def oppositeChart (h : Disjoint D.N (movedRadical D.N w.rep)) : D.N ≃ₜ w.domain := by
  have he : ∀ a b : D.N, QuotientGroup.rightRel ((movedRadical D.N w.rep).subgroupOf D.N) a b →
      id a = id b := by
    intro a b hab
    rw [QuotientGroup.rightRel_apply] at hab
    exact Subtype.ext (mul_inv_eq_one.mp (Subgroup.disjoint_def.mp h
      (D.N.mul_mem b.property (D.N.inv_mem a.property)) hab)).symm
  exact { toFun := fun n => Quotient.mk _ n
          invFun := Quotient.lift id he
          left_inv := fun _ => rfl
          right_inv := fun q => Quotient.inductionOn q (fun _ => rfl)
          continuous_toFun := continuous_quotient_mk'
          continuous_invFun := continuous_id.quotient_lift he }

omit [LocallyCompactSpace G] [T2Space G] in
theorem opposite_preimage (h : Disjoint D.N (movedRadical D.N w.rep)) :
    {u : D.N | Quotient.mk _ (back w le_rfl u) ∈ orbit w K} =
      {u : D.N | w.rep⁻¹ * (u : G) * w.rep ∈ K} := by
  ext u
  constructor
  · rintro ⟨x,hx,he⟩
    let y : D.N := ⟨w.rep * x.val * w.rep⁻¹, (w.transports_pullback.radical _).mp x.property⟩
    have hy : y = u := (oppositeChart h).injective
      ((chart_mk w x).symm.trans ((congrArg (chart w) he).trans (chart_back w le_rfl u)))
    change w.rep⁻¹ * (u : G) * w.rep ∈ K
    rw [← hy, show w.rep⁻¹ * (y : G) * w.rep = (x : G) by dsimp [y]; group]
    exact hx
  · exact fun hu => ⟨back w le_rfl u,hu,rfl⟩

variable [MeasurableSpace D.N] [BorelSpace D.N] [MeasurableSpace w.domain] [BorelSpace w.domain]

/-- Push the measure of the maximal radical along the actual quotient map. -/
def pushMeasure (w : Lift D D) [MeasurableSpace w.domain] (μ : Measure D.N) : Measure w.domain :=
  μ.map (fun u : D.N => (Quotient.mk _ u : w.domain))

variable {π : SmoothRep.{0,g,r} ℂ D.M} (J : StandardIntegral w π)

omit [T2Space G] [MeasurableSpace D.N] [BorelSpace D.N] in
theorem weyl_unique (closed : IsClosed (D.M : Set G))
    {T : (D.ind π.representation).IntertwiningMap (D.ind (w.act π.representation))}
    (h : w.Realizes π.representation J.measure T) : J.weyl = T := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨F,hF,hi⟩ := J.realizes f g
  exact hi.unique (compactCofinal closed) π.isSmooth
    ((hasWeylIntegral_iff_of_formula F hF).mp (h f g))

variable [SecondCountableTopology G] (μ : Measure D.N) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {c : ℝ≥0}

omit [T2Space G] in
/-- The measure used for the converging integral is independent of the
inducing representation and the exponent. -/
theorem opposite_measure (h : Disjoint D.N (movedRadical D.N w.rep))
    (hc : c ≠ 0) (hj : J.OrbitMass K c)
    (mass : μ {u : D.N | w.rep⁻¹ * (u : G) * w.rep ∈ K} = c) :
    pushMeasure w μ = J.measure := by
  let := D.closed.locallyCompactSpace
  let : SecondCountableTopology D.N := TopologicalSpace.Subtype.secondCountableTopology (D.N : Set G)
  let := J.measurable
  let := J.borel
  refine J.measure_of_mass μ le_rfl (oppositeChart h) (fun _ => rfl) hj.2 (S := orbit w K) ?_ ?_ ?_ ?_
  · exact (isOpen_compactOpenQuotientOrbit _ _).measurableSet
  · rw [hj.1]
    exact ENNReal.coe_ne_zero.mpr hc
  · rw [hj.1]
    exact ENNReal.coe_ne_top
  · rw [opposite_preimage h, mass, hj.1]

end StandardIntegral

namespace LiteralInverse
open StandardIntegral
variable {A : Series.{g,r,0} ℂ K} {a : Lift A.D A.D}
  [SecondCountableTopology G] [MeasurableSpace A.D.N] [BorelSpace A.D.N]
  [MeasurableSpace a.domain] [BorelSpace a.domain]
  {μ : Measure A.D.N} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {f : ℂ → ℂ} {U : Set ℂ}
  {S : ∀ s, (A.induced s).act.IntertwiningMap ((A.translate a).induced s).act}
  {c : ℝ≥0}

/-- On the open chamber, identify the regular continuation with the
normalized integral. The operator at the origin is left untouched. -/
theorem RegularIntegral.agrees (hS : RegularIntegral A a (pushMeasure a μ) f U S)
    (h : Disjoint A.D.N (movedRadical A.D.N a.rep)) (hc : c ≠ 0)
    (mass : μ {u : A.D.N | a.rep⁻¹ * (u : G) * a.rep ∈ K} = c)
    (s : ℂ) (hs : s ∈ U) (I : StandardIntegral a (A.twisted s)) (hi : I.OrbitMass K c)
    (v : (A.induced s).Sec) : S s v = f s • I.weyl v := by
  obtain ⟨T,hT,he⟩ := hS.2.1.integral s hs
  rw [I.opposite_measure μ h hc hi mass] at hT
  have eq := I.weyl_unique A.closedLevi hT
  rw [eq]
  have hv := he v
  rw [inv_inv] at hv
  exact hv

end LiteralInverse
end Langlands.Endoscopy.CoTempered.MainDiagram

namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.UpperSeries
open GenericIntertwining
universe g r
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency.types false
variable {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ} {U : UpperSeries.{g,r} b k K}
  {e : Fin k → ℝ} {A : Series.{g,r,0} (Parameters 1 0) K} {w : Lift A.D A.D}

/-- Keep the regular operator supplied by specialization, including its
value at zero, together with the same long images. -/
abbrev Columns.regularImages (L : U.Columns e A w)
    (T : ∀ s, (A.singleLine.induced s).act.IntertwiningMap
      ((A.singleLine.translate w).induced s).act) : U.Images e where
  I := A.singleLine
  w := w
  left := L.left
  right := L.right
  maximal := T
  atOne := L.atOne

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.UpperSeries

open CategoryTheory AlgebraicGeometry MeasureTheory Filter _root_.Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open Parameter Parameter.LocalKind Langlands.Endoscopy.LocalFactor
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open BlockOrders

universe u v w z
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {X : StarFactors.{z}} {k N : ℕ}
  {labels : Fin N → Coordinate X.b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)
  {Z : Series.{u,v,0} (Parameters 1 0) C.K} {w₀ : Lift Z.singleLine.D Z.singleLine.D} {c : ℝ≥0}
  (L : H.diagram.upper.Columns e Z w₀) (S : Z.Single w₀ c)
  (ψ : SelfDualMeasure X.F (baseExtension X.F) X.ψF)
  {d : ℕ} (τ : LRep nonarchimedean (weilSubgroup X.F (baseExtension X.F)) d)
  (inv : rationalPoints G → InversionFields X.ψF)

local notation "Y" => H.diagram

open LiteralInverse
variable [MeasurableSpace Z.singleLine.D.N] [BorelSpace Z.singleLine.D.N]
  (ν : Measure Z.singleLine.D.N) [ν.IsHaarMeasure]
  [MeasurableSpace w₀.domain] [BorelSpace w₀.domain]

/-- Use a regular continuation on the maximal line. Only the unnormalized
integrals on the intersection of the chambers are extracted from the
one-variable ordered edge. -/
def regularComparison
    (hP : Z.D.P = (Dynamic.parabolic (B.scale e 0 1)).rationalPoints)
    (hM : Z.D.M = (Dynamic.centralizer (B.scale e 0 1)).rationalPoints)
    (hU : Z.D.N = (Dynamic.unipotent (B.scale e 0 1)).rationalPoints)
    (hw : w₀.rep = D.g)
    (R : Subring F) (hK : ∀ x, x ∈ C.K ↔ integralEntries R (ρ.rationalMatrix x) ∧ integralEntries R (ρ.rationalMatrix x⁻¹))
    (mass : c = H.base.mass)
    (same : ∀ v, L.left.value v = L.right.value v)
    (T : ∀ s, (Z.singleLine.induced s).act.IntertwiningMap
      ((Z.singleLine.translate w₀).induced s).act)
    (hm : ν {u : Z.singleLine.D.N | D.g⁻¹ * (u : rationalPoints G) * D.g ∈ C.K} = H.base.mass)
    (t : ℝ) (ht : RegularIntegral Z.singleLine w₀ (StandardIntegral.pushMeasure w₀ ν)
      (X.maximalMultiplier ψ τ (inv D.g)) {s | t < s.re} T)
    (outer : LineChamber {s | Z.singleLine.χ s ∈ S.integral.Ω})
    (lower : LineChamber {s | (Y).P₀.χ (exponents X.b e s) ∈ (Y).bottom.Ω})
    (refined : ∀ s, let z := (Y).P₀.χ (exponents X.b e s)
      H.base.num.val z / H.base.den.val z = X.refinedMultiplier ψ τ (inv D.g) s) :
    UpperSeries.Images.Comparison.{u,v,z,v,v} X (L.regularImages T) := by
  have := hG.connectedSpace
  have : Smooth (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)).X.hom :=
    GeneralLinear.smoothStatement (Fin N) _
  have hc : IsClosedSubgroup ρ := HomImage.isClosedSubgroup_of_mono ρ
  have maxflag := blocks_of_dynamic _ _ _ hc (B.diagonal_wings e) hP hM hU
  have fine := D.blocks hG π C (FlagRanks.Pair.bottom labels e pos inj).source
  have inc := (maxflag.nested fine).1
  have ho : Disjoint Z.D.N (movedRadical Z.D.N w₀.rep) := by
    rw [hw]
    have h := maxflag.position fine ρ.rationalMatrix_injective (w := D.g)
      (matches_bottom (fun i j h => (D.support e i j h).1) (fun i j h => (D.support e i j h).2))
      (matches_bottom_inv (fun i j h => (D.support_inv e i j h).1) (fun i j h => (D.support_inv e i j h).2))
    exact h.2.mono_right (Subgroup.comap_mono inc)
  have : ν.IsMulRightInvariant := H.maximal_rightInvariant (L.regularImages T) inc ν
  have he := lower.common (outer.inter (LineChamber.right t))
  refine H.rationalComparison (L.regularImages T) ν ψ τ inv hP hM hU hw R hK hm same
    ht.1 ht.2.2 he.choose ?_
  filter_upwards [he.choose_spec] with s hs
  dsimp only
  intro _ _
  obtain ⟨I,hI,_⟩ := S.eval s hs.2.1
  rw [mass] at hI
  refine ⟨hs.1,refined s,I,hI,?_⟩
  intro f
  have hn : ν {u : Z.singleLine.D.N | w₀.rep⁻¹ * (u : rationalPoints G) * w₀.rep ∈ C.K} = H.base.mass := by
    rwa [hw]
  exact congrArg (fun v : ((Z.singleLine.translate w₀).induced s).Sec => v.1.1 1)
    (ht.agrees ho H.base.nonzero hn s hs.2.2 I hI f)

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
