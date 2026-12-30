import Langlands.Endoscopy.CoTempered.FlagSingle

/-! # Coupling the two long images to the outer rational integral -/

noncomputable section
open MeasureTheory Filter _root_.Topology
open scoped NNReal ENNReal
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining

universe g r
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

variable {G : Type g} [Group G] [TopologicalSpace G]

/-- Normalize the common radical measure at the conjugated compact open.
No invariance of the compact under the lift is required. -/
theorem radicalHaar [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (N : Subgroup G) [MeasurableSpace N] [BorelSpace N] (hN : IsClosed (N : Set G))
    (w : G) (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (c : ℝ≥0) (hc : c ≠ 0) :
    ∃ μ : Measure N, μ.IsHaarMeasure ∧ μ {u : N | w⁻¹ * (u : G) * w ∈ K} = c := by
  let := hN.locallyCompactSpace
  let U : Set N := {u : N | w⁻¹ * (u : G) * w ∈ K}
  have ho : IsOpen U := K.isOpen.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  have hk : IsCompact U := by
    let e := (Homeomorph.mulLeft w⁻¹).trans (Homeomorph.mulRight w)
    exact hN.isClosedEmbedding_subtypeVal.isCompact_preimage (e.isCompact_preimage.mpr hK)
  let T : TopologicalSpace.PositiveCompacts N := ⟨⟨U,hk⟩,by
    change (interior U).Nonempty
    rw [ho.interior_eq]
    exact ⟨1, by change w⁻¹ * ((1 : N) : G) * w ∈ K; simp⟩⟩
  refine ⟨c • Measure.haarMeasure T, Measure.IsHaarMeasure.smul _
    (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top, ?_⟩
  change (c • Measure.haarMeasure T) (T : Set N) = _
  rw [Measure.smul_apply, Measure.haarMeasure_self, ENNReal.smul_def, smul_eq_mul, mul_one]

namespace UpperSeries
variable [NonarchimedeanGroup G] [LocallyCompactSpace G] {K : OpenSubgroup G}
  {b : ℕ+} {k : ℕ} (U : UpperSeries.{g,r} b k K) (e : Fin k → ℝ)
  (A : Series.{g,r,0} (Parameters 1 0) K) (w : Lift A.D A.D)

/-- Both long factorizations in fixed outer coordinates. The middle
identification is independent of the choice of maximal operator. -/
structure Columns where
  left : Image (U.P₁.onLine e) (U.P₀.onLine e) A.singleLine (fun s => U.long (exponents b e s))
  right : Image (U.wP₁.onLine e) (U.wP₀.onLine e) (A.singleLine.translate w)
    (fun s => U.long' (exponents b e s))
  atOne : ((U.wP₁.onLine e).induced 0).act.Equiv ((U.P₁.onLine e).induced 0).act

variable {U e A w} {c : ℝ≥0}

def Columns.images (L : U.Columns e A w) (S : A.Single w c) : U.Images e where
  I := A.singleLine
  w := w
  left := L.left
  right := L.right
  maximal := S.op
  atOne := L.atOne

end UpperSeries
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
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
  {Z : Series.{u,v,0} (Parameters 1 0) C.K} {w₀ : Lift Z.D Z.D} {c : ℝ≥0}
  (L : H.diagram.upper.Columns e Z w₀) (S : Z.Single w₀ c)
  (ψ : SelfDualMeasure X.F (baseExtension X.F) X.ψF)
  {d : ℕ} (τ : LRep nonarchimedean (weilSubgroup X.F (baseExtension X.F)) d)
  (inv : rationalPoints G → InversionFields X.ψF)

local notation "Y" => H.diagram

/-- Once the two long images have been identified, the analytic tests
in the initial chamber reduce to the two individual multipliers. -/
def singleComparison
    (hP : Z.D.P = (Dynamic.parabolic (B.scale e 0 1)).rationalPoints)
    (hM : Z.D.M = (Dynamic.centralizer (B.scale e 0 1)).rationalPoints)
    (hU : Z.D.N = (Dynamic.unipotent (B.scale e 0 1)).rationalPoints)
    (hw : w₀.rep = D.g)
    (R : Subring F) (hK : ∀ x, x ∈ C.K ↔ integralEntries R (ρ.rationalMatrix x) ∧ integralEntries R (ρ.rationalMatrix x⁻¹))
    (mass : c = H.base.mass)
    (same : ∀ v, L.left.value v = L.right.value v)
    (reg : Z.singleLine.RegularMap (Z.singleLine.translate w₀) S.op) (x : ℂ)
    (initial : ∀ᶠ s in 𝓝 x,
      let α := X.maximalMultiplier ψ τ (inv D.g) s
      let β := X.refinedMultiplier ψ τ (inv D.g) s
      let z := (Y).P₀.χ (exponents X.b e s)
      α ≠ 0 → β ≠ 0 → z ∈ (Y).bottom.Ω ∧ H.base.num.val z / H.base.den.val z = β ∧
        ∃ h : Z.singleLine.χ s ∈ S.integral.Ω, S.integral.scalar ⟨_,h⟩ = α) :
    UpperSeries.Images.Comparison.{u,v,z,v,v} X (L.images S) := by
  have hμ := radicalHaar (L.images S).I.D.N (L.images S).I.D.closed
    D.g C.K C.compact H.base.mass H.base.nonzero
  let ν := hμ.choose
  have : ν.IsHaarMeasure := hμ.choose_spec.1
  refine H.rationalComparison (L.images S) ν ψ τ inv hP hM hU hw R hK hμ.choose_spec.2
    same S.cleared reg x ?_
  filter_upwards [initial] with s hs
  dsimp only
  intro ha hb
  obtain ⟨hz,hβ,h,hα⟩ := hs ha hb
  obtain ⟨I,hI,hf⟩ := S.eval s h
  rw [mass] at hI
  refine ⟨hz,hβ,I,hI,?_⟩
  intro f
  exact (hf f 1).trans (congrArg (fun a : ℂ => a • (I.weyl f).1.1 1) hα)

attribute [local instance] Wing.affine
variable (W : Wing B e) (δ : rationalCharacters W.M)
  (σ : SmoothRep.{0,u,v} ℂ (rationalPoints W.M))
  (E : Wing.Edge W D hG δ σ C) (ha : σ.IsAdmissible) (hl : σ.HasFiniteLength)

local notation "Z₀" => (Wing.node W hG δ σ).series C
local notation "w₁" => Wing.lift W D hG δ σ C
local notation "S₁" => Wing.single W D hG δ σ C E ha hl

/-- The diagram with the outer and refined parabolics both obtained
from the common split torus. The two input fractions are evaluated
on their respective character spaces. -/
def wingComparison
    (Q : H.diagram.upper.Columns e (Z₀) (w₁))
    (R : Subring F) (hK : ∀ x, x ∈ C.K ↔
      integralEntries R (ρ.rationalMatrix x) ∧ integralEntries R (ρ.rationalMatrix x⁻¹))
    (mass : E.data.mass = H.base.mass)
    (same : ∀ v, Q.left.value v = Q.right.value v)
    (reg : (Z₀).singleLine.RegularMap ((Z₀).singleLine.translate (w₁)) (S₁).op)
    (x : ℂ)
    (initial : ∀ᶠ s in 𝓝 x,
      let α := X.maximalMultiplier ψ τ (inv D.g) s
      let β := X.refinedMultiplier ψ τ (inv D.g) s
      let z := (Y).P₀.χ (exponents X.b e s)
      let y := (Z₀).singleLine.χ s
      α ≠ 0 → β ≠ 0 → z ∈ (Y).bottom.Ω ∧ H.base.num.val z / H.base.den.val z = β ∧
        y ∈ (S₁).integral.Ω ∧ E.data.num.val y / E.data.den.val y = α) :
    UpperSeries.Images.Comparison.{u,v,z,v,v} X (Q.images (S₁)) := by
  refine H.singleComparison Q (S₁) ψ τ inv (Wing.flag W hG δ σ C)
    (Wing.levi_eq W hG δ σ C) (Wing.radical W hG δ σ C) rfl R hK mass same reg x ?_
  filter_upwards [initial] with s hs
  dsimp only
  intro hα hβ
  obtain ⟨hz,hb,hy,hm⟩ := hs hα hβ
  exact ⟨hz,hb,hy,(Wing.scalar W D hG δ σ C E ha hl ⟨_,hy⟩).trans hm⟩

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
