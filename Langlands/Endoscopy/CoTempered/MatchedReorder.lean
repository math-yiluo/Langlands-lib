import Langlands.Endoscopy.CoTempered.ReorderIntegral
import Langlands.Endoscopy.CoTempered.StarRefined
import Langlands.Representation.Plancherel.StandardIntertwiningFullDomainTransport

/-! # Reordering both columns at the marked parameter -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Aubert.General MeasureTheory MeasureTheory.Measure Plancherel
open Plancherel.StandardIntertwining Filter _root_.Topology

universe u g r i o t v k a l w j m n
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

section
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {D E : Parabolic G} {w : Lift D E}
  {π : SmoothRep.{0,g,r} ℂ D.M}

/-- Two common-Levi integrals related by the extension on the inducing
representation. The scalar includes both the translation and integral factors. -/
structure MatchedReorder (w : Lift D E) [MeasurableSpace w.domain]
    (π : SmoothRep.{0,g,r} ℂ D.M) where
  τ : Representation ℂ D.M π
  smooth : IsSmooth τ
  Φ : τ.Equiv π.representation
  left : StandardIntegral w π
  right : StandardIntegral w (SmoothRep.of τ smooth)
  same : right.measure = left.measure
  scalar : ℂ
  nonzero : scalar ≠ 0

section
variable [T2Space G] [MeasurableSpace w.pullback.N] [BorelSpace w.pullback.N]
  [MeasurableSpace (D.N.subgroupOf w.pullback.N)] [BorelSpace (D.N.subgroupOf w.pullback.N)]
  [MeasurableSpace (QuotientSpace (U := D.N) w.pullback.N)]
  [BorelSpace (QuotientSpace (U := D.N) w.pullback.N)]
  (src : IsUnimodularModulus D.N D.closed)
  (tgt : IsUnimodularModulus w.pullback.N w.pullback.closed)
  (ν : Measure (QuotientSpace (U := D.N) w.pullback.N))
  [IsLocallyFiniteMeasure ν] [ν.IsOpenPosMeasure]
  (μ : Measure w.pullback.N) (ι : Measure (D.N.subgroupOf w.pullback.N))
  [IsHaarMeasure μ] [μ.Regular] [IsMulRightInvariant μ]
  [IsHaarMeasure ι] [ι.Regular] [IsMulRightInvariant ι]
  (compat : QuotientIntegration.IsCompatible (D.N.subgroupOf w.pullback.N) μ ι ν)
  (closed : IsClosed (D.M : Set G))
  (sq : SquaredModulusCompatibility D.split D.closed w.pullback.split w.pullback.closed)

/-- Use full convergence of the standard integral on the literal pair of
radicals to obtain the operator and its weak integral formula. -/
def StandardIntegral.ofFull (π : SmoothRep.{0,g,r} ℂ D.M)
    (full : domain D.split D.closed w.pullback.N π ν = ⊤) : StandardIntegral w π where
  source := src
  target := tgt
  ν := ν
  op := fullSourceIntertwiner D.split D.closed w.pullback.split w.pullback.closed
    π ν μ ι compat closed sq full
  integral := fullSourceIntertwiner_spec D.split D.closed w.pullback.split w.pullback.closed
    π ν μ ι compat closed sq full

/-- Full convergence is needed only on the original representation. Transport
it to the translated representation using the given Levi equivalence. -/
def MatchedReorder.ofFull [MeasurableSpace w.domain]
    (full : domain D.split D.closed w.pullback.N π ν = ⊤)
    (τ : Representation ℂ D.M π) (smooth : IsSmooth τ) (Φ : τ.Equiv π.representation)
    (c : ℂ) (hc : c ≠ 0) : MatchedReorder w π where
  τ := τ
  smooth := smooth
  Φ := Φ
  left := StandardIntegral.ofFull (w := w) src tgt ν μ ι compat closed sq π full
  right := StandardIntegral.ofFull (w := w) src tgt ν μ ι compat closed sq (SmoothRep.of τ smooth)
    (domain_eq_top_of_equiv D.split D.closed w.pullback.N ν
      (A := π) (B := SmoothRep.of τ smooth) Φ.symm full)
  same := rfl
  scalar := c
  nonzero := hc

end

namespace MatchedReorder
variable [MeasurableSpace w.domain] (J : MatchedReorder w π)

/-- The specialization is already in the convergence region. Use the
constant auxiliary family for the naturality test at this one point. -/
def family : Reordering w π where
  π _ := π.representation
  τ _ := J.τ
  Φ _ := J.Φ
  left _ := J.scalar • J.left.weyl
  right _ := J.scalar • J.right.weyl

theorem converges [BorelSpace w.domain] :
    J.family.Converges J.left.measure (fun _ => J.scalar) := by
  refine ⟨0, Eventually.of_forall fun _ => ⟨π.isSmooth, J.left.weyl, J.right.weyl,
    J.left.realizes, ?_, fun _ => rfl, fun _ => rfl⟩⟩
  rw [← J.same]
  exact J.right.realizes

theorem regular : J.family.Regular := by
  intro f
  refine ⟨fun _ => f, rfl, fun x l => ?_⟩
  have h (c : ℂ) : MeromorphicOn (fun _ : ℂ => c) Set.univ ∧
      ContinuousAt (fun _ : ℂ => c) 0 :=
    ⟨fun _ _ => analyticAt_const.meromorphicAt, continuousAt_const⟩
  have hp := h (l (E.eval _ (J.family.first 0 f) x))
  have hq := h (l (E.eval _ (J.family.second 0 f) x))
  exact ⟨hp.1, hq.1, hp.2, hq.2⟩

/-- Identify each reordering arrow with a normalized operator. Only the
products of the translation and integral factors need to agree. The extension
is checked on the values of sections, before taking any integrals. -/
def models {F : Fiber.{g,v} G} (e : F.Identification)
    (a : F.P₂.act.Equiv (D.ind π.representation))
    (a' : F.wP₂.act.Equiv (D.ind J.τ))
    (b : F.left.P₁.act.Equiv (E.ind (w.act π.representation)))
    (b' : F.right.P₁.act.Equiv (E.ind (w.act J.τ)))
    (R : SameLeviFamily D.M π.representation) (R' : SameLeviFamily D.M J.τ)
    {κ c κ' c' : ℂ}
    (hl : R D.toLevi w.pullback = c • J.left.sameLevi)
    (hr : R' D.toLevi w.pullback = c' • J.right.sameLevi)
    (sl : κ * c = J.scalar) (sr : κ' * c' = J.scalar)
    (left : ∀ f, b (F.left.reorder f) = w.normalizedOperator π.representation R κ (a f))
    (right : ∀ f, b' (F.right.reorder f) = w.normalizedOperator J.τ R' κ' (a' f))
    (two : ∀ f x, D.eval _ (a (e.atTwo f)) x = J.Φ (D.eval _ (a' f) x))
    (one : ∀ f x, E.eval _ (b (e.atOne f)) x = J.Φ (E.eval _ (b' f) x)) :
    e.ReorderModels J.family where
  source := a
  translatedSource := a'
  target := b
  translatedTarget := b'
  left f := (left f).trans ((J.left.normalized R κ c hl (a f)).trans
    (congrArg (fun z => z • J.left.weyl (a f)) sl))
  right f := (right f).trans ((J.right.normalized R' κ' c' hr (a' f)).trans
    (congrArg (fun z => z • J.right.weyl (a' f)) sr))
  atTwo f := Subtype.ext (Subtype.ext (funext (two f)))
  atOne f := Subtype.ext (Subtype.ext (funext (one f)))

end MatchedReorder
end

open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open PairedExtension
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open Langlands.Endoscopy.LocalFactor

section
variable {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)} {ψ : G.Param}
    {p : (L.table G.extension).Presentation (G.key ψ)}
    {X : StarData.{u,g,max g r,i,o}} [NonarchimedeanGroup X.G] [SecondCountableTopology X.G]
    {K : StarKeyData X (L.table G.extension) p} {paired : X.I.act.IntertwiningMap X.I.act}
    {Y : Index (Quadratic V)} {ψ₁ : Y.Param}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {ρ : Λ}
    {H : HNTRealization X S ρ} (middle : StarMiddle H)
    {Q : Parabolic X.G} {C : middle.model.Refined Q} (E : RefinedCompact L K paired Y ψ₁ C)

set_option maxHeartbeats 3200000 in
/-- Supply the two reordering inputs at the same key. The selected column
uses the left integral and the analytic comparison uses both. -/
theorem RefinedCompact.atKeyOfMatched
    (trivial : ∀ p ∈ E.decomp.pieces, p.op.selfMap = 1)
    (even : Even X.b → E.decomp.mid = 1)
    (odd : ¬ Even X.b → ∀ x, E.decomp.mid (middle.ι x) = X.residualValue • middle.ι x)
    (opposite : Subgroup X.G)
    (jacquet : E.maps.JacquetData Q opposite)
    {P : Parabolic X.G} {w₂ : Lift C.F P}
    [MeasurableSpace w₂.domain] [BorelSpace w₂.domain] (J : MatchedReorder w₂ C.π)
    (M : E.identification.ReorderModels J.family)
    (src : ∀ f, M.source f = E.fine f)
    (closed : IsClosed (C.F.M : Set X.G)) (flags : ReorderingFlags.{u,g} w₂ Q.P opposite)
    (factors : HaveSameJordanHolderFactors (Rep.of middle.model.P₂.act) (Rep.of E.column.P₁.act))
    (hy : Y.extension = G.extension)
    (block : BlockImage (L.table G.extension) (p.gl K.j) Y hy ψ₁)
    (reflection : ReflectionIdentity (L.transfer Y.extension) (Y.key ψ₁) E.M)
    {T : Type j} [AddCommGroup T] [Module ℂ T]
    {q₀ : T →ₗ[ℂ] ((L.table G.extension).group p.residual).model (inducingClass L K).val}
    (slices : E.F.Slices E.maximal E.S q₀)
    (adm : (E.F.compact.fiber 0).AdmissibleSteps) (arrows : E.F.compact.intermediate.RegularArrows)
    (B : ∀ s, (E.F.compact.fiber s).Bottom)
    (upper : Nonempty (UpperLine.{g,max g r,w} X.factors.b E.F.compact.fiber B))
    {P' L₀ N₀ : Subgroup X.G} {O : OuterParabolic P' L₀ N₀} (R : Reflection O)
    (I : X.G → InversionFields X.factors.ψF)
    (μ : SelfDualMeasure X.factors.F (baseExtension X.factors.F) X.factors.ψF)
    {n₂ : ℕ} (τ₂ : LRep nonarchimedean (weilSubgroup X.factors.F (baseExtension X.factors.F)) n₂)
    (same : E.M.w.rep = R.w)
    (integral : ∃ w₀ : E.F.left.P₀.model.Lift, w₀.rep = R.w ∧
      Nonempty (IntegralLine.{g,max g r,m,n} R E.F.compact.charts B
        (X.factors.maximalMultiplier μ τ₂ (I R.w)) (X.factors.refinedMultiplier μ τ₂ (I R.w)))) :
    StarRefinedAt.{u,g,r,i,o,t,v,k,a,l,w,max g r,j,m,n} L K H paired := by
  have sel : RefinedSelection middle E := by
    refine ⟨trivial, even, odd, opposite, jacquet, P, w₂, inferInstance, inferInstance,
      J.left.measure, J.left.measure_finite, J.left.measure_positive, J.left.weyl, M.target,
      closed, flags, J.left.realizes, J.scalar, J.nonzero, ?_, factors⟩
    intro f
    rw [← src]
    exact M.left f
  have ana : RefinedAnalytic.{u,g,r,i,o,t,v,k,a,l,w,max g r,j,m,n} middle E :=
    ⟨⟨hy, block⟩, reflection, ⟨T, inferInstance, inferInstance, q₀, ⟨slices⟩⟩,
      adm, arrows, B, upper,
      ⟨C.F, P, w₂, C.π, inferInstance, inferInstance, inferInstance, J.family, J.left.measure,
        fun _ => J.scalar, closed, J.converges, J.regular, ⟨M⟩⟩,
      P', L₀, N₀, O, R, I, μ, n₂, τ₂, same, integral⟩
  exact ⟨inferInstance, Y, ψ₁, middle, Q, C, E, sel, ana⟩

end
end Langlands.Endoscopy.CoTempered.MainDiagram
