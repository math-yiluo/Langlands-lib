import Langlands.Endoscopy.CoTempered.RefinedPaths
import Langlands.Endoscopy.CoTempered.ResidualDuality
import Langlands.Endoscopy.CoTempered.StarTests
import Langlands.Endoscopy.CoTempered.PacketStage

/-! # Maximal and refined intertwiners at a marked packet occurrence -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MainDiagram
open GenericIntertwining PairedExtension MeasureTheory Induction.BinaryTensor
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open Langlands.Endoscopy.LocalFactor
open scoped Classical
universe u g r i o t v k a l w h j m n

section
variable {V : Type t} [Group V] [TopologicalSpace V] {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
    {G : Index (Quadratic V)} {ψ : G.Param} {p : (L.table G.extension).Presentation (G.key ψ)}
    {X : StarData.{u,g,max g r,i,o}} [NonarchimedeanGroup X.G] [SecondCountableTopology X.G]
    {K : StarKeyData X (L.table G.extension) p} {paired : X.I.act.IntertwiningMap X.I.act}
    {Y : Index (Quadratic V)} {ψ₁ : Y.Param}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {ρ : Λ}
    {H : HNTRealization X S ρ} (middle : StarMiddle H)
    {Q : Parabolic X.G} {C : middle.model.Refined Q} (E : RefinedCompact L K paired Y ψ₁ C)

set_option maxHeartbeats 1800000 in
/-- The specialization tests on the sorted source and the refined reordering integral. -/
def RefinedSelection : Prop :=
  (∀ p ∈ E.decomp.pieces, p.op.selfMap = 1) ∧
  (Even X.b → E.decomp.mid = 1) ∧
  (¬ Even X.b → ∀ x, E.decomp.mid (middle.ι x) = X.residualValue • middle.ι x) ∧
  ∃ opposite : Subgroup X.G, E.maps.JacquetData Q opposite ∧
    ∃ (P : Parabolic X.G) (w : Lift C.F P) (_ : MeasurableSpace w.domain)
      (_ : BorelSpace w.domain) (μ : Measure w.domain) (_ : IsLocallyFiniteMeasure μ)
      (_ : μ.IsOpenPosMeasure)
      (J : (C.F.ind C.π.representation).IntertwiningMap (P.ind (w.act C.π.representation)))
      (e₁ : (E.F.left.P₁.induced 0).act.Equiv (P.ind (w.act C.π.representation))),
      IsClosed (C.F.M : Set X.G) ∧ ReorderingFlags.{u,g} w Q.P opposite ∧
      w.Realizes C.π.representation μ J ∧ ∃ c : ℂ, c ≠ 0 ∧
      (∀ f, e₁ (E.F.left.reorder 0 f) = c • J (E.fine f)) ∧
      HaveSameJordanHolderFactors (Rep.of middle.model.P₂.act) (Rep.of E.column.P₁.act)

set_option maxHeartbeats 1800000 in
/-- Lower and upper paths on the same family of compact models. -/
def RefinedAnalytic : Prop :=
  (∃ hy : Y.extension = G.extension, BlockImage (L.table G.extension) (p.gl K.j) Y hy ψ₁) ∧
  ReflectionIdentity (L.transfer Y.extension) (Y.key ψ₁) E.M ∧
  (∃ (T : Type j) (_ : AddCommGroup T) (_ : Module ℂ T)
     (q₀ : T →ₗ[ℂ] ((L.table G.extension).group p.residual).model (inducingClass L K).val),
     Nonempty (E.F.Slices E.maximal E.S q₀)) ∧
  (E.F.compact.fiber 0).AdmissibleSteps ∧ E.F.compact.intermediate.RegularArrows ∧
  ∃ J : ∀ s, (E.F.compact.fiber s).Bottom,
    Nonempty (UpperLine.{g,max g r,w} X.factors.b E.F.compact.fiber J) ∧
    (∃ (P Q' : Parabolic X.G) (w₂ : Lift P Q') (U : Type h) (_ : AddCommGroup U) (_ : Module ℂ U)
      (_ : MeasurableSpace w₂.domain) (Z : Reordering w₂ U) (ν : Measure w₂.domain) (b : ℂ → ℂ),
      IsClosed (P.M : Set X.G) ∧ Z.Converges ν b ∧ Z.Regular ∧ Nonempty (E.identification.ReorderModels Z)) ∧
    ∃ (P' L₀ N₀ : Subgroup X.G) (O : OuterParabolic P' L₀ N₀) (R : Reflection O)
      (I : X.G → InversionFields X.factors.ψF)
      (μ : SelfDualMeasure X.factors.F (baseExtension X.factors.F) X.factors.ψF)
      (n₂ : ℕ) (τ₂ : LRep nonarchimedean (weilSubgroup X.factors.F (baseExtension X.factors.F)) n₂),
      E.M.w.rep = R.w ∧ ∃ w₀ : E.F.left.P₀.model.Lift, w₀.rep = R.w ∧
        Nonempty (IntegralLine.{g,max g r,m,n} R E.F.compact.charts J
          (X.factors.maximalMultiplier μ τ₂ (I R.w)) (X.factors.refinedMultiplier μ τ₂ (I R.w)))
end

/-- Refined geometric data at a key with an arbitrary proof of its field equality. -/
def StarRefinedAt {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) {K : Option (Quadratic V)} {x : Key K}
    {p : (L.table K).Presentation x} {X : StarData.{u,g,max g r,i,o}}
    (T : StarKeyData X (L.table K) p) {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {ρ : Λ} (H : HNTRealization X S ρ) (paired : X.I.act.IntertwiningMap X.I.act) : Prop := by
  letI := X.nonarchimedean
  cases x with
  | mk G eq ψ =>
    subst K
    exact ∃ (_ : SecondCountableTopology X.G) (Y : Index (Quadratic V)) (ψ₁ : Y.Param)
      (middle : StarMiddle H) (Q : Parabolic X.G) (C : middle.model.Refined Q)
      (E : RefinedCompact L T paired Y ψ₁ C),
      RefinedSelection middle E ∧ RefinedAnalytic.{u,g,r,i,o,t,v,k,a,l,w,h,j,m,n} middle E

/-- The specializations at the two parabolics use the same column and paired map. -/
def StarRefinedStatement : Prop :=
  OneBlockStatement.{t,v,k,i,g,max g r,o,a} → ResidualDualityStatement.{u,g,max g r,i,o,t,v,k} →
  DiagramRegularityStatement.{g,max g r} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    {K : Option (Quadratic V)} {x : Key K} {p : (L.table K).Presentation x}
    {X : StarData.{u,g,max g r,i,o}} {T : StarKeyData X (L.table K) p}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {N : p.Counts} {y : N.Occ}
    (M : StarMarked (L.ops K) S T N y) (paired : X.I.act.IntertwiningMap X.I.act),
    HEq paired ((L.ops K).blockOp p T.one T.j p.flipAll
      (((L.table K).packet p.residual).toSupport y.1)).selfMap →
    PacketCoordinates.Normalized (L.ops K) p → ((L.table K).packet p.residual).MultiplicityFree →
    StarRefinedAt.{u,g,r,i,o,t,v,k,a,l,w,h,j,m,n} L T M.hnt paired →
    ∃ C : StarColumn M.hnt paired, StarPathsAt.{u,g,max g r,i,o,t,v,k,a,w,h,j,m,n} L p T C.maps

end Langlands.Endoscopy.CoTempered
