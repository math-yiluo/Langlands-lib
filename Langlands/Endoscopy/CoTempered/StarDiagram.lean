import Langlands.Endoscopy.CoTempered.ClassicalDiagram
import Langlands.Endoscopy.CoTempered.SelectedApplication
import Langlands.Endoscopy.CoTempered.SortedModel
import Langlands.Endoscopy.CoTempered.HighlyNonTemperedStar
import Langlands.Endoscopy.CoTempered.StarScalar

/-! # The two paths at a specified highly non-tempered summand -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open MainDiagram GenericIntertwining PairedExtension MeasureTheory Induction.BinaryTensor
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open Langlands.Endoscopy.LocalFactor
open scoped Classical

universe u g r i o t v k a l w h j m n
section
variable {X : StarData.{u,g,r,i,o}} {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    {ρ : Λ} (H : HNTRealization X S ρ)

/-- The positive factors in the actual order of the chosen standard module. -/
abbrev HNTRealization.orderedGL := FiniteTensor.external fun j =>
  ((S.linear (S.size (H.induced.seg j))).model (S.delta (H.induced.seg j))).representation

/-- Splitting of the zero-exponent factor of the sorted induction. -/
structure StarMiddle where
  Y : SmoothRep.{0,g,r} ℂ X.residual.group.X
  ι : X.τ.representation.IntertwiningMap Y.representation
  pr : Y.representation.IntertwiningMap X.τ.representation
  split : Function.LeftInverse pr ι
  even : Even X.b → Function.Surjective ι
  smooth : IsSmooth (external H.orderedGL Y.representation)

variable {H}

/-- Form the sorted model on the standard induction in the realization. -/
def StarMiddle.model (E : StarMiddle H) : SortedModel X where
  H := ∀ j, (S.linear (S.size (H.induced.seg j))).X
  U := _
  ρ := H.orderedGL
  P := H.induced.model
  standard := H.equiv
  Y := E.Y
  smooth := E.smooth
  ι := E.ι
  pr := E.pr
  split := E.split

end

section
variable {X : StarData.{u,g,max g r,i,o}} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {ρ : Λ}

/-- The actual column, sorted operator, and the Jacquet and reordering inputs
for identifying the image of the selected standard module. -/
structure StarColumn (H : HNTRealization X S ρ) (paired : X.I.act.IntertwiningMap X.I.act) where
  middle : StarMiddle H
  decomp : middle.model.Decomposition
  column : Column middle.model.P₂ X.I
  trivial : ∀ p ∈ decomp.pieces, p.op.selfMap = 1
  even : Even X.b → decomp.mid = 1
  odd : ¬ Even X.b → ∀ x, decomp.mid (middle.ι x) = X.residualValue • middle.ι x
  Q : Parabolic X.G
  opposite : Subgroup X.G
  jacquet : (decomp.maps column paired).JacquetData Q opposite
  reorder : (decomp.maps column paired).Reordering column Q opposite
  factors : HaveSameJordanHolderFactors (Rep.of middle.model.P₂.act) (Rep.of column.P₁.act)

abbrev StarColumn.maps {H : HNTRealization X S ρ} {paired : X.I.act.IntertwiningMap X.I.act}
    (C : StarColumn H paired) := C.decomp.maps C.column paired

end

/-- Fields for the diagram theorem at this particular operator and column.
They refer to the original packet system, including its GL block image,
and the analytic families on the two sides of the diagram. -/
def StarPaths {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    (G : Index (Quadratic V)) (ψ : G.Param) (p : (L.table G.extension).Presentation (G.key ψ))
    {X : StarData.{u,g,r,i,o}} [NonarchimedeanGroup X.G] [SecondCountableTopology X.G]
    (K : StarKeyData X (L.table G.extension) p) (M : StarMaps X) : Prop :=
  let B := L.table G.extension
  X.factors.ResidualDual ∧
  ∃ (Y : Index (Quadratic V)) (hy : Y.extension = G.extension) (ψ₁ : Y.Param),
    BlockImage B (p.gl K.j) Y hy ψ₁ ∧
    let D := L.transfer Y.extension
    let y := Y.key ψ₁
    let l := (B.packet p.residual).toSupport K.inducingOcc
    weight B p.residual l ≠ 0 ∧
    ∃ (A : Model B p.residual X.ambient.group (D.gl y).glGroup (D.gl y).rep) (S : Standard D y),
      ReflectionIdentity D y A ∧ Function.Injective (A.op l).normalized ∧
      ∃ (F : ℂ → Fiber.{g,r} X.G) (H : Charts F) (J : ∀ s, (F s).Bottom)
        (e : (F 0).Identification) (T : Type j) (_ : AddCommGroup T) (_ : Module ℂ T)
        (q₀ : T →ₗ[ℂ] (B.group p.residual).model l.val)
        (C : PairedModels e A l S q₀)
        (s : M.P₂.act.Equiv (F 0).P₂.act) (z : X.I.act.Equiv (F 0).I.act),
        (∀ f, s (M.top f) = e.top (s f)) ∧
        (∀ f, z (M.vertical f) = (F 0).left.vertical (s f)) ∧
        (∀ f, C.source (z (M.paired f)) = A.paired l (C.source (z f))) ∧
        H.Regular ∧ Nonempty (UpperLine.{g,r,w} X.factors.b F J) ∧
        ∃ (P Q : Parabolic X.G) (w₂ : Lift P Q) (U : Type h) (_ : AddCommGroup U) (_ : Module ℂ U)
          (_ : MeasurableSpace w₂.domain) (Z : Reordering w₂ U) (ν : Measure w₂.domain) (b : ℂ → ℂ),
          IsClosed (P.M : Set X.G) ∧ Z.Converges ν b ∧ Z.Regular ∧ Nonempty (e.ReorderModels Z) ∧
          ∃ (P L₀ N₀ : Subgroup X.G) (O : OuterParabolic P L₀ N₀) (R : Reflection O)
            (M₀ : Type g) (_ : Group M₀) (_ : TopologicalSpace M₀) (P₀ : ParabolicModel X.G M₀)
            (w₀ : P₀.Lift) (I : X.G → InversionFields X.factors.ψF)
            (μ : SelfDualMeasure X.factors.F (baseExtension X.factors.F) X.factors.ψF)
            (n₂ : ℕ) (τ₂ : LRep nonarchimedean
              (weilSubgroup X.factors.F (baseExtension X.factors.F)) n₂),
            A.w.rep = R.w ∧ w₀.rep = R.w ∧
            Nonempty (IntegralLine.{g,r,m,n} R H J
              (X.factors.maximalMultiplier μ τ₂ (I R.w))
              (X.factors.refinedMultiplier μ τ₂ (I R.w)))

/-- Derive both the scalar criterion and the inputs to the action on the
selected summand using the same paired map in both applications. -/
def StarDiagramStatement : Prop :=
  SelectedApplicationStatement.{u,g,r,i,o} →
  SelectedStandardStatement.{u,g,max g r,i,o,max g r} →
  ClassicalDiagramStatement.{u,g,max g r,i,o,t,v,k,a,w,h,j,m,n} →
  StarScalarStatement.{u,g,max g r,i,o} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    (G : Index (Quadratic V)) (ψ : G.Param), L.PacketInput G →
    ∀ (p : (L.table G.extension).Presentation (G.key ψ)) (N : p.Counts) (y : N.Occ)
      {X : StarData.{u,g,max g r,i,o}} [NonarchimedeanGroup X.G] [SecondCountableTopology X.G]
      (K : StarKeyData X (L.table G.extension) p) {Λ : Type l}
      {S : StandardModules.{g,max g r,l} Λ} {ρ : Λ} {H : HNTRealization X S ρ}
      {paired : X.I.act.IntertwiningMap X.I.act} (C : StarColumn H paired),
      StarAt (L.ops G.extension) p N y K C.maps →
      StarPaths.{u,g,max g r,i,o,t,v,k,a,w,h,j,m,n} L G ψ p K C.maps →
      C.maps.Specialization ∧ Commutes C.maps.top paired C.maps.vertical X.factors.ratio ∧
        (C.maps.Acts ↔ X.Equation) ∧ (X.Equation → StarTest C.maps)

end Langlands.Endoscopy.CoTempered
