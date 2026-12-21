import Langlands.Endoscopy.CoTempered.MixedSpecialization
import Langlands.Endoscopy.CoTempered.MatchedReorder

/-! # Applying the mixed comparison to the marked column -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Mixed
open GenericIntertwining PairedExtension MeasureTheory
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open scoped Classical

universe u g r i o t v k a l j m n

set_option maxHeartbeats 2000000 in
/-- The analytic inputs on a prescribed compact diagram. Both long images
and all four products use the same family of mixed exponents. -/
def MixedFamily {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {K : OpenSubgroup G} (D : WeylDiagram.{g,r} K)
    (w : G) (X : StarFactors.{u}) : Prop :=
  ∃ (c : ℕ) (e : Fin c → ℝ) (Y : UpperSeries.{g,r} X.b c K)
    (H : Y.Presentations e) (J : Y.Images e) (g₀ : Parameters X.b c → ℂ),
    J.diagram = D ∧ AnalyticOnNhd ℂ g₀ Set.univ ∧ (∃ p, g₀ p ≠ 0) ∧
    (∀ p, (∀ i, (p i).re = 0) → g₀ p ≠ 0 →
      H.common p * poles (H.roots.map Euler.factor) p ≠ 0 →
      Nonempty (Y.rectangle p).FourProducts) ∧
    ∃ (P L N : Subgroup G) (O : OuterParabolic P L N) (R : Reflection O)
      (_ : MeasurableSpace N) (_ : BorelSpace N)
      (_ : MeasurableSpace R.maximalDomain) (_ : BorelSpace R.maximalDomain)
      (_ : MeasurableSpace R.refinedDomain) (_ : BorelSpace R.refinedDomain)
      (μN : Measure N) (_ : μN.IsHaarMeasure)
      (μ : SelfDualMeasure X.F (baseExtension X.F) X.ψF)
      (d : ℕ) (T : LRep nonarchimedean (weilSubgroup X.F (baseExtension X.F)) d)
      (I : G → InversionFields X.ψF),
      J.w.rep = w ∧ w = R.w ∧ Y.P₀.D.M = R.fine.M ∧ IsClosed (R.fine.M : Set G) ∧
      J.I.ClearedValues (J.I.translate J.w) J.maximal ∧
      J.I.RegularMap (J.I.translate J.w) J.maximal ∧ Function.Injective (J.maximal 0) ∧
      let a := X.maximalMultiplier μ T (I R.w)
      let b := X.refinedMultiplier μ T (I R.w)
      ∃ U : Set ℂ, IsOpen U ∧ U.Nonempty ∧
        ∀ s ∈ U, a s ≠ 0 → b s ≠ 0 →
          ∃ C : ChamberCoordinates.{g,r,m,n} J.diagram R s, C.Realizes μN (J.bottom s) (a s) (b s)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 4000000 in
/-- Apply the mixed family to the selected column. A single pair of
reordering integrals serves both selection and naturality. -/
def MarkedMixedStatement : Prop :=
  MixedSpecializationStatement.{u,g,max g r,m,n} →
  NormalizedProductOnStatement.{g,max g r} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    (G : Index (Quadratic V)) (ψ : G.Param), L.PacketInput G →
    ∀ (p : (L.table G.extension).Presentation (G.key ψ))
      {X : StarData.{u,g,max g r,i,o}} [NonarchimedeanGroup X.G] [SecondCountableTopology X.G]
      (K : StarKeyData X (L.table G.extension) p) (paired : X.I.act.IntertwiningMap X.I.act)
      (Y : Index (Quadratic V)) (ψ₁ : Y.Param)
      {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {ρ : Λ} {H : HNTRealization X S ρ}
      (middle : StarMiddle H) {Q : Parabolic X.G} {C : middle.model.Refined Q}
      (E : RefinedCompact L K paired Y ψ₁ C),
      X.factors.ResidualDual → MixedFamily.{u,g,max g r,m,n} E.F E.M.w.rep X.factors →
      (∀ p ∈ E.decomp.pieces, p.op.selfMap = 1) →
      (Even X.b → E.decomp.mid = 1) →
      (¬ Even X.b → ∀ x, E.decomp.mid (middle.ι x) = X.residualValue • middle.ι x) →
      ∀ opposite : Subgroup X.G, E.maps.JacquetData Q opposite →
      ∀ {P : Parabolic X.G} {w : Lift C.F P} [MeasurableSpace w.domain] [BorelSpace w.domain]
        (J : MatchedReorder w C.π) (M : E.identification.ReorderModels J.family),
        M.source = E.fine → IsClosed (C.F.M : Set X.G) →
        ReorderingFlags.{u,g} w Q.P opposite →
        HaveSameJordanHolderFactors (Rep.of middle.model.P₂.act) (Rep.of E.column.P₁.act) →
        ∀ hy : Y.extension = G.extension, BlockImage (L.table G.extension) (p.gl K.j) Y hy ψ₁ →
        weight (L.table G.extension) p.residual (inducingClass L K) ≠ 0 →
        ReflectionIdentity (L.transfer Y.extension) (Y.key ψ₁) E.M →
        ∀ {T : Type j} [AddCommGroup T] [Module ℂ T]
          (q₀ : T →ₗ[ℂ] ((L.table G.extension).group p.residual).model (inducingClass L K).val),
          E.F.Slices E.maximal E.S q₀ →
          E.maps.Specialization ∧ (E.maps.Acts ↔ X.Equation) ∧ (X.Equation → StarTest E.maps) ∧
          ∃ B : ∀ s, (E.F.compact.fiber s).Bottom,
            ClassicalConclusion E.maps E.F.compact.charts B E.identification

end Langlands.Endoscopy.CoTempered.MainDiagram
