import Langlands.Endoscopy.CoTempered.StarSummand
import Langlands.Endoscopy.CoTempered.PairedDescent
import Langlands.Endoscopy.CoTempered.UpperRectangle
import Langlands.Endoscopy.CoTempered.RawContinuation
import Langlands.Endoscopy.CoTempered.TraceGamma

/-! # The classical diagram with a marked standard summand -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Filter _root_.Topology MeasureTheory GenericIntertwining PairedExtension
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open Langlands.Endoscopy.LocalFactor

universe u g r i o t v k a w h j m n

section
variable {G : Type g} [Group G] [TopologicalSpace G]

/-- An auxiliary family for the upper three levels, with multiplication
on imaginary exponents and continuation to the prescribed affine line. -/
structure UpperLine [IsTopologicalGroup G] (b : ℕ+) (F : ℂ → Fiber.{g,r} G)
    (B : ∀ z, (F z).Bottom) where
  W : Type w
  [group : Group W]
  w₁ : W
  w₂ : W
  u : W
  commute : Commute u w₁
  length : ℕ
  e : Fin length → ℝ
  X : (Sum (Fin b.val) (Fin length) → ℂ) → Rectangle.{g,r} G
  imaginary : ∀ p, (∀ i, (p i).re = 0) → (X p).TemperedValues w₁ w₂ u
  regular : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Rectangle.Continues (fun z => X (through (exponents b e s) z))
  restrict : ∀ᶠ s in 𝓝[≠] (0 : ℂ), X (exponents b e s) = (F s).rectangle (B s)

attribute [instance] UpperLine.group

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
  {P L N : Subgroup G} {O : OuterParabolic P L N}

/-- Haar and quotient measures, convergent realizations of the two raw
integrals and coefficient continuation in the image charts. -/
structure IntegralLine (R : Reflection O) {F : ℂ → Fiber.{g,r} G} (H : Charts F)
    (B : ∀ z, (F z).Bottom) (a b : ℂ → ℂ) where
  closed : IsClosed (R.fine.M : Set G)
  [meas : MeasurableSpace N]
  [borel : BorelSpace N]
  [measM : MeasurableSpace R.maximalDomain]
  [borelM : BorelSpace R.maximalDomain]
  [measR : MeasurableSpace R.refinedDomain]
  [borelR : BorelSpace R.refinedDomain]
  μ : Measure N
  [haar : μ.IsHaarMeasure]
  ν : Measure R.maximalDomain
  ν₀ : Measure R.refinedDomain
  lift : N → R.fine.N
  same : ∀ n, R.Same n (lift n)
  maximal : MeasurePreserving (fun n : N => Quotient.mk _ n) μ ν
  refined : MeasurePreserving (fun n => Quotient.mk _ (lift n)) μ ν₀
  raw : ∀ s, Raw (F s)
  chamber : ∃ z : ℂ, ∀ᶠ s in 𝓝[≠] z, Nonempty ((raw s).Convergent.{g,r,m,n} R ν ν₀)
  regular : H.RawRegular raw
  scales : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (raw s).Multiplied (B s) (a s) (b s)

end

/-- The ratio on the marked diagram, the correction on the image and the
restriction to the selected summand, all with the same value at zero. -/
def ClassicalConclusion {X : StarData.{u,g,r,i,o}} (M : StarMaps X)
    {F : ℂ → Fiber.{g,r} X.G} (H : Charts F) (B : ∀ z, (F z).Bottom)
    (e : (F 0).Identification) : Prop :=
  Commutes M.top M.paired M.vertical X.factors.ratio ∧ e.Natural ∧
  ∃ c, ExtendsAtZero X.factors.ratio c ∧ c ≠ 0 ∧ H.OnImage B c ∧
    (∀ f, M.paired (M.vertical f) = c • M.vertical (M.top f)) ∧
    (∀ f, (F 0).right.vertical ((F 0).sorted f) = c⁻¹ • (F 0).maximal ((F 0).left.vertical f)) ∧
    (∀ f, M.paired (M.vertical (M.into f)) =
      c • (if Even X.b then (1 : ℂ) else X.residualValue) • M.vertical (M.into f)) ∧
    (Even X.b → ∀ f, M.top f = f ∧ M.paired (M.vertical f) = c • M.vertical f)

set_option maxHeartbeats 1200000 in
/-- Theorem 6.5.1 conditional on the classical models, the independent
packet and regularity inputs, and the selected standard-module lemma. -/
def ClassicalDiagramStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    (G : Index (Quadratic V)) (ψ : G.Param), L.PacketInput G →
    let B := L.table G.extension
    let x := G.key ψ
    ∀ (p : B.Presentation x) (N : p.Counts) (d : N.Occ)
      (X : StarData.{u,g,r,i,o}) [NonarchimedeanGroup X.G] [SecondCountableTopology X.G]
      (K : StarKeyData X B p) (M : StarMaps X),
      StarAt (L.ops G.extension) p N d K M →
      M.Specialization → (Even X.b → Function.Surjective M.into) →
      X.factors.ResidualDual →
      ∀ (Y : Index (Quadratic V)) (hy : Y.extension = G.extension) (ψ₁ : Y.Param),
      BlockImage B (p.gl K.j) Y hy ψ₁ →
      let D := L.transfer Y.extension
      let y := Y.key ψ₁
      let l := (B.packet p.residual).toSupport K.inducingOcc
      weight B p.residual ((B.packet p.residual).toSupport d.1) ≠ 0 →
      ∀ (A : Model B p.residual X.ambient.group (D.gl y).glGroup (D.gl y).rep) (S : Standard D y),
        ReflectionIdentity D y A → Function.Injective (A.op l).normalized →
        ∀ (F : ℂ → Fiber.{g,r} X.G) (H : Charts F) (J : ∀ s, (F s).Bottom)
          (e : (F 0).Identification) {T : Type j} [AddCommGroup T] [Module ℂ T]
          (q₀ : T →ₗ[ℂ] (B.group p.residual).model l.val)
          (C : PairedModels e A l S q₀)
          (s : M.P₂.act.Equiv (F 0).P₂.act) (z : X.I.act.Equiv (F 0).I.act),
          (∀ f, s (M.top f) = e.top (s f)) →
          (∀ f, z (M.vertical f) = (F 0).left.vertical (s f)) →
          (∀ f, C.source (z (M.paired f)) = A.paired l (C.source (z f))) →
          H.Regular → Nonempty (UpperLine.{g,r,w} X.factors.b F J) →
          ∀ {P Q : Parabolic X.G} {w₂ : Lift P Q} {U : Type h} [AddCommGroup U] [Module ℂ U]
            [MeasurableSpace w₂.domain] (Z : Reordering w₂ U) (ν : Measure w₂.domain) (b : ℂ → ℂ),
            IsClosed (P.M : Set X.G) → Z.Converges ν b → Z.Regular → Nonempty (e.ReorderModels Z) →
            ∀ {P L₀ N₀ : Subgroup X.G} {O : OuterParabolic P L₀ N₀} (R : Reflection O)
              {M₀ : Type g} [Group M₀] [TopologicalSpace M₀] {P₀ : ParabolicModel X.G M₀}
              (w₀ : P₀.Lift) (I : X.G → InversionFields X.factors.ψF)
              (μ : SelfDualMeasure X.factors.F (baseExtension X.factors.F) X.factors.ψF)
              {n₂ : ℕ} (τ₂ : LRep nonarchimedean
                (weilSubgroup X.factors.F (baseExtension X.factors.F)) n₂),
              A.w.rep = R.w → w₀.rep = R.w →
              Nonempty (IntegralLine.{g,r,m,n} R H J
                (X.factors.maximalMultiplier μ τ₂ (I R.w))
                (X.factors.refinedMultiplier μ τ₂ (I R.w))) →
              ClassicalConclusion M H J e

end Langlands.Endoscopy.CoTempered.MainDiagram
