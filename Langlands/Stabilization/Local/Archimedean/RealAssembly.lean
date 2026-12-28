import Langlands.Stabilization.Local.Archimedean.FiniteCutoffs
import Langlands.Endoscopy.SimultaneousTransfer

/-! # Simultaneous transfer on the real almost compact quotient (MW IX.6.6) -/

noncomputable section
open Langlands.Analysis Langlands.Stabilization.Local.WeightedReal
open Langlands.Endoscopy.SimultaneousTransfer
open scoped Manifold ContDiff

namespace Langlands.Stabilization.Local.Archimedean

/-- A component of the real Levi space in common height coordinates. -/
structure HeightComponent (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] where
  V : Type
  [norm : NormedAddCommGroup V]
  [space : NormedSpace ℝ V]
  X : Type
  [top : TopologicalSpace X]
  [chart : ChartedSpace V X]
  H : X → A
  smooth : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, A) ∞ H
  N : Submodule ℂ (ManifoldTestFunction 𝓘(ℝ, V) X)
  invariant : ∀ b, N ≤ N.comap (multiplyByCutoff V A smooth b)
  K : Type
  r : K → X → X
  height : ∀ k x, H (r k x) = H x

attribute [instance] HeightComponent.norm HeightComponent.space HeightComponent.top
  HeightComponent.chart

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
local notation "Cuts" => ManifoldTestFunction 𝓘(ℝ, A) A

namespace HeightComponent
variable (P : HeightComponent A)

abbrev I := ManifoldTestFunction 𝓘(ℝ, P.V) P.X ⧸ P.N
abbrev ac := heightQuotient P.V A P.H P.N
abbrev fin := finiteHeightQuotient P.V A P.H P.N P.r
abbrev cut := quotientCutoffs P.V A P.H P.N
abbrev mul (b : Cuts) := P.N.mapQ P.N (multiplyByCutoff P.V A P.smooth b) (P.invariant b)

/-- The range part of the height presentation of V.1.2. -/
def Presentation : Prop := Set.range P.cut = {f | ∀ b c : Cuts, P.mul c (f b) = P.mul b (f c)}

/-- One coefficient bound on a compact class. -/
def Within (W : Submodule ℂ (P.K → ℂ)) (x : P.I) : Prop :=
  ∃ f, P.N.mkQ f = x ∧ HasTranslateCoefficients P.r W f.val

end HeightComponent

universe w t s u l

/-- A simultaneous compact transfer in quotient coordinates on the components.
The compact lifting estimate is uniform for each fixed target level. -/
structure RealTransferChart {ι : Type w} (P : ι → HeightComponent A)
    (D : Diagram.{w,t,s}) (Level : Type l) where
  coord : (∀ i, (P i).I) ≃ₗ[ℂ] D.source.Q
  rows : D.Rows
  T : D.source.Q →ₗ[ℂ] D.Elliptic
  matchesRows : D.Transfers rows T
  inj : Function.Injective T
  mul : Cuts → Module.End ℂ D.Elliptic
  intertwine : ∀ b x, T (coord (fun i => (P i).mul b (x i))) = mul b (T (coord x))
  bounded : Level → Submodule ℂ D.Elliptic
  inverse : ∀ L, ∃ W : ∀ i, Submodule ℂ ((P i).K → ℂ), (∀ i, (W i).FG) ∧
    ∀ y ∈ D.simultaneous, D.forgetLevis y ∈ bounded L →
      ∃ x, T (coord x) = D.forgetLevis y ∧ ∀ i, (P i).Within (W i) (x i)

namespace RealTransferChart
variable {ι : Type w} {P : ι → HeightComponent A} {D : Diagram.{w,t,s}} {Level : Type l}
    (R : RealTransferChart P D Level)

/-- All elliptic transfers of all compact localizations. -/
def transfer : (∀ i, (P i).fin) →ₗ[ℂ] (Cuts → D.Elliptic) :=
  LinearMap.pi fun b => R.T.comp (R.coord.toLinearMap.comp (LinearMap.pi fun i =>
    (LinearMap.proj b).comp ((P i).cut.comp ((P i).fin.subtype.comp (LinearMap.proj i)))))

/-- For extended first maps after cutoff, require the simultaneous equations,
compatibility under a second cutoff and uniform type bounds. -/
def Admissible {G : Type u} [AddCommGroup G] [Module ℂ G]
    (Φ : G →ₗ[ℂ] (Cuts → D.Extended)) : Prop :=
  ∀ f, (∀ b, Φ f b ∈ D.simultaneous) ∧
    (∀ b c, R.mul c (D.forgetLevis (Φ f b)) = R.mul b (D.forgetLevis (Φ f c))) ∧
    ∃ L, ∀ b, D.forgetLevis (Φ f b) ∈ R.bounded L

end RealTransferChart

/-- Existence and uniqueness for a finite family of real components. -/
def RealAssemblyStatement : Prop :=
  FiniteCutoffsStatement.{0,0,0,0} →
  ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {ι : Type w} [Finite ι] (P : ι → HeightComponent A), (∀ i, (P i).Presentation) →
    ∀ {D : Diagram.{w,t,s}} {Level : Type l} (R : RealTransferChart P D Level),
      Function.Injective R.transfer ∧
      ∀ {G : Type u} [AddCommGroup G] [Module ℂ G] (Φ : G →ₗ[ℂ]
          (ManifoldTestFunction 𝓘(ℝ, A) A → D.Extended)), R.Admissible Φ →
        ∃! θ : G →ₗ[ℂ] (∀ i, (P i).fin), ∀ f b e, R.transfer (θ f) b e = Φ f b (D.top e)

end Langlands.Stabilization.Local.Archimedean
