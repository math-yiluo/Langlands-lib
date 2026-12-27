import Langlands.Stabilization.Local.StableTheta
import Langlands.Stabilization.Local.Archimedean.ChamberCancellation

/-! # Uniform bounds under the real stable theta recursion (MW IX.6.1–2) -/

noncomputable section

open Classical Finset Langlands.GMFamily Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Local.Archimedean

open CompactSystem

universe u v w k r t p x y z l

/-- Transfer of a bounded set of compact types is represented by ordinary classes
of bounded types at the endoscopic group. The bound may depend on the parameter. -/
def StableTransferTypes {ι : Type w} {A B : ι → Tests.{u,v}}
    {W : Type k} [Group W] [TopologicalSpace W] (S : StableSystem.{u,v,w,r,k} A B W)
    {κ : ι → Type x} (T : ∀ G, Finset (κ G) → Submodule ℂ (A G).Q) : Prop :=
  ∀ G (s : S.Proper G) Ω, ∃ Ω', ∀ f ∈ T G Ω,
    S.transfer G s f ∈ (T (S.child G s) Ω').map (S.proj (S.child G s))

/-- Uniform control of a row on prescribed input types. With `L` indexed by
finite sets of bottom Levi types, this is the bound of MW IX.6.1 remark (2). -/
def RowBound {ι : Type w} {A : ι → Tests.{u,v}} {V : Type t} [AddCommGroup V] [Module ℂ V]
    {κ : ι → Type x} (T : ∀ G, Finset (κ G) → Submodule ℂ (A G).Q)
    {β : Type y} (L : β → Submodule ℂ V) (θ : Row A V) (G : ι) : Prop :=
  ∀ Ω, ∃ b, ∀ f ∈ T G Ω, θ G f ∈ L b

/-- The recursion `StableSystem.stableTheta` used for each of the three real rows
preserves increasing bounds, in particular uniform finite type bounds. For the
compact rational row this also gives stable chamber cancellation with a common
depth threshold for all elliptic evaluations on the chosen types. -/
def RealStableBoundsStatement : Prop :=
  ∀ {ι : Type w} {A B : ι → Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,v,w,r,k} A B W)
    {U : Type p} [AddCommGroup U] [Module ℂ U] {V : Type t} [AddCommGroup V] [Module ℂ V]
    (pst : U →ₗ[ℂ] V) (θ : Row A U)
    {κ : ι → Type x} (T : ∀ G, Finset (κ G) → Submodule ℂ (A G).Q),
    StableTransferTypes S T → (P : ι → Prop) → (∀ H, P H → ∀ s, P (S.child H s)) →
    (G : ι) → P G →
    (∀ H, S.dim H < S.dim G → S.Descends (fun L => pst.comp (θ L)) H) →
    (∀ {β : Type y} [SemilatticeSup β] (L : β → Submodule ℂ V), Monotone L →
      (∀ H, P H → RowBound T L (fun K => pst.comp (θ K)) H) →
      RowBound T L (S.stableTheta pst θ) G) ∧
    ∀ {E : Type z} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {R : Finset E} {a : Submodule ℝ E} (ω : parabolics R a → a → ℝ)
      {Rep : Type l} (Y : Rep → a → a → V →ₗ[ℂ] ℂ),
      (∀ H, P H → ∀ Ω, ∃ b : ℝ, ∀ f ∈ T H Ω,
        ∀ π ν, DeepContours b ν → ∀ X, chamberRead ω (Y π) ν X (pst (θ H f)) = 0) →
      ∀ Ω, ∃ b : ℝ, ∀ f ∈ T G Ω, ∀ π ν, DeepContours b ν →
        ∀ X, chamberRead ω (Y π) ν X (S.stableTheta pst θ G f) = 0

end Langlands.Stabilization.Local.Archimedean
