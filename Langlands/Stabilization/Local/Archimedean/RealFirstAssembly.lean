import Langlands.Stabilization.Local.Archimedean.RealAssembly
import Langlands.Stabilization.Local.Archimedean.RealEndoscopicBounds
import Langlands.Stabilization.Local.EndoscopicIrrelevant

/-! # Simultaneous transfer of the first maps of MW IX.6.6 -/

noncomputable section
open Classical Langlands.Analysis Langlands.Endoscopy.SimultaneousTransfer
open scoped Manifold

namespace Langlands.Stabilization.Local.Archimedean
open CompactSystem StableSystem

universe w r k l p t x j n

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
local notation "Cuts" => ManifoldTestFunction 𝓘(ℝ, A) A

/-- The smaller first maps for one proper pair in the transfer diagram.
The ordinary base rows include the height cutoff on the smaller group. -/
structure RealLeviRows (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    (C B : Tests.{0,0}) (W : Type k) [Group W] [TopologicalSpace W] where
  κ : Type w
  [finite : Fintype κ]
  X : κ → Tests.{0,0}
  Y : κ → Tests.{0,0}
  T : StableSystem.{0,0,w,r,k} X Y W
  base : ManifoldTestFunction 𝓘(ℝ, A) A → Row X B.Q
  J : Type
  [finiteJ : Fintype J]
  source : J → Tests.{0,0}
  constant : ∀ L, C.Q →ₗ[ℂ] (source L).Q
  R : ∀ L, EndoscopicFamily.{0,0,w,k,l} (source L) Y W
  E : Type
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [dim : FiniteDimensional ℝ E]
  H : Type
  [group : Group H]
  Q : Coordinates Unit J E H

attribute [instance] RealLeviRows.finite RealLeviRows.finiteJ RealLeviRows.norm
  RealLeviRows.inner RealLeviRows.dim RealLeviRows.group

variable {C B : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
  {Z : Type t} [AddCommGroup Z] [Module ℂ Z]

namespace RealLeviRows
variable (M : RealLeviRows.{w,r,k,l} A C B W)

def value (b : Cuts) : C.Q →ₗ[ℂ] B.Q :=
  ∑ L, M.Q.d () L • ((M.R L).theta M.T (M.base b)).comp (M.constant L)

def Stable : Prop := ∀ b L s, M.T.Descends (M.base b) ((M.R L).groupAt s)

/-- Ordinary descent and the two reindexings for this occurrence of the pair. -/
def Occurs (F : RealFirst.{0,0,w,r,k,l,p,t,x} C W Z) (q : Cuts → Z →ₗ[ℂ] B.Q) : Prop :=
  ∃ (P : Coordinates F.ι M.κ M.E M.H) (c : ∀ G K, (F.A G).Q →ₗ[ℂ] (M.X K).Q),
    P.Reindex F.S M.T c ∧
    (∀ b G s K, P.left F.S G (some s, K) ≠ 0 → M.T.Descends (M.base b) K) ∧
    (∀ b G f, q b (F.base G f) = ∑ K, P.d G K • M.base b K (c G K f)) ∧
    F.F.Fibres F.S M.T M.R P M.Q c M.constant

end RealLeviRows

/-- Separation by induced tests, with obstructed tests treated by character packets. -/
def RealFirst.Obstructed (F : RealFirst.{0,0,w,r,k,l,p,t,x} C W Z)
    (q : Z →ₗ[ℂ] B.Q) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (H : Type) (_ : Group H)
    (Δ : Type) (dim : Δ → ℕ) (δ : Δ → Z →ₗ[ℂ] ℂ),
    (∀ z, (∀ i, δ i z = 0) → q z = 0) ∧
    ∀ i, EndoscopicFamily.Obstruction.{0,0,w,r,t,k,l,0,w,0,r} F.F F.S F.base E H (δ i) ∨
      δ i ∈ Submodule.span ℂ (δ '' {j | dim j < dim i})

/-- Data on elliptic entries and proper pairs. Each proper pair has one
family of lower maps shared by all its occurrences. -/
structure RealFirstRows (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    (C : Tests.{0,0}) (W : Type k) [Group W] [TopologicalSpace W] (D : Diagram.{0,0,0}) where
  Z : D.E → Type t
  [add : ∀ e, AddCommGroup (Z e)]
  [moduleZ : ∀ e, Module ℂ (Z e)]
  F : ∀ e, RealFirst.{0,0,w,r,k,l,p,t,x} C W (Z e)
  cut : ∀ e, ManifoldTestFunction 𝓘(ℝ, A) A → Z e →ₗ[ℂ] (D.stable (D.top e)).Q
  proper : ∀ e a, D.pair e a ∉ Set.range D.top
  lower : ∀ i, i ∉ Set.range D.top → RealLeviRows.{w,r,k,l} A C (D.stable i) W

attribute [instance] RealFirstRows.add RealFirstRows.moduleZ

namespace RealFirstRows
variable {D : Diagram.{0,0,0}} (F : RealFirstRows.{w,r,k,l,p,t,x} A C W D)

def Descent : Prop :=
  (∀ i h, (F.lower i h).Stable) ∧
  (∀ e a, (F.lower _ (F.proper e a)).Occurs (F.F e)
    (fun b => (D.restrict e a).comp (F.cut e b))) ∧
  (∀ e a b, (F.F e).Obstructed ((D.auxRestrict e a).comp (F.cut e b)))

def Symmetry : Prop :=
  (∀ e, ∃ U, (F.F e).F.Symmetric (F.F e).S (F.F e).base U ∧
    ∀ b α, α ∈ D.aut (D.top e) → ∃ β ∈ U, ∀ z, α (F.cut e b z) = F.cut e b (β z)) ∧
  (∀ i h b L, ((F.lower i h).R L).Symmetric (F.lower i h).T ((F.lower i h).base b) (D.aut i))

def elliptic (f : C.Q) (b : Cuts) : D.Elliptic := fun e => F.cut e b ((F.F e).first f)

end RealFirstRows

/-- The first maps after stable descent give an admissible family and
determine a unique almost compact map with finite translate span. -/
def RealFirstAssemblyStatement : Prop :=
  RealEndoscopicBoundsStatement.{0,0,w,r,k,l,p,t,x,j,0,t,n,0,0} →
  RealAssemblyStatement.{0,0,0,0,n} → FiniteCutoffsStatement.{0,0,0,0} →
  ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W] {D : Diagram.{0,0,0}}
    (F : RealFirstRows.{w,r,k,l,p,t,x} A C W D), F.Descent → F.Symmetry →
  ∀ {I : Type} [Finite I] (P : I → HeightComponent A), (∀ i, (P i).Presentation) →
    ∀ {N : Type n} [Nonempty N] [SemilatticeSup N] (R : RealTransferChart P D N)
      {τ : Type j} (T : Finset τ → Submodule ℂ C.Q) (L : ∀ e, N → Submodule ℂ (F.Z e)),
      (∀ f, ∃ Ω, f ∈ T Ω) → (∀ e, (F.F e).BoundedTransfer T) → (∀ e, Monotone (L e)) →
      (∀ e s, RowBound (F.F e).types (L e) ((F.F e).S.stableTheta (F.F e).pst (F.F e).θ)
        ((F.F e).F.groupAt s)) →
      (∀ m (v : ∀ e, F.Z e), (∀ e, v e ∈ L e m) → ∀ b, (fun e => F.cut e b (v e)) ∈ R.bounded m) →
      (∀ (v : ∀ e, F.Z e) b c, R.mul c (fun e => F.cut e b (v e)) =
        R.mul b (fun e => F.cut e c (v e))) →
      (∃ Φ : C.Q →ₗ[ℂ] (ManifoldTestFunction 𝓘(ℝ, A) A → D.Extended),
        R.Admissible Φ ∧ ∀ f b, D.forgetLevis (Φ f b) = F.elliptic f b) ∧
      ∃! θ : C.Q →ₗ[ℂ] (∀ i, (P i).fin), ∀ f b, R.transfer (θ f) b = F.elliptic f b

end Langlands.Stabilization.Local.Archimedean
