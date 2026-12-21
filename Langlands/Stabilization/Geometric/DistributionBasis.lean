import Langlands.Stabilization.Geometric.HeightDomain
import Langlands.Stabilization.Geometric.OrbitalClasses
import Langlands.Stabilization.Geometric.CoefficientFibre

/-! # Bases and transfer coordinates on a geometric test space -/

noncomputable section

open Langlands.Global

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G}

/-- A space of functions on the central height domain with inverse central
character. Further analytic conditions on the space are separate. -/
structure GeometricTests (ζ : Z.Character) (V : Finset (Place F)) where
  arch : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V
  center_mem : ∀ j z, Z.embedAt V j z ∈ Z.domain V j
  space : Submodule ℂ (Z.Domain V → ℂ)
  equivariant : ∀ (f : space) j (x : Z.domain V j) z,
    f.val ⟨j, (⟨Z.embedAt V j z, center_mem j z⟩ : Z.domain V j) * x⟩ =
      ((ζ.onPlaces V z : ℂ)⁻¹) * f.val ⟨j, x⟩

namespace GlobalCentralTorus.Character

variable (ζ : Z.Character) (V : Finset (Place F))

/-- Semisimple conjugacy classes supporting distributions, modulo the common torus. -/
abbrev SS := ↥(ζ.semisimpleClasses (Z.domain V))

/-- Group semisimple orbits by geometric conjugacy of lifts. Each orbit already
contains the rational central translates of any of its lifts. -/
def stablePart (c : ζ.SS V) : Set (ζ.SS V) :=
  {d | ∃ (x y : G.Points V), x ∈ c.val ∧ y ∈ d.val ∧
    ∀ v : V, (G.localGroup v.val).toMultipleGroup.GeometricallyConjugate
      (i := x.1 v) (j := y.1 v) (x.2 v) (y.2 v)}

/-- The distinct stable parts, as sets of ordinary semisimple classes. -/
abbrev Part := ↥(Set.range (ζ.stablePart V))

/-- Classes indexing the orbital subset of the invariant basis. -/
abbrev OrbitalClass := {c : Set (G.Points V) //
  ∃ s : ζ.SS V, Z.HasSemisimpleClass (Z.domain V) c s.val}

end GlobalCentralTorus.Character

namespace GeometricTests

variable {ζ : Z.Character} {V : Finset (Place F)} (T : GeometricTests ζ V)

/-- The embedding of the height domain in the disjoint union of components. -/
def forgetHeight (Z : GlobalCentralTorus G) (V : Finset (Place F)) :
    Z.Domain V → G.Points V := fun x => ⟨x.1, x.2.val⟩

/-- The subspace topology from the product topology on each component. -/
@[instance_reducible]
def domainTopology (Z : GlobalCentralTorus G) (V : Finset (Place F)) :
    TopologicalSpace (Z.Domain V) :=
  letI : ∀ (v : V) (i : (G.localGroup v.val).Index),
      TopologicalSpace ((G.localGroup v.val).component i).points :=
    fun v i => ((G.localGroup v.val).component i).pointTopology
  letI : ∀ j, TopologicalSpace (G.ComponentPoints V j) :=
    fun j => inferInstanceAs (TopologicalSpace
      (∀ v : V, ((G.localGroup v.val).component (j v)).points))
  inferInstanceAs (TopologicalSpace (Σ j, Z.domain V j))

/-- Topological support, viewed in the ambient point set. -/
def support (f : T.space) : Set (G.Points V) :=
  letI := domainTopology Z V
  forgetHeight Z V '' closure (Function.support f.val)

/-- The support bound on a geometric distribution. Vanishing is tested away
from finitely many orbits, so the definition allows transverse derivatives. -/
def SupportedOver (d : T.space →ₗ[ℂ] ℂ) (s : ζ.SS V) : Prop :=
  ∃ C : Set (Set (G.Points V)), C.Finite ∧
    (∀ c ∈ C, Z.HasSemisimpleClass (Z.domain V) c s.val) ∧
    ∀ f : T.space, Disjoint (T.support f) (⋃₀ C) → d f = 0

end GeometricTests

/-- Coordinates of invariant and endoscopic distributions in specified
subspaces of the test dual. The subspace of stably null tests, the spaces
of distributions and the normalized orbital vectors are inputs. -/
structure DistributionBasis (ζ : Z.Character) (V : Finset (Place F)) (T : GeometricTests ζ V) where
  stablyNull : Submodule ℂ T.space
  U : ζ.Part V → Submodule ℂ (T.space →ₗ[ℂ] ℂ)
  gamma : ζ.Part V → Type u
  delta : ζ.Part V → Type u
  A : ∀ p, Module.Basis (gamma p) ℂ (U p)
  B : ∀ p, Module.Basis (delta p) ℂ (U p)
  semisimple : (Σ p, gamma p) → ζ.SS V
  liesOver : ∀ γ, semisimple γ ∈ γ.1.val
  supported : ∀ γ, T.SupportedOver (A γ.1 γ.2).val (semisimple γ)
  orbital : ζ.OrbitalClass V ↪ (Σ p, gamma p)
  orbitalPart : ∀ c, Z.HasSemisimpleClass (Z.domain V) c.val (semisimple (orbital c)).val
  orbitalSupport : ∀ c (f : T.space), Disjoint (T.support f) c.val →
    (A (orbital c).1 (orbital c).2).val f = 0

namespace DistributionBasis

variable {ζ : Z.Character} {V : Finset (Place F)} {T : GeometricTests ζ V}
    (D : DistributionBasis ζ V T)

/-- Full invariant basis, including nonorbital vectors. -/
abbrev Γ := Σ p, D.gamma p

/-- Full extended endoscopic basis. -/
abbrev ΔE := Σ p, D.delta p

/-- The invariant linear form `f ↦ f_G(γ)`. -/
def invariant (γ : D.Γ) : T.space →ₗ[ℂ] ℂ := (D.A γ.1 γ.2).val

/-- The transferred linear form `f ↦ f_G^E(δ)`. -/
def endoscopic (δ : D.ΔE) : T.space →ₗ[ℂ] ℂ := (D.B δ.1 δ.2).val

/-- Stable elements of the extended basis. -/
def Δ : Set D.ΔE := {δ | D.stablyNull ≤ LinearMap.ker (D.endoscopic δ)}

/-- The orbital subset with the chosen normalization. -/
def Γorb : Set D.Γ := Set.range D.orbital

/-- The unipotent subset, including nonorbital elements. -/
def Γunip : Set D.Γ :=
  {γ | Z.IsIdentityClass (Z.domain V) (D.semisimple γ).val}

/-- The discrete elliptic subset of the orbital basis. -/
def Γell : Set D.Γ :=
  D.orbital '' {c | GlobalCentralTorus.IsGlobalElliptic G V c.val}

/-- The transfer row `Δ(δ,·)` expressed in the full invariant basis. -/
def transfer (δ : D.ΔE) : D.Γ →₀ ℂ :=
  Finsupp.embDomain (Function.Embedding.sigmaMk δ.1) ((D.A δ.1).repr (D.B δ.1 δ.2))

/-- The inverse row `Δ(γ,·)` expressed in the extended basis. -/
def inverse (γ : D.Γ) : D.ΔE →₀ ℂ :=
  Finsupp.embDomain (Function.Embedding.sigmaMk γ.1) ((D.B γ.1).repr (D.A γ.1 γ.2))

/-- The basis condition on stable distributions in each part. -/
def StableSpan : Prop :=
  ∀ p (d : D.U p), D.stablyNull ≤ LinearMap.ker d.val ↔
    d ∈ Submodule.span ℂ (D.B p '' {δ | (⟨p, δ⟩ : D.ΔE) ∈ D.Δ})

end DistributionBasis

end Langlands.Stabilization.Geometric
