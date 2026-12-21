import Langlands.Stabilization.Geometric.CoefficientCase
import Langlands.Stabilization.Geometric.GeometricForms

/-! # Induced geometric indices at a fixed set of places -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F]

/-- Induction from one proper Levi. The value on a basis vector is given
part by part as a distribution, before taking its coordinates. -/
structure LeviInduction (A : CoefficientCase.{u,v,w,r} F) where
  M : CoefficientCase.{u,v,w,r} F
  places : M.V = A.V
  embedding : GlobalLeviEmbedding M.G A.G
  center : embedding.Center A.Z M.Z
  character : center.RespectsCharacter A.ζ M.ζ
  proper : ∀ i j, (M.G.component i).derivedDimension < (A.G.component j).derivedDimension
  indΓ : M.D.Γ → ∀ p, A.D.U p
  finite : ∀ μ, {p | indΓ μ p ≠ 0}.Finite
  constantTerm : A.T.space → M.T.space → Prop
  exists_term : ∀ f, ∃ g, constantTerm f g
  evaluates : ∀ f g, constantTerm f g → ∀ μ,
    (∑ᶠ p, (indΓ μ p).val f) = M.D.invariant μ g

variable {A : CoefficientCase.{u,v,w,r} F}

namespace LeviInduction

variable (I : LeviInduction A)

/-- Apply the same linear induction to the endoscopic basis, using (5.3). -/
def indΔ (ν : I.M.D.ΔE) (p : A.ζ.Part A.V) : A.D.U p :=
  ∑ μ ∈ (I.M.D.transfer ν).support, I.M.D.transfer ν μ • I.indΓ μ p

/-- The `μ`-coordinate of the ordinary adjoint restriction of `γ`. -/
def resΓ (γ : A.D.Γ) (μ : I.M.D.Γ) : ℂ :=
  (A.D.A γ.1).repr (I.indΓ μ γ.1) γ.2

/-- The `ν`-coordinate of the endoscopic adjoint restriction of `δ`. -/
def resΔ (δ : A.D.ΔE) (ν : I.M.D.ΔE) : ℂ :=
  (A.D.B δ.1).repr (I.indΔ ν δ.1) δ.2

/-- Finiteness of both adjoint restrictions and preservation of the stable
subspaces by induction and by endoscopic restriction, in basis coordinates. -/
def RestrictionLaws : Prop :=
  (∀ γ, (Function.support (I.resΓ γ)).Finite) ∧
  (∀ δ, (Function.support (I.resΔ δ)).Finite) ∧
  ∀ δ ν, I.resΔ δ ν ≠ 0 → (δ ∈ A.D.Δ ↔ ν ∈ I.M.D.Δ)

end LeviInduction

/-- The proper members of the finite Levi family relative to a minimal Levi.
The full group is treated separately in each domain. -/
structure OrbitalLevis (A : CoefficientCase.{u,v,w,r} F) where
  Index : Type u
  finite : Finite Index
  levi : Index → LeviInduction A

namespace OrbitalLevis

variable (L : OrbitalLevis A)

/-- The ordinary domain of (2.8). -/
def Γ : Set A.D.Γ :=
  {γ | γ ∈ A.D.Γell ∨ ∃ i, ∃ μ ∈ (L.levi i).M.D.Γell, (L.levi i).resΓ γ μ ≠ 0}

/-- The ordinary indices in the extended geometric domain. -/
def ΓE : Set A.D.Γ :=
  {γ | γ ∈ A.C.ΓEell ∨ ∃ i, ∃ μ ∈ (L.levi i).M.C.ΓEell, (L.levi i).resΓ γ μ ≠ 0}

/-- Constituents induced from the full extended elliptic domains. -/
def ΔE : Set A.D.ΔE :=
  {δ | δ ∈ A.C.ΔEell ∨ ∃ i, ∃ ν ∈ (L.levi i).M.C.ΔEell, (L.levi i).resΔ δ ν ≠ 0}

/-- Constituents induced from the stable elliptic domains. -/
def Δ : Set A.D.ΔE :=
  {δ | δ ∈ A.C.Δell ∨ ∃ i, ∃ ν ∈ (L.levi i).M.C.Δell, (L.levi i).resΔ δ ν ≠ 0}

/-- Global Theorem 1′, with both domains specified by induction. -/
def OrbitalComparison : Prop :=
  (∀ γ ∈ L.ΓE, A.C.aEnd γ = A.C.a γ) ∧
  ∀ h, ∀ δ ∈ L.ΔE, δ ∉ L.Δ → A.C.b h δ = 0

end OrbitalLevis

end Langlands.Stabilization.Geometric
