import Langlands.Endoscopy.TransferFactor.Toral
import Langlands.ClassFieldTheory.Global.IdeleCohomology
import Langlands.Global.Adelic
import Mathlib.NumberTheory.NumberField.ProductFormula

/-! # Global root data and their components in Langlands–Shelstad §§2.5, 2.6.5 and 6.4 -/

noncomputable section

open Langlands.Global Langlands.ClassFieldTheory.Global
open scoped Classical

namespace Langlands.Endoscopy.TransferFactor.Global

universe u w

/-- All places, with conjugate complex embeddings identified. -/
abbrev Places (F : Type u) [Field F] [NumberField F] := InfinitePlace F ⊕ FinitePlace F

/-- The completion as a field at either kind of place. -/
def Completion (F : Type u) [Field F] [NumberField F] : Places F → Type u
  | .inl v => InfiniteCompletion F v
  | .inr v => FiniteCompletion F v

variable {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L]

instance completionField : (v : Places F) → Field (Completion F v)
  | .inl v => inferInstanceAs (Field (InfiniteCompletion F v))
  | .inr v => inferInstanceAs (Field (FiniteCompletion F v))

instance completionTopology : (v : Places F) → TopologicalSpace (Completion F v)
  | .inl v => inferInstanceAs (TopologicalSpace (InfiniteCompletion F v))
  | .inr v => inferInstanceAs (TopologicalSpace (FiniteCompletion F v))

instance completionAlgebra : (v : Places F) → Algebra F (Completion F v)
  | .inl v => inferInstanceAs (Algebra F (InfiniteCompletion F v))
  | .inr v => inferInstanceAs (Algebra F (FiniteCompletion F v))

/-- Projection to one coordinate of the idèle. -/
def coordinate (F : Type u) [Field F] [NumberField F] :
    (v : Places F) → Ideles F →* (Completion F v)ˣ
  | .inl v => (infiniteIdeleProjection F v).toMonoidHom
  | .inr v => (finiteIdeleProjection F v).toMonoidHom

variable [Algebra F L]

/-- The choice of a place above `v` in LS §6.2, with the map between completions
and the restriction of local Galois automorphisms. -/
structure Above (F L : Type u) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (v : Places F) where
  place : Places L
  base : Algebra (Completion F v) (Completion L place)
  continuous : Continuous (@algebraMap (Completion F v) (Completion L place) _ _ base)
  square : ∀ x : F, @algebraMap (Completion F v) (Completion L place) _ _ base
    (algebraMap F (Completion F v) x) = algebraMap L (Completion L place) (algebraMap F L x)
  restrict : letI := base
             (Completion L place ≃ₐ[Completion F v] Completion L place) →* (L ≃ₐ[F] L)
  restrict_apply : letI := base
                   ∀ σ x, σ (algebraMap L (Completion L place) x) =
                     algebraMap L (Completion L place) (restrict σ x)

variable {X : Type w} [AddCommGroup X] (ρ : Representation ℤ (L ≃ₐ[F] L) X)

/-- Restrict the global action on the character lattice to the decomposition group. -/
def localAction {v : Places F} (b : Above F L v) :
    letI := b.base
    Representation ℤ (Completion L b.place ≃ₐ[Completion F v] Completion L b.place) X :=
  ρ.comp b.restrict

/-- Global `a`-data, at a finite splitting level. -/
abbrev IsGlobalADatum (R : Finset X) (a : X → Lˣ) : Prop := IsADatum ρ R a

/-- Localize each entry via the chosen place. -/
def localA {v : Places F} (b : Above F L v) (a : X → Lˣ) : X → (Completion L b.place)ˣ :=
  fun α => Units.map (algebraMap L (Completion L b.place)).toMonoidHom (a α)

/-- Localize a point of the torus given by its values on characters. -/
def localPoint {v : Places F} (b : Above F L v) (γ : Multiplicative X →* Lˣ) :
    Multiplicative X →* (Completion L b.place)ˣ :=
  (Units.map (algebraMap L (Completion L b.place)).toMonoidHom).comp γ

/-- Idèles of the root field as idèles of `L` fixed by the root stabilizer. -/
def RootIdele (α : X) (x : Ideles L) : Prop :=
  ∀ σ : L ≃ₐ[F] L, ρ σ α = α → relativeIdeleAut F L σ x = x

/-- Idèles of the field cut out by the stabilizer of the unordered pair. -/
def PairIdele (α : X) (x : Ideles L) : Prop :=
  ∀ σ : L ≃ₐ[F] L, (ρ σ α = α ∨ ρ σ α = -α) → relativeIdeleAut F L σ x = x

/-- Norm on **classes** for a symmetric root. The principal factor belongs to `F_{±α}`. -/
def IsRootClassNorm (α : X) (x : Ideles L) : Prop :=
  ∃ t ∈ pmRootFieldUnits ρ α, ∃ y : Ideles L, RootIdele ρ α y ∧
    ∃ τ : L ≃ₐ[F] L, ρ τ α = -α ∧ x = diagonalUnits L t * (y * relativeIdeleAut F L τ y)

/-- LS §2.5, global case. Values outside the root field are immaterial. -/
structure IsGlobalChiDatum (R : Finset X) (χ : X → Ideles L → ℂˣ) : Prop where
  continuous : ∀ α ∈ R, ContinuousOn (χ α) {x | RootIdele ρ α x}
  map_mul : ∀ α ∈ R, ∀ x y, RootIdele ρ α x → RootIdele ρ α y → χ α (x * y) = χ α x * χ α y
  principal : ∀ α ∈ R, ∀ t ∈ rootFieldUnits ρ α, χ α (diagonalUnits L t) = 1
  galois : ∀ (σ : L ≃ₐ[F] L), ∀ α ∈ R, ∀ x, RootIdele ρ α x →
    χ (ρ σ α) (relativeIdeleAut F L σ x) = χ α x
  neg : ∀ α ∈ R, ∀ x, RootIdele ρ α x → χ (-α) x = (χ α x)⁻¹
  quadratic : ∀ α ∈ R, IsSymmetric ρ α → ∀ x, PairIdele ρ α x →
    χ α x = if IsRootClassNorm ρ α x then 1 else -1

/-- Choose a transporter from `α` to `β` within a global orbit. -/
def transporter (α β : X) : L ≃ₐ[F] L :=
  if h : ∃ σ : L ≃ₐ[F] L, ρ σ α = β then h.choose else 1

/-- LS §6.4. The local orbits inside the global orbit of `α` index the places
of `F_α` over `v`. Use `σ x` at the chosen place of `L` for the orbit of `σα`. -/
def componentProduct {v : Places F} (b : Above F L v) (R : Finset X)
    (χv : X → (Completion L b.place)ˣ → ℂˣ) (α : X) (x : Ideles L) : ℂ :=
  letI := b.base
  ∏ Q ∈ orbits (localAction ρ b) (R.filter fun β =>
      Quotient.mk (orbitSetoid ρ) β = Quotient.mk (orbitSetoid ρ) α),
    (χv Q.out (coordinate L b.place (relativeIdeleAut F L (transporter ρ α Q.out) x)) : ℂ)

/-- Restricted tensor product presentation of global characters, LS §§2.6.5, 6.4.
The decomposition is on arbitrary idèles of each root field. -/
structure IsChiLocalization (b : ∀ v, Above F L v) (R : Finset X)
    (χ : X → Ideles L → ℂˣ) (χv : ∀ v, X → (Completion L (b v).place)ˣ → ℂˣ) : Prop where
  datum : ∀ v, letI := (b v).base
               IsChiDatum (localAction ρ (b v)) R (χv v) ∧
               IsContinuousChiDatum (localAction ρ (b v)) R (χv v)
  components : ∀ α ∈ R, ∀ x, RootIdele ρ α x →
    (fun v => componentProduct ρ (b v) R (χv v) α x).HasFiniteMulSupport ∧
    ∏ᶠ v, componentProduct ρ (b v) R (χv v) α x = (χ α x : ℂ)

end Langlands.Endoscopy.TransferFactor.Global
