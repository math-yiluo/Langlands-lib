import Langlands.Stabilization.Descent.DescentPresented
import Langlands.Stabilization.Descent.DescentAnnihilator
import Langlands.Stabilization.Descent.DescentEmpty

/-! # The obstruction to a nonzero sum on the presented fibre -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients TwistedElliptic DescentFibre DescentCharacterFibre
open DescentPresented DescentParameters DescentDiagram DescentSquare
open scoped RestrictedProduct Classical

namespace DescentObstruction

/-- Local containment and compact representatives for the three images in VII.6.6. -/
def Bounds {F : Type} [Field F] [NumberField F] {Q : Type} [CommGroup Q]
    [TopologicalSpace Q] (V : Finset (Place F)) (H : Subgroup Q) : Prop :=
  ∃ (T : Place F → Type) (_ : ∀ i, CommGroup (T i)) (_ : ∀ i, TopologicalSpace (T i))
    (_ : ∀ i, IsTopologicalGroup (T i)) (O K : ∀ i, Subgroup (T i))
    (τ : (Πʳ i, [T i, O i]) →* Q),
    (∀ i, IsOpen (O i : Set (T i))) ∧ (∀ i ∈ V, IsOpen (K i : Set (T i))) ∧
    (∀ U : Subgroup Q, IsOpen (U.comap τ : Set (Πʳ i, [T i, O i])) → IsOpen (U : Set Q)) ∧
    (∀ i ∈ V, ∀ t ∈ K i, τ (RestrictedProduct.mulSingle O i t) ∈ H) ∧
    (∀ x : Πʳ i, [T i, O i], (∀ i ∈ V, x i = 1) → (∀ i ∉ V, x i ∈ O i) → τ x ∈ H) ∧
    ∃ C : Set Q, IsCompact C ∧ ∀ x : Q, ∃ y ∈ C, x / y ∈ H

/-- Inputs for moving to the first image and realizing that image by a global
class. The same set of places governs the local conditions and the pairing. -/
def Recovery {F : Type} [Field F] [NumberField F] (V : Finset (Place F))
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] {D : CoeffComplex Γ} [TopologicalSpace D.H0]
    {Q₁ Q₂ Q₃ : Type} [CommGroup Q₁] [CommGroup Q₂] [CommGroup Q₃]
    [TopologicalSpace Q₁] [TopologicalSpace Q₂] [TopologicalSpace Q₃]
    (q₁ : Q₁ →ₜ* D.H0) (q₂ : Q₂ →ₜ* D.H0) (q₃ : Q₃ →ₜ* D.H0)
    {Y : Type} (target : Place F → Set Y) (q : D.H0) : Prop :=
  ∃ (L : Place F → DescentSquare.{0}) (B : DescentAdjustment.Places L)
    (N : ∀ i, Subgroup (L i).target.H0) (reduce : Adeles L N →* D.H0)
    (A : ∀ i, (L i).Ambient) (rep : (∀ i, B.D i) → D.H0 → Prop),
    B.V = V ∧ B.Laws ∧ B.Transport A reduce rep ∧
    (∀ s, ∃ (x : Πʳ i, [B.G i, B.K i]) (a : Adeles L N),
      q₂ s = reduce a ∧ ∀ i, a i = B.f i (x i)) ∧
    (∀ t, ∃ (y : ∀ i, B.C i) (b : Adeles L N), q₃ t = reduce b ∧ ∀ i, b i = B.b i (y i)) ∧
    (∀ d b, B.Good d → rep d (q₁ b) → DescentEmpty.FirstImage (D := D) target (q₁ b)) ∧
    ∃ d, B.Good d ∧ rep d q

/-- The finite index and transfer sum assertions, for an index set `J`
with characters `χ` and homogeneous group `P₀`. -/
def Criterion {F : Type} [Field F] [NumberField F] (V : Finset (Place F))
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] {D : CoeffComplex Γ} [TopologicalSpace D.H0]
    {Q₁ Q₂ Q₃ : Type} [CommGroup Q₁] [CommGroup Q₂] [CommGroup Q₃]
    [TopologicalSpace Q₁] [TopologicalSpace Q₂] [TopologicalSpace Q₃]
    (q₁ : Q₁ →ₜ* D.H0) (q₂ : Q₂ →ₜ* D.H0) (q₃ : Q₃ →ₜ* D.H0)
    (P₀ J : Type) (χ : J → D.H0 →ₜ* ℂˣ) : Prop :=
  let H := imageGroup q₁ q₂ q₃
  IsOpen (H : Set D.H0) ∧ H.FiniteIndex ∧ Finite P₀ ∧ Nat.card P₀ = H.index ∧ Finite J ∧
    ∀ [Fintype J] {Y : Type} (target : Place F → Set Y) (q : D.H0) (δ : J → ℂˣ),
      (∀ j k, Nonempty (DescentRatio.Comparison q (χ j) (χ k) (δ j) (δ k))) →
      (Nonempty J → Recovery (D := D) V q₁ q₂ q₃ target q) →
      let Δ := ∑ j, (δ j : ℂ)
      (Δ ≠ 0 ↔ Nonempty J ∧ q ∈ H) ∧
      (Δ ≠ 0 → Nonempty ↥(DescentEmpty.fibre target)) ∧
      (IsEmpty ↥(DescentEmpty.fibre target) → Δ = 0)

variable {F : Type} [Field F] [NumberField F] {X : Triplet F} {V : Finset (Place F)}
  {R : DescentChart X.L} [IsTopologicalGroup R.A]
  {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C] {P : InertiaCover X.L A C}
  {S : Type} [CommGroup S] {π : R.B →* S} {s₀ : S}
  {M : Model X V R P π s₀} {σ : X.base.W →* MulAut S}

/-- Compatibility with the local tests on all three factors of the diagram. -/
def Pairings (E : Edges M σ) {Q₁ Q₂ Q : Type} [CommGroup Q₁] [CommGroup Q₂] [CommGroup Q]
    [TopologicalSpace Q₁] [TopologicalSpace Q₂] [TopologicalSpace Q]
    {T : Outside V → Type} [∀ v, CommGroup (T v)] [∀ v, TopologicalSpace (T v)]
    (q₁ : Q₁ →ₜ* Q) (q₂ : Q₂ →ₜ* Q) (q₃ : (∀ v, T v) →ₜ* Q)
    (dual : R.Parameters ≃* (Q →ₜ* ℂˣ)) : Prop :=
  ∃ (G : Place F → Type) (_ : ∀ v, CommGroup (G v)) (_ : ∀ v, TopologicalSpace (G v))
    (K : ∀ v, Subgroup (G v)) (b : (Πʳ v, [G v, K v]) →* Q₂)
    (d₁ : fixed σ →* (Q₁ →* ℂˣ)) (d₂ : ∀ v, E.H →* (G v →* ℂˣ)),
    Continuous b ∧ Function.Surjective b ∧ Function.Injective d₁ ∧
      (∀ v (a : X.base.W → R.T) (ha : R.localClass X.base.localization a ∈ E.H),
        d₂ v ⟨_,ha⟩ = 1 → ∃ y : R.T, R.p y = 1 ∧ ∀ w,
          a (X.base.localization v w) = y * (R.σ (X.base.localization v w) y)⁻¹) ∧
      (∀ z x, dual z (q₁ x) = d₁ (E.p₁ z) x) ∧
      (∀ z v x, dual z (q₂ (b (RestrictedProduct.mulSingle K v x))) = d₂ v (E.p₂ z) x) ∧
      (∀ z v, E.r v z ∈ (E.φ v).range ↔ ∀ x, dual z (q₃ (Pi.mulSingle v x)) = 1)

end DescentObstruction

/-- The annihilator and the empty rational fibre calculation on the same
parameter group as the auxiliary average, with local duality explicit. -/
def DescentObstructionStatement : Prop :=
  DescentAnnihilatorStatement.{0,0} → DescentEmptyStatement.{0} →
  DescentRootsStatement.{0} → DescentRatioStatement.{0} → DescentAdjustmentStatement.{0,0} →
  DescentGaugeStatement.{0} → DescentWeylComparisonStatement.{0} → DescentPrimitiveStatement.{0} →
  DescentOrbitStatement.{0,0} →
  ∀ {F : Type} [Field F] [NumberField F] {X : Triplet F} {V : Finset (Place F)}
    {R : DescentChart X.L} [IsTopologicalGroup R.A]
    {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C] {P : InertiaCover X.L A C}
    {S : Type} [CommGroup S] {π : R.B →* S} {s₀ : S}
    {M : Model X V R P π s₀} {σ : X.base.W →* MulAut S}
    (E : Edges M σ) (p : Classes M → R.Parameters), Function.Injective p → E.Tests p →
    (∀ z, z ∈ Set.range p ↔ z ∈ fibre E.p₁ E.p₂ E.r (fun v => (E.φ v).range) E.s E.a) →
    ∀ {Γ : Type} [Group Γ] [TopologicalSpace Γ] {D : CoeffComplex Γ} [Subsingleton D.A]
      [TopologicalSpace D.H0] [IsTopologicalGroup D.H0]
      (T : Outside V → Type) [∀ v, CommGroup (T v)] [∀ v, TopologicalSpace (T v)]
      (Q₁ Q₂ : Type) [CommGroup Q₁] [CommGroup Q₂] [TopologicalSpace Q₁] [TopologicalSpace Q₂]
      (q₁ : Q₁ →ₜ* D.H0) (q₂ : Q₂ →ₜ* D.H0) (q₃ : (∀ v, T v) →ₜ* D.H0)
      (dual : R.Parameters ≃* (D.H0 →ₜ* ℂˣ)),
      DescentObstruction.Pairings E q₁ q₂ q₃ dual →
      DescentObstruction.Bounds V (imageGroup q₁ q₂ q₃) →
      DescentObstruction.Criterion (D := D) V q₁ q₂ q₃ (homogeneousGroup E) (Classes M)
        (fun j => dual (p j))

end Langlands.Stabilization.Descent
