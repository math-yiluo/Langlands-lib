import Langlands.Stabilization.Geometric.AdmissibleTests

/-! # Unipotent basis evaluations on admissible tests -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S}

/-- The coefficient sequence of the local generalized Weyl polynomial. -/
def GlobalKGroup.weylCoefficients (G : GlobalKGroup F) (S : Finset (Place F)) (w : S)
    (x : G.Points S) : ℕ → placeCompletion F w.val :=
  (G.weylTuple S x w).coeff

/-- Each test has topological support contained in the central torus translates
of some compact subset of the height domain. -/
def GeometricTests.CompactModTorus (T : GeometricTests ζ S) : Prop :=
  letI := GeometricTests.domainTopology Z S
  ∀ f : T.space, ∃ K : Set (Z.Domain S), IsCompact K ∧
    ∀ x ∈ T.support f, ∃ y ∈ K, ∃ t : Z.Points S,
      x = ⟨y.1, Z.embedAt S y.1 t * y.2.val⟩

/-- The test space is closed under cutting out clopen sets of local Weyl coefficients. -/
def GeometricTests.WeylCutoffs (T : GeometricTests ζ S) (w : S) : Prop :=
  ∀ U : Set (ℕ → placeCompletion F w.val), IsClopen U → ∀ f : T.space,
    ((G.weylCoefficients S w ∘ GeometricTests.forgetHeight Z S) ⁻¹' U).indicator f.val ∈ T.space

/-- The stably null tests are the common kernel of forms each supported
on one fibre of the local coefficient map. -/
def DistributionBasis.StableFibreKernels (D : DistributionBasis ζ S T) (w : S) : Prop :=
  ∃ B : Set (T.space →ₗ[ℂ] ℂ),
    (∀ L ∈ B, ∃ a : ℕ → placeCompletion F w.val, ∀ f : T.space,
      Disjoint (T.support f) {x | G.weylCoefficients S w x = a} → L f = 0) ∧
    ∀ f : T.space, f ∈ D.stablyNull ↔ ∀ L ∈ B, L f = 0

/-- In a part supported over the identity, restriction to admissible tests preserves
independence. For the extended basis on unstable tests one omits the stable indices.
The cutoff is made at a finite place already in `S`. -/
def AdmissibleUnipotentIndependenceStatement
    (F : Type u) [Field F] [NumberField F] (G : GlobalKGroup F)
    (Z : GlobalCentralTorus G) (ζ : Z.Character) (S : Finset (Place F))
    (T : GeometricTests ζ S) (D : DistributionBasis ζ S T)
    (v : FinitePlace F) (hv : Sum.inr v ∈ S)
    (_hcompact : T.CompactModTorus) (_hcut : T.WeylCutoffs ⟨Sum.inr v, hv⟩)
    (p : ζ.Part S) (_hunip : ∀ i : D.gamma p, (⟨p, i⟩ : D.Γ) ∈ D.Γunip) : Prop :=
  (∀ f : T.space, ∃ g ∈ T.adm, (∀ L : D.U p, L.val g = L.val f) ∧
    (D.StableFibreKernels ⟨Sum.inr v, hv⟩ → f ∈ D.stablyNull → g ∈ D.stablyNull)) ∧
  LinearIndependent ℂ (fun i : D.gamma p => fun f : ↥T.adm => (D.A p i).val f.val) ∧
  (D.StableSpan → D.StableFibreKernels ⟨Sum.inr v, hv⟩ →
    LinearIndependent ℂ (fun i : {i : D.delta p // (⟨p, i⟩ : D.ΔE) ∉ D.Δ} =>
      fun f : ↥(T.adm ⊓ D.stablyNull) => (D.B p i.val).val f.val))

end Langlands.Stabilization.Geometric
