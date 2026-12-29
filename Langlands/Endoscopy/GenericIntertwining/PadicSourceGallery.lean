import Langlands.Endoscopy.GenericIntertwining.PadicProductLaws

/-! # The source same-Levi identities from products of length at most one -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
open Langlands.LocalFactor.CommonClosureWeilDeligne
open ClassicalTits ClassicalWeight ArthurNormalization Aubert.General
open scoped Classical

universe u v g y t w l

/-- A reduction for the p-adic classical normalizers. For each first step of
length zero or one, use the unnormalized product on additive triples and the
Plancherel comparison in the two directions. Their dense open sets may vary
with the parabolics. Assume existence of the normalized values on the imaginary
axis, and that the block twists detect every nonzero restricted coroot. -/
def PadicSourceGalleryStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type y} [AddCommGroup V] [Module ℂ V]
    {ι : Type t} [Fintype ι] {η : Type w} (std : η → Parabolic G) (M : Subgroup G)
    {k : Kind} {n : ℕ} {B : Type l} [Field B]
    (C : Conventions.{u,v} F E) (A : Frame k n B G) (L : Levi k n) (wt : ι → Lattice n)
    (pair : Weight n → Pair.{u,v} F E)
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (K : Subgroup G) (σ : (ι → ℂ) → Representation ℂ M V)
    (I : ∀ z, SameLeviFamily M (σ z)),
    let S := parabolicsWithLevi std M
    let d := chamberDistance std M
    let r := normalizingFactor std M C (frameWeightData A L wt pair cont)
    ChamberDistance S d →
    (∀ β ∈ (coroots k n).image (restrict L), β ≠ 0 → ∃ i, β (wt i) ≠ 0) →
    (∀ P ∈ S, ∀ g : G, ∃ a ∈ P.P, ∃ b ∈ K, g = a * b) →
    (∀ P ∈ S, P.HasFlatExtensions K σ) →
    (∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S, d P Q ≤ 1 → d P R = d P Q + d Q R →
      ∃ U : Set (ι → ℂ), IsOpen U ∧ Dense U ∧ ∀ z ∈ U,
        ∀ f, I z P R f = I z Q R (I z P Q f)) →
    (∀ P ∈ S, ∀ Q ∈ S, d P Q ≤ 1 →
      ∃ U : Set (ι → ℂ), IsOpen U ∧ Dense U ∧ ∀ z ∈ U,
        ∀ f, I z Q P (I z P Q f) = (r z Q P * r z P Q) • f) →
    (∀ z : ι → ℂ, (∀ i, (z i).re = 0) →
      ∃ H, SameLeviFamily.IsNormalizedValue K S σ I r z H) →
    SameLeviFamily.SourceAxisLaws K S σ I r

end Langlands.Endoscopy.GenericIntertwining
