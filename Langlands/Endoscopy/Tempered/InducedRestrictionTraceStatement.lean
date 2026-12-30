import Langlands.Endoscopy.Tempered.WhittakerRestrictionTraceStatement
import Langlands.Endoscopy.Tempered.CommonCellStatement

/-! # Restriction of a family of normalized self-intertwiners -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification MeasureTheory Induction GenericIntertwining
open Whittaker InducedWhittaker LeviSections WhittakerRestriction
open scoped Classical
universe g r v j i

namespace InducedRestriction
variable {G M : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [Group M] [TopologicalSpace M]
    (A : ParabolicModel G M) (H : OpenSubgroup G)

/-- Projection from the intersection parabolic to the original Levi. -/
abbrev project := A.project.comp (H.toSubgroup.subtype.subgroupComap A.P)

/-- The original half modulus on the intersection. -/
def half : SmoothCharacter ℂ (Q A H) where
  toMonoidHom := A.half.toMonoidHom.comp (H.toSubgroup.subtype.subgroupComap A.P)
  isOpen_ker := A.half.isOpen_ker.preimage
    (show Continuous (H.toSubgroup.subtype.subgroupComap A.P) from
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

variable {V : Type r} [AddCommGroup V] [Module ℂ V] [MeasurableSpace G]
    (U : Subgroup G) (χ : U →* ℂˣ) (N : Subgroup M) (ξ : N →* ℂˣ)

/-- In the two-coset case, a single comparison with long representative in
`H` suffices. Its normalization is the equation before pairing. -/
def Inside (P : Parabolic G) (u : Lift P P) (τ : Representation ℂ P.M V)
    (T : (P.ind τ).IntertwiningMap (P.ind (u.act τ))) (L : Submodule ℂ (Module.Dual ℂ V)) : Prop :=
  IsSmooth (τ.comp P.split.projection) ∧ IsClosed (P.P : Set G) ∧
  ∃ (ω : L) (C : JacquetCell U) (Λ : functionals U χ (P.ind τ))
    (Λu : functionals U χ (P.ind (u.act τ))),
    ω.val ≠ 0 ∧ C.long ∈ H ∧ IsClosed (C.domain : Set G) ∧
    Topology.IsOpenEmbedding (fun b : P.P × C.domain => (b.1 : G) * C.long⁻¹ * (b.2 : G)) ∧
    IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain) ∧
    JacquetValue C χ P τ ω.val Λ ∧ JacquetValue C χ P (u.act τ) ω.val Λu ∧
    u.WhittakerEquation τ T Λ Λu

/-- Realize the unpaired operator at the given representative. In the full
cell case compare all inducing forms on the same cell. -/
def Comparison (two : Bool) {w : A.Lift} (π : Representation ℂ M V)
    (T : ParabolicModel.Operator π w) : Prop :=
  let L := functionals N ξ π
  Nontrivial L →
  ∃ Z : ParabolicModel.GenericRealization π (fun _ : Unit => w) (fun _ => T.normalized),
    let τ := Z.model.rep π
    let u := Z.lift ()
    let R := u.normalizedOperator τ (Z.family τ) (Z.scalar ())
    if two then Inside H U χ Z.model.D u τ R L else CellEquations U χ Z.model.D u τ R L

/-- Heredity on the full group, or heredity on the subgroup together with
an involution identifying the two pieces of induction. -/
def Geometry (hu : U ≤ H.toSubgroup) (two : Bool) : Prop :=
  if two then
    H.toSubgroup.index = 2 ∧ A.P ≤ H.toSubgroup ∧
    (∃ δ : G, δ ∉ H ∧ δ * δ = 1 ∧ (∀ x : G, x ∈ H ∨ ∃ h : H, x = δ * h) ∧
      Outer.Preserves δ U χ) ∧
    Cells (Q A H) (project A H) (half A H) (U.subgroupOf H.toSubgroup)
      (χ.comp (Subgroup.subgroupOfEquivOfLe hu).toMonoidHom) N ξ
  else Cells A.P A.project A.half U χ N ξ

/-- Conditions on the inducing representation on the relevant parabolic. -/
def Smooth (two : Bool) (π : Representation ℂ M V) : Prop :=
  if two then IsSmooth (π.comp (project A H)) else IsSmooth (π.comp A.project)

end InducedRestriction
open InducedRestriction

/-- Derive the ambient rank, invariance and normalized connected source trace
from the inducing rank sum, the extension on forms and unpaired equations. -/
def InducedRestrictionTraceStatement : Prop :=
  ∀ {G M : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] [Group M] [TopologicalSpace M]
    (A : ParabolicModel G M) (H : OpenSubgroup G) [LocallyCompactSpace H.toSubgroup]
    [NonarchimedeanGroup H.toSubgroup] [MeasurableSpace H.toSubgroup] [BorelSpace H.toSubgroup]
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H.toSubgroup) [ν.IsHaarMeasure],
    ν = μ.comap ((↑) : H.toSubgroup → G) → H.toSubgroup.index ≠ 0 →
    ∀ (U : Subgroup G) (χ : U →* ℂˣ) (hu : U ≤ H.toSubgroup) (N : Subgroup M) (ξ : N →* ℂˣ)
      (two : Bool) (w : A.Lift) {J : Type j} [Fintype J] {X : J → Type r}
      [∀ b, AddCommGroup (X b)] [∀ b, Module ℂ (X b)] (π : ∀ b, Representation ℂ M (X b))
      (T : ∀ b, ParabolicModel.Operator (π b) w),
    Geometry A H U χ N ξ hu two → (∀ b, Smooth A H two (π b)) →
    (∀ b, Comparison A H U χ N ξ two (π b) (T b)) →
    (∀ b (ω : functionals N ξ (π b)), ω.val.comp (T b).extension.toLinearMap = ω.val) →
    let d : ℕ := if two then 2 else 1
    d * (∑ b, Module.finrank ℂ (functionals N ξ (π b))) = H.toSubgroup.index →
    let R := fun b => A.ind (π b)
    let S := fun b => (T b).selfMap
    let Y := U.subgroupOf H.toSubgroup
    let ψ := χ.comp (Subgroup.subgroupOfEquivOfLe hu).toMonoidHom
    ∀ (hR : ∀ b, IsAdmissible (R b)) (hS : ∀ b, IsAdmissible ((R b).comp H.toSubgroup.subtype))
      (D : ∀ b, Splitting.{g,max g r,v,i} ((R b).comp H.toSubgroup.subtype)),
    (∀ b a, Outer.AtMostOne Y ψ ((D b).rep a)) →
    (∀ b, Module.finrank ℂ (functionals U χ (R b)) = d * Module.finrank ℂ (functionals N ξ (π b))) ∧
    (∀ b (ℓ : functionals U χ (R b)) y, ℓ.val (S b y) = ℓ.val y) ∧
    ConnectedTrace H.toSubgroup H.isOpen μ ν R hR hS S D Y ψ

end Langlands.Endoscopy.Tempered
