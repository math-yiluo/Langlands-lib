import Langlands.Endoscopy.CoTempered.ArthurOrbitMeasure

/-! # A Weyl quotient inside a product Levi -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open GenericIntertwining MeasureTheory Aubert.General
open scoped ENNReal
universe g h u

/-- Place the moving group in the second coordinate of a product Levi. -/
structure LeviInsertion (G : Type g) (H : Type h) (W : Type u) [Group G] [Group H] [Group W]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace W] where
  Q : Subgroup G
  L : Subgroup G
  U : Subgroup G
  split : IsSemidirectDecomposition Q L U
  θ : L ≃ₜ* W × H

namespace LeviInsertion
variable {G : Type g} {H : Type h} {W : Type u} [Group G] [Group H] [Group W]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace W] (X : LeviInsertion G H W)

/-- Inclusion in the ambient group. -/
def j : H →* G where
  toFun x := (X.θ.symm (1,x)).val
  map_one' := congrArg Subtype.val (map_one X.θ.symm)
  map_mul' x y := by
    rw [show ((1 : W), x * y) = (1,x) * (1,y) by simp,map_mul]
    rfl

/-- Projection of the outer parabolic onto its two Levi factors. -/
def project : X.Q →* W × H := X.θ.toMulEquiv.toMonoidHom.comp X.split.projection

variable [LocallyCompactSpace G] [NonarchimedeanGroup G] {D : Parabolic G} {w : Lift D D}
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {E : Parabolic H} {v : Lift E E}

/-- Test the radical by its image under the Levi projection. The compact open
subgroups need only be compatible with inclusion and projection. -/
structure Tests (C : ArthurSection D w.pullback) (B : ArthurSection E v.pullback) : Prop where
  sub : D.N ≤ X.Q
  radical : ∀ x : X.Q, x.val ∈ D.N ↔ (X.project x).1 = 1 ∧ (X.project x).2 ∈ E.N
  limit : Jacquet.Localization.IsLimitOfCompactSubgroups E.N
  mass : ∃ (K : OpenSubgroup D.N) (J : OpenSubgroup E.N) (m : ℝ≥0∞),
    IsCompact (K : Set D.N) ∧ IsCompact (J : Set E.N) ∧ m ≠ 0 ∧ m ≠ ⊤ ∧
    C.Calibrated K m ∧ B.Calibrated J m ∧
    (∀ n : E.N, n ∈ J → ∃ x : D.N, x ∈ K ∧ x.val = X.j n) ∧
    ∀ x : D.N, x ∈ K → ∃ n : E.N, n ∈ J ∧ n.val = (X.project ⟨x,sub x.property⟩).2

end LeviInsertion

/-- Transfer from the moving factor through the product Levi at a corrected
Weyl lift. No quotient map, coset bijection or measure transport is an input. -/
def ArthurLeviOrbitStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [T2Space G] {D : Parabolic G} {w : Lift D D}
    {H : Type h} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] [T2Space H] [SecondCountableTopology H]
    {E : Parabolic H} {v : Lift E E} {W : Type u} [Group W] [TopologicalSpace W]
    (X : LeviInsertion G H W) (C : ArthurSection D w.pullback) (B : ArthurSection E v.pullback)
    (p : D.P), w.rep⁻¹ = p.val * X.j v.rep⁻¹ → X.Tests C B →
    Continuous X.j ∧ ∃ rad : ∀ n : E.N, X.j n ∈ D.N,
      C.OrbitData B X.j rad ∧ C.CommonMeasure.{g,h,h} B X.j rad ∧
      ∃ ι : v.domain ≃ₜ w.domain,
        (∀ n : E.N, ι (Quotient.mk _ n) = Quotient.mk _ (⟨X.j n,rad n⟩ : D.N)) ∧
        letI := C.measurable
        letI := B.measurable
        MeasurePreserving (w.transports_pullback.quotient.symm ∘ ι ∘
          v.transports_pullback.quotient) B.μ C.μ

end Langlands.Endoscopy.CoTempered
