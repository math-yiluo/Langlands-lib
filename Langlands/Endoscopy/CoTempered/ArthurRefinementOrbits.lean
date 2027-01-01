import Langlands.Endoscopy.CoTempered.ArthurLeviOrbit
import Langlands.Endoscopy.GenericIntertwining.InducedStep

/-! # Testing compact orbits at a parabolic refinement -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open GenericIntertwining Aubert.General
open scoped ENNReal
universe g h u

namespace ArthurSection
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D : Parabolic G} {w : Lift D D}
    {H : Type h} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {E : Parabolic H} {v : Lift E E}

/-- The radical level cut out by the compact subgroup of the regular model. -/
def radicalLevel (C : ArthurSection D w.pullback) : OpenSubgroup D.N where
  toSubgroup := C.K.subgroupOf D.N
  isOpen' := C.openK.preimage continuous_subtype_val

/-- Scale and invariance at the two prescribed levels. -/
def SameLevelMass (C : ArthurSection D w.pullback) (B : ArthurSection E v.pullback) : Prop :=
  ∃ m : ℝ≥0∞, m ≠ 0 ∧ m ≠ ⊤ ∧ C.Calibrated C.radicalLevel m ∧ B.Calibrated B.radicalLevel m

end ArthurSection

/-- Include the moving group of a product model through the outer Levi. -/
def refinedLevi {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {Q L U : Subgroup G} (P : OuterParabolic Q L U)
    {H : Type h} [Group H] [TopologicalSpace H] {W : Type u} [Group W] [TopologicalSpace W]
    (θ : L ≃ₜ* W × H) : LeviInsertion G H W := ⟨Q, L, U, P.split, θ⟩

/-- The Levi intersection determines the full moving radical. For the last
reflection use the opposite outer radical and the preserved inner radical. -/
def ArthurRefinementOrbitsStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {Q L U : Subgroup G} (P : OuterParabolic Q L U)
    (S : Refinement P) {D : Parabolic G} {w : Lift D D} (C : ArthurSection D w.pullback),
    D.N = S.N → (∀ x : Q, x.val ∈ C.K → (P.split.projection x).val ∈ C.K) →
    (∀ {H : Type h} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
      [NonarchimedeanGroup H] {E : Parabolic H} {v : Lift E E}
      {W : Type u} [Group W] [TopologicalSpace W] (θ : L ≃ₜ* W × H)
      (B : ArthurSection E v.pullback),
      (∀ l : L, l.val ∈ S.N ↔ (θ l).1 = 1 ∧ (θ l).2 ∈ E.N) →
      (∀ n : E.N, (θ.symm (1,n.val)).val ∈ C.K ↔ n.val ∈ B.K) →
      Jacquet.Localization.IsLimitOfCompactSubgroups E.N → C.SameLevelMass B →
      (refinedLevi P θ).Tests C B) ∧
    ∀ {F : Parabolic G} {a : Lift F F} (B : ArthurSection F a.pullback) (p : D.P),
      F.N = U → w.rep⁻¹ = p.val * a.rep⁻¹ →
      (∀ n : U, a.rep⁻¹ * n.val * a.rep ∈ Q → n.val = 1) →
      (∀ l : L, l.val ∈ S.N → a.rep⁻¹ * l.val * a.rep ∈ S.N) →
      (∀ n : U, n.val ∈ C.K ↔ n.val ∈ B.K) →
      Jacquet.Localization.IsLimitOfCompactSubgroups F.N → C.SameLevelMass B →
      ∃ rad : F.N ≤ D.N, C.OrbitData B (MonoidHom.id G) (fun n => rad n.property)

end Langlands.Endoscopy.CoTempered
