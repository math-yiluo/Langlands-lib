import Langlands.Endoscopy.Real.OrthogonalParityStatement

/-! # The fibres of the map from special to full orthogonal parameters -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Parameter Weil.Archimedean

universe u

namespace OrthogonalSection

section
variable (m : ℕ) {Γ : Type u} [Group Γ] (χ : Γ →* ℤˣ)
  (P : (Γ →* ComplexGL (2 * (m + 1))) → Prop)

/-- Sections with the indicated test on the standard representation. -/
abbrev Rep := {φ : OrthogonalSection m χ // P φ.toGL}

/-- Conjugation by the dual group inside the L-group. -/
def specialConjugacy : Setoid (Rep m χ P) where
  r φ ψ := ∃ h : dual m, ∀ γ, SemidirectProduct.inl h * φ.val.val γ =
    ψ.val.val γ * SemidirectProduct.inl h
  iseqv := by
    constructor
    · exact fun φ => ⟨1, fun γ => by simp⟩
    · rintro φ ψ ⟨h, hh⟩
      exact ⟨h⁻¹, fun γ => by
        rw [map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, hh, mul_inv_cancel_right]⟩
    · rintro φ ψ σ ⟨h, hh⟩ ⟨k, hk⟩
      exact ⟨k * h, fun γ => by rw [map_mul, mul_assoc, hh, ← mul_assoc, hk, mul_assoc]⟩

abbrev Classes := Quotient (specialConjugacy m χ P)

/-- General linear conjugacy on representations satisfying `P`. -/
abbrev LinearClasses := Quotient (conjugacy (fun ρ : {ρ : Γ →* ComplexGL (2 * (m + 1)) // P ρ} =>
  fun t => ρ.val t))

/-- Forget the special class by taking the general linear class of the standard image. -/
def standardClass : Classes m χ P → LinearClasses m P :=
  Quotient.lift (fun φ => Quotient.mk _ ⟨φ.val.toGL, φ.property⟩) (by
    rintro φ ψ ⟨h, hh⟩
    apply Quotient.sound
    let r := (orthogonalGL m).comp (standard m χ)
    refine ⟨r (SemidirectProduct.inl h), fun γ => ?_⟩
    change r _ * r (φ.val.val γ) = r (ψ.val.val γ) * r _
    rw [← map_mul, hh, map_mul])

/-- The image is cut out by the parity and determinant test. The number of
special classes over an image is one exactly for an outer-stable class. -/
def HasExpectedFibres : Prop :=
  (∀ c : LinearClasses m P, c ∈ Set.range (standardClass m χ P) ↔
    ∃ ρ : {ρ : Γ →* ComplexGL (2 * (m + 1)) // P ρ},
      Quotient.mk (conjugacy (fun τ : {τ : Γ →* ComplexGL (2 * (m + 1)) // P τ} =>
        fun t => τ.val t)) ρ = c ∧ ForEvenO (m + 1) (complexSign χ) ρ.val) ∧
  ∀ φ : Rep m χ P,
    let fibre := {x : Classes m χ P //
      standardClass m χ P x = standardClass m χ P (Quotient.mk _ φ)}
    Finite fibre ∧ (φ.val.Stable → Nat.card fibre = 1) ∧ (¬ φ.val.Stable → Nat.card fibre = 2)
end

/-- Pull the sign character back from the Weil component of the L-source. -/
def lSign (k : LocalKind) {W : Type u} [Group W] (χ : W →* ℤˣ) : LSource k W →* ℤˣ :=
  χ.comp (weilProj k W)

/-- Both special linear groups act trivially on the based root datum. -/
def aSign (k : LocalKind) {W : Type u} [Group W] (χ : W →* ℤˣ) : ASource k W →* ℤˣ :=
  (lSign k χ).comp (MonoidHom.fst _ _)

section
variable (m : ℕ) (k : LocalKind) {W : Type u} [Group W] [TopologicalSpace W] (χ : W →* ℤˣ)

abbrev SpecialLClass := Classes m (lSign k χ) (IsL (k := k) (W := W))
abbrev SpecialAClass := Classes m (aSign k χ) (IsA (k := k) (W := W))

def toLClass : SpecialLClass m k χ → LClass k W (2 * (m + 1)) :=
  standardClass m (lSign k χ) _

def toAClass : SpecialAClass m k χ → AClass k W (2 * (m + 1)) :=
  standardClass m (aSign k χ) _
end

end OrthogonalSection

open OrthogonalSection

/-- Image and exact fibre sizes on both types of local parameter classes. -/
def OrthogonalParameterFibreStatement : Prop :=
  ∀ (m : ℕ) (k : LocalKind) {W : Type u} [Group W] [TopologicalSpace W] (χ : W →* ℤˣ),
    HasExpectedFibres m (lSign k χ) (IsL (k := k) (W := W)) ∧
    HasExpectedFibres m (aSign k χ) (IsA (k := k) (W := W))

/-- An actual real Weil section with semisimple continuous standard image
whose closure in the general linear group is compact. -/
abbrev RealTemperedSection (m : ℕ) (d : ℝˣ) (r : ℂ) (hr : r ^ 2 = algebraMap ℝ ℂ d.val) :=
  {φ : Rep m (lSign .archimedean (realDiscriminant d r hr)) (IsL (k := .archimedean)
    (W := RealWeil)) // TemperedL (k := .archimedean) (W := RealWeil) ⟨φ.val.toGL, φ.property⟩}

/-- A stable bounded real section gives a tempered class with a singleton
fibre. If its dual centralizer is finite, its full centralizer is finite
abelian and maps onto the two signs. -/
theorem OrthogonalParameterFibreStatement.real_stable
    (hf : OrthogonalParameterFibreStatement.{0}) (hs : OrthogonalSectionStatement.{0})
    (hc : EvenParameterCentralizerStatement.{0, 0})
    {m : ℕ} {d : ℝˣ} {r : ℂ} {hr : r ^ 2 = algebraMap ℝ ℂ d.val}
    (φ : RealTemperedSection m d r hr) (ha : φ.val.val.Stable) :
    let F := toLClass m .archimedean (realDiscriminant d r hr)
    let c := F (Quotient.mk _ φ.val)
    TemperedLClass c ∧ Nat.card {x // F x = c} = 1 ∧
      (Finite φ.val.val.dualCentralizer →
        Finite (fullParameterCentralizer φ.val.val.toFull) ∧
        IsMulCommutative (fullParameterCentralizer φ.val.val.toFull) ∧
        Function.Surjective (parameterComponent φ.val.val.toFull)) := by
  exact ⟨⟨⟨φ.val.val.toGL, φ.val.property⟩, rfl, φ.property⟩,
    ((hf m .archimedean (realDiscriminant d r hr)).1.2 φ.val).2.1 ha,
    fun ht => hs.real_centralizer hc (d := d) (r := r) (hr := hr) φ.val.val ht ha⟩

end Langlands.Endoscopy.Real
