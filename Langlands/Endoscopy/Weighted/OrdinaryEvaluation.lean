import Langlands.Endoscopy.Weighted.OrdinaryChart

/-! # Evaluation of the ordinary class weight in toral coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalLieFamily.OrdinaryChart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois Nonstandard Langlands.Ngo.Nonstandard
open LocalDuality GeometricLie
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
  {b : RegularParameter π ρ S} {X : ToralPoint D (SeparableClosure F)}

/-- A fixed dual point realizes the given weight and its inverse evaluates
on the transported cocharacter lattice by the function `χ`. -/
def Evaluates (A : U.OrdinaryChart b X) (w : (U.family.data b).C → ℂ) (χ : D.Y → ℂ) : Prop :=
  ∃ κ : fixedDual (torusAction F (SeparableClosure F) A.T),
    w = A.character κ ∧ ∀ y, ((κ⁻¹).val (Multiplicative.ofAdd (A.cocharacters y)) : ℂ) = χ y

theorem evaluates_one (A : U.OrdinaryChart b X) :
    A.Evaluates (fun _ => 1) (fun _ => 1) := by
  refine ⟨1, ?_, ?_⟩
  · funext a
    simp only [character, classWeight_eq, inv_one, map_one]
    rfl
  · intro y
    rw [inv_one]
    rfl

variable {w v : (U.family.data b).C → ℂ} {χ : D.Y → ℂ}

theorem Evaluates.unique {A : U.OrdinaryChart b X}
    (h : A.Evaluates w χ) (h' : A.Evaluates v χ) : w = v := by
  obtain ⟨κ, rfl, hk⟩ := h
  obtain ⟨κ', rfl, hl⟩ := h'
  have he : κ⁻¹ = κ'⁻¹ := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro y
    obtain ⟨z, hz⟩ := A.cocharacters.surjective y.toAdd
    apply Units.ext
    have hz' := (hk z).trans (hl z).symm
    rw [hz] at hz'
    exact hz'
  rw [inv_injective he]

theorem Evaluates.presents {k : Type*} [Field k] [Finite k]
    {π₀ : Gal(AlgebraicClosure k/k) →* Γ} {P : LabelField π₀ π}
    {l : ToralLabel D (AlgebraicClosure k)} {x : ToralPoint D P.tame.tameField}
    {A : U.OrdinaryChart b (P.tame.geometricPoint x)}
    (h : A.Evaluates w χ)
    (ht : ConjugateToralChartStatement S ρ π.proj C.P C.L.weight)
    (hl : HasToralLabel P.grading.graded x l)
    (H : OrdinaryKernelStatement.{u}) (hM : IsQuasiSplit C.M) :
    (A.labelled ht hl).Presents A.index w χ := by
  obtain ⟨κ, rfl, hk⟩ := h
  exact A.presents ht hl H hM κ hk

end Langlands.Endoscopy.Weighted.LocalLieFamily.OrdinaryChart
