import Langlands.Representation.RealReductive.UnitaryEulerPoincare.SignComplex
import Langlands.Representation.RealReductive.UnitaryEulerPoincareAssociationStatement

noncomputable section

set_option autoImplicit false

universe w

namespace Langlands.RealReductive.UnitaryEulerPoincare

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

/-- An irreducible representation of a Lie algebra with one element is a line. -/
theorem exists_span_eq_top_of_irreducible {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [Subsingleton L] {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (h : IsIrreducibleLieRepresentation ρ) : ∃ v : V, v ≠ 0 ∧ (ℂ ∙ v) = ⊤ := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨v, hv, ?_⟩
  have hinv : ∀ (X : L), ∀ x ∈ (ℂ ∙ v), ρ X x ∈ (ℂ ∙ v) := by
    intro X x _
    rw [Subsingleton.elim X 0, map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  rcases h2 (ℂ ∙ v) hinv with h0 | htop
  · exact absurd (Submodule.span_singleton_eq_bot.mp h0) hv
  · exact htop

/-- The sign for `n = 0`: the representations are lines and `θ_F = ±1`. -/
theorem sign_exists_zero (σ : AlgebraInvolution ℝ (MatrixAlgebra 0))
    (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ξK : Representation ℂ σ.unitary W)
    (ξ : HarrisUnitaryLieAlgebra 0 Unit →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hirr : IsIrreducibleLieRepresentation ξ)
    (F : HilbertRepresentation.{0, w} (ComplexGroup 0)) [FiniteDimensional ℂ F.Space]
    (ξF : HarrisUnitaryLieAlgebra 0 Bool →ₗ⁅ℂ⁆ Module.End ℂ F.Space)
    (hirrF : IsIrreducibleLieRepresentation ξF)
    (θF : F.Space →L[ℂ] F.Space) (hθF2 : θF ∘L θF = ContinuousLinearMap.id ℂ F.Space) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ (δ : ComplexGroup 0) (γ : σ.unitary), IsConj (σ.twistedNorm δ) (γ : ComplexGroup 0) →
        LinearMap.trace ℂ F.Space (F.action δ ∘L θF).toLinearMap =
          ε * LinearMap.trace ℂ W (ξK γ) := by
  have : ∀ I : Type, Subsingleton (HarrisUnitaryLieAlgebra 0 I) := fun I =>
    ⟨fun X Y => HarrisUnitaryLieAlgebra.ext (funext fun _ => Matrix.ext fun i => i.elim0)⟩
  obtain ⟨w, hw, hW⟩ := exists_span_eq_top_of_irreducible ξ hirr
  obtain ⟨v, hv, hF⟩ := exists_span_eq_top_of_irreducible ξF hirrF
  have hmem : ∀ x : F.Space, ∃ a : ℂ, a • v = x := fun x =>
    Submodule.mem_span_singleton.mp (hF ▸ Submodule.mem_top)
  obtain ⟨μ, hμ⟩ := hmem (θF v)
  have hθ : ∀ x, θF x = μ • x := by
    intro x
    obtain ⟨a, rfl⟩ := hmem x
    rw [map_smul, ← hμ, smul_comm]
  have hμμ : μ * μ = 1 := by
    have h := congrArg (fun f : F.Space →L[ℂ] F.Space => f v) hθF2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hθ, smul_smul] at h
    exact smul_left_injective ℂ hv (h.trans (one_smul ℂ v).symm)
  have hdW : Module.finrank ℂ W = 1 := by
    rw [← finrank_top ℂ W, ← hW, finrank_span_singleton hw]
  have hdF : Module.finrank ℂ F.Space = 1 := by
    rw [← finrank_top ℂ F.Space, ← hF, finrank_span_singleton hv]
  refine ⟨μ, mul_self_eq_one_iff.mp hμμ, fun δ γ _ => ?_⟩
  have hδ : δ = 1 := Units.ext (funext fun _ => Matrix.ext fun i => i.elim0)
  have hγ : γ = 1 := Subtype.ext (Units.ext (funext fun _ => Matrix.ext fun i => i.elim0))
  subst hδ hγ
  have h1 : (F.action 1 ∘L θF).toLinearMap = μ • LinearMap.id := by
    apply LinearMap.ext
    intro x
    simp [hθ]
  rw [h1, map_one, map_smul, LinearMap.trace_id, LinearMap.trace_one, hdW, hdF, smul_eq_mul]

/-- The sign `ε` of the extension `θ_F` (statement's clause (0)), for every `n`. -/
theorem sign_exists {n p : ℕ} (σ : AlgebraInvolution ℝ (MatrixAlgebra n))
    (hσ : ∀ X : MatrixAlgebra n, σ X () = signatureMatrix n p * star (X ()) * signatureMatrix n p)
    (κ : Fin n → ℤ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ξK : Representation ℂ σ.unitary W)
    (ξ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hirr : IsIrreducibleLieRepresentation ξ)
    (hhw : IsHarrisUnitaryHighestWeight ξ (fun _ => κ)) (hdiff : IsUnitaryDifferential σ ξK ξ)
    (F : HilbertRepresentation.{0, w} (ComplexGroup n)) [FiniteDimensional ℂ F.Space]
    (ξF : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ F.Space)
    (hirrF : IsIrreducibleLieRepresentation ξF)
    (hhwF : IsHarrisUnitaryHighestWeight ξF (fun b => baseChangeWeight κ (!b)))
    (hdiffF : ∀ (c : ℝ → ComplexGroup n) (X : MatrixAlgebra n), IsComplexTangent c X →
      ∀ x : F.Space, HasDerivAt (fun t => F.action (c t) x) (ξF (complexification X) x) 0)
    (θF : F.Space →L[ℂ] F.Space)
    (hθF : ∀ g : ComplexGroup n, θF ∘L F.action g = F.action (σ.inverseUnits g) ∘L θF)
    (hθF2 : θF ∘L θF = ContinuousLinearMap.id ℂ F.Space) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ (δ : ComplexGroup n) (γ : σ.unitary), IsConj (σ.twistedNorm δ) (γ : ComplexGroup n) →
        LinearMap.trace ℂ F.Space (F.action δ ∘L θF).toLinearMap =
          ε * LinearMap.trace ℂ W (ξK γ) := by
  cases n with
  | zero => exact sign_exists_zero σ W ξK ξ hirr F ξF hirrF θF hθF2
  | succ m =>
    exact sign_exists_succ κ σ hσ W ξK ξ hirr hhw hdiff F ξF hirrF hhwF hdiffF θF hθF hθF2

end Langlands.RealReductive.UnitaryEulerPoincare
