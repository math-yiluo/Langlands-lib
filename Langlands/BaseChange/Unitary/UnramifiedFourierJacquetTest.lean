import Langlands.BaseChange.Unitary.UnramifiedUniformFixedVectorFourierImageReduction
import Langlands.BaseChange.Unitary.UnramifiedJacquetDimension
import Langlands.BaseChange.Unitary.PrincipalSeriesInflation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Evaluation tests for a Jacquet class at a free character -/

noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries.FourierImage

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- Evaluation as a linear functional in the induced model. -/
def ev (χ : B.UnramifiedCharacter) (g : G) : B.principalSeries χ →ₗ[ℂ] ℂ where
  toFun f := B.eval χ f g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ev_U (χ : B.UnramifiedCharacter) (u : B.borel.U) (v : B.principalSeries χ) :
    ev χ 1 ((B.principalSeries χ).representation u v) = ev χ 1 v := by
  change B.eval χ v (1 * (u : G)) = B.eval χ v 1
  simpa only [Subgroup.coe_one, mul_one, one_mul, map_one, Units.val_one] using
    B.eval_mul_covariant χ v u 1 1

theorem ev_M (χ : B.UnramifiedCharacter) (t : B.borel.M) (v : B.principalSeries χ) :
    ev χ 1 ((B.principalSeries χ).representation t v) =
      (B.borel.halfModulus t : ℂ) * (χ.toMonoidHom t : ℂ) * ev χ 1 v := by
  change B.eval χ v (1 * (t : G)) = _
  simpa only [Subgroup.coe_one, mul_one, one_mul] using! B.eval_mul_covariant χ v 1 t 1

open Jacquet.Localization

/-- On a free orbit the functionals obtained from normalized intertwiners
separate classes in the ordinary Jacquet module. -/
theorem free_test [Finite B.W] (χ : B.UnramifiedCharacter)
    (hfree : Function.Injective χ.weylCharacter)
    (hd : let Q := Coinvariants (B.principalSeries χ).representation B.borel.U 1
          Module.Finite ℂ Q ∧ Module.finrank ℂ Q ≤ Nat.card B.W)
    (ψ : B.W → B.UnramifiedCharacter) (hψ : ∀ w, (ψ w).toMonoidHom = χ.weylCharacter w)
    (A : ∀ w, WeylIntertwiner χ (ψ w)) (f : B.principalSeries χ)
    (hf : ∀ w, B.eval (ψ w) (A w f) 1 = 1)
    (v : B.principalSeries χ) (hv : ∀ w, B.eval (ψ w) (A w v) 1 = 0) :
    v ∈ relations (B.principalSeries χ).representation B.borel.U 1 := by
  classical
  let _ := Fintype.ofFinite B.W
  let ρ := (B.principalSeries χ).representation
  let N := relations ρ B.borel.U 1
  let Q := Coinvariants ρ B.borel.U 1
  have : Module.Finite ℂ Q := hd.1
  let L (w : B.W) := (ev (ψ w) 1).comp (A w).toLinearMap
  have hL (w : B.W) : N ≤ LinearMap.ker (L w) := by
    apply (relations_le_ker_iff ..).mpr
    intro u z
    change ev (ψ w) 1 (A w (ρ u z)) = (1 : ℂ) • ev (ψ w) 1 (A w z)
    rw [Representation.IntertwiningMap.isIntertwining _ _ (A w), ev_U, one_smul]
  let φ (w : B.W) : Module.Dual ℂ Q := N.liftQ (L w) (hL w)
  let b (w : B.W) := (Units.coeHom ℂ).comp (B.borel.halfModulus * χ.weylCharacter w)
  have hb : Function.Injective b := by
    intro w w' he
    apply hfree
    apply mul_left_cancel (a := B.borel.halfModulus)
    ext t
    exact DFunLike.congr_fun he t
  let F : Module.Dual ℂ Q →ₗ[ℂ] (B.borel.M → ℂ) :=
    LinearMap.pi fun t => LinearMap.applyₗ (N.mkQ (ρ t f))
  have hli : LinearIndependent ℂ φ := by
    apply LinearIndependent.of_comp F
    have he : F ∘ φ = (fun w => (b w : B.borel.M → ℂ)) := by
      funext w t
      change ev (ψ w) 1 (A w (ρ t f)) = (B.borel.halfModulus t : ℂ) * (χ.weylCharacter w t : ℂ)
      rw [Representation.IntertwiningMap.isIntertwining _ _ (A w), ev_M, hψ]
      change _ * B.eval (ψ w) (A w f) 1 = _
      rw [hf, mul_one]
    rw [he]
    exact (linearIndependent_monoidHom B.borel.M ℂ).comp b hb
  have hspan : Submodule.span ℂ (Set.range φ) = ⊤ := by
    apply hli.span_eq_top_of_card_eq_finrank'
    apply le_antisymm hli.fintype_card_le_finrank
    rw [Subspace.dual_finrank_eq, ← Nat.card_eq_fintype_card]
    exact hd.2
  apply (Submodule.Quotient.mk_eq_zero N).mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ (N.mkQ v)).mp
  intro l
  have hl : l ∈ Submodule.span ℂ (Set.range φ) := hspan.symm ▸ Submodule.mem_top
  induction hl using Submodule.span_induction with
  | mem l hl => obtain ⟨w, rfl⟩ := hl; exact hv w
  | zero => rfl
  | add _ _ _ _ ha hb => rw [LinearMap.add_apply, ha, hb, add_zero]
  | smul a _ _ ha => rw [LinearMap.smul_apply, ha, smul_zero]

end Langlands.BaseChange.Unitary.PrincipalSeries.FourierImage
