import Langlands.Representation.RealReductive.CompactCartanLowestWeightQuotient
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.CompactMaschke
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Hilbert realization of the finite-dimensional lowest weight representation -/

noncomputable section

open scoped TensorProduct
open Langlands.Archimedean

set_option autoImplicit false

universe u v w s

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In finite dimension, continuous orbit maps give a jointly continuous Hilbert
representation by taking the associated bounded linear operators. -/
def HilbertRepresentation.ofFiniteDimensionalAction
    {G : Type v} [Group G] [TopologicalSpace G]
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (ρ : Representation ℂ G E) (hρ : ∀ x : E, Continuous fun g => ρ g x) :
    HilbertRepresentation.{v, w} G where
  Space := E
  action := (Module.End.toContinuousLinearMap E).toAlgHom.toMonoidHom.comp ρ
  continuous_action :=
    CompactMaschke.continuous_apply_of_continuous ρ hρ continuous_fst continuous_snd

namespace RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

omit [IsTopologicalGroup G] in
private theorem hilbertIrreducible_of_intertwines
    {V : Type s} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    (hρ : ρ.IsIrreducible) {F : HilbertRepresentation.{v, w} G} (e : V ≃ₗ[ℂ] F.Space)
    (he : ∀ g x, e (ρ g x) = F.action g (e x)) : F.IsIrreducible := by
  let : ρ.IsIrreducible := hρ
  let : Nontrivial V := by
    refine not_subsingleton_iff_nontrivial.mp fun hV => ?_
    have h : (⊥ : Submodule ℂ V) = ⊤ := Subsingleton.elim _ _
    have h' : (⊥ : Subrepresentation ρ) = ⊤ := Subrepresentation.toSubmodule_injective h
    exact IsSimpleOrder.bot_ne_top h'
  refine ⟨e.injective.nontrivial, fun W _ hW => ?_⟩
  let U : Subrepresentation ρ :=
    ⟨W.comap e.toLinearMap, fun g x hx => by
      change e (ρ g x) ∈ W
      rw [he g x]
      exact hW g (e x) hx⟩
  rcases eq_bot_or_eq_top U with hU | hU
  · left
    apply Submodule.comap_injective_of_surjective e.surjective
    have h : W.comap e.toLinearMap = ⊥ := congrArg Subrepresentation.toSubmodule hU
    rw [h, Submodule.comap_bot, LinearMap.ker_eq_bot.mpr e.injective]
  · right
    apply Submodule.comap_injective_of_surjective e.surjective
    exact congrArg Subrepresentation.toSubmodule hU

/-- An irreducible finite-dimensional representation with continuous coefficients
and a Lie action differentiating the exponential coefficients has a Hilbert
model whose Harish-Chandra actions on the full carrier agree with the given ones. -/
theorem exists_hilbertModelOfFiniteDimensionalAction
    {V : Type s} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hρ : ρ.IsIrreducible)
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hc : ∀ (x : V) (ℓ : Module.Dual ℂ V), Continuous fun g => ℓ (ρ g x))
    (hd : ∀ (X : R.lieAlgebra) (x : V) (ℓ : Module.Dual ℂ V),
      HasDerivAt (fun t : ℝ => ℓ (ρ (R.exp (t • X)) x)) (ℓ (d ((1 : ℂ) ⊗ₜ[ℝ] X) x)) 0) :
    ∃ F : HilbertRepresentation.{v, w} G, FiniteDimensional ℂ F.Space ∧ F.IsIrreducible ∧
      ∃ e : V ≃ₗ[ℂ] harishChandraSpace R F.toFrechet,
        (∀ (k : R.maximalCompact) (x : V),
          e (ρ (k : G) x) = harishChandraKAction R F.toFrechet k (e x)) ∧
        ∀ X x, e (d X x) = harishChandraLieAction R F.toFrechet X (e x) := by
  let ι := ULift.{w} (Fin (Module.finrank ℂ V))
  let b : Module.Basis ι ℂ V := (Module.finBasis ℂ V).reindex Equiv.ulift.symm
  let E := EuclideanSpace ℂ ι
  let c : (ι → ℂ) ≃L[ℂ] E := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => ℂ)).symm
  let e : V ≃ₗ[ℂ] E := b.equivFun.trans c.toLinearEquiv
  let ρE : Representation ℂ G E := (e.conjAlgEquiv ℂ).toAlgHom.toMonoidHom.comp ρ
  have hcE (x : E) : Continuous fun g => ρE g x := by
    change Continuous fun g => c (b.equivFun (ρ g (e.symm x)))
    exact c.continuous.comp (continuous_pi fun i => hc (e.symm x) (b.coord i))
  let F := HilbertRepresentation.ofFiniteDimensionalAction ρE hcE
  have hF : FiniteDimensional ℂ F.Space := by
    change FiniteDimensional ℂ E
    infer_instance
  let : FiniteDimensional ℂ F.toFrechet.Space := hF
  have he (g : G) (x : V) : e (ρ g x) = F.action g (e x) := by
    change e (ρ g x) = e (ρ g (e.symm (e x)))
    rw [e.symm_apply_apply]
  have hDeriv (X : R.lieAlgebra) (x : F.Space) :
      HasLieDerivativeFrechet R F.toFrechet X x (e (d ((1 : ℂ) ⊗ₜ[ℝ] X) (e.symm x))) := by
    let y := d ((1 : ℂ) ⊗ₜ[ℝ] X) (e.symm x)
    have h : HasDerivAt (fun t : ℝ => b.equivFun (ρ (R.exp (t • X)) (e.symm x)))
        (b.equivFun y) 0 :=
      hasDerivAt_pi.mpr fun i => hd X (e.symm x) (b.coord i)
    have hc' := (c.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
    change HasDerivAt (fun t : ℝ => F.action (R.exp (t • X)) x) (e y) 0 at hc'
    have ht := hc'.tendsto_slope_zero
    simp only [zero_add, zero_smul, R.exp_zero, map_one, one_apply_eq_self] at ht
    exact ht
  have hmem (x : F.toFrechet.Space) : x ∈ harishChandraSpace R F.toFrechet := by
    refine ⟨(mem_kFiniteVectors_iff _ _ _).mpr inferInstance, ?_⟩
    intro Xs
    refine ⟨fun X => ?_, hcE _⟩
    have h := hDeriv X (iteratedLieDerivativeFrechet R F.toFrechet Xs x)
    rw [iteratedLieDerivativeFrechet_cons, h.lieDerivativeFrechet_eq]
    exact h
  let eHC : V ≃ₗ[ℂ] harishChandraSpace R F.toFrechet :=
    { toFun := fun x => ⟨e x, hmem (e x)⟩
      invFun := fun y => e.symm (y : F.toFrechet.Space)
      left_inv := e.symm_apply_apply
      right_inv := fun y => Subtype.ext (e.apply_symm_apply (y : F.toFrechet.Space))
      map_add' := fun x y => Subtype.ext (e.map_add x y)
      map_smul' := fun c x => Subtype.ext (e.map_smul c x) }
  refine ⟨F, hF, hilbertIrreducible_of_intertwines hρ e he, eHC,
    fun k x => Subtype.ext (he k x), fun X x => ?_⟩
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul]
    congr 1
    apply Subtype.ext
    rw [(isHarishChandraModuleOf_harishChandra R F.toFrechet).2.1 X]
    have h := (hDeriv X (e x)).lieDerivativeFrechet_eq
    rw [e.symm_apply_apply] at h
    exact h.symm
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]

/-- The finite-dimensional factor of lowest weight `-2ρ` for a compact Cartan
has an irreducible Hilbert realization with the indicated lowest weight in its
Harish-Chandra module. -/
theorem exists_hilbertLowestWeightRepresentation
    {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ) :
    ∃ F : HilbertRepresentation.{v, w} G, FiniteDimensional ℂ F.Space ∧ F.IsIrreducible ∧
      ∃ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet))
        (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)),
        IsHarishChandraModuleOf R F.toFrechet ρ d ∧
        ∃ f : harishChandraSpace R F.toFrechet, f ≠ 0 ∧
          (∀ X : 𝔱, d ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) f = (-((2 • rho Δ) X)) • f) ∧
          ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), d Y f = 0 := by
  obtain ⟨V, _, _, _, ρ, d, hi, hc, hd, f, hf, hw, hn⟩ :=
    R.exists_irreducibleLowestWeightRepresentation h𝔱 hΔ
  obtain ⟨F, hF, hirr, e, _, he⟩ := R.exists_hilbertModelOfFiniteDimensionalAction ρ hi d hc hd
  refine ⟨F, hF, hirr, _, _, isHarishChandraModuleOf_harishChandra R F.toFrechet, e f,
    fun h => hf (e.injective (h.trans e.map_zero.symm)), ?_, ?_⟩
  · intro X
    rw [← he, hw X, map_smul]
  · intro α hα Y hY
    rw [← he, hn α hα Y hY, map_zero]

end RealReductiveGroup

end Langlands.RealReductive
