import Langlands.Stabilization.Local.WeightedCharacters.LeviCentre
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # The fixed dual Levi centre modulo its identity component

The extension and averaging arguments adapt the simple-coroot construction in
`Langlands.Endoscopy.Weighted.LeviCenterProductProof` to arbitrary universes.
-/

noncomputable section

namespace Langlands.Stabilization.Local.WeightedCharacters

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Multiplicative
open scoped Pointwise

universe u v w x

variable {H : BasedDatum.{u, v, w}} {Γ : Type x} [Group Γ]
  (ρ : Γ →* basedAutomorphisms H.datum H.base)

/-- The integral span of the simple coroots contains every coroot. -/
theorem leviCentre_simple_eq_univ (D : BasedDatum.{u, v, w}) :
    leviCentre D D.simple = leviCentre D Set.univ := by
  refine le_antisymm ?_ (fun _ h i _ => h i trivial)
  intro κ h i _
  let f : D.Y →ₗ[ℤ] Additive ℂˣ := κ.toAdditiveRight.toIntLinearMap
  have hf : Submodule.span ℤ (D.datum.coroot '' D.base.support) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact congrArg Additive.ofMul (h j hj)
  exact congrArg Additive.toMul (LinearMap.mem_ker.mp (hf (D.base.coroot_mem_span_int i)))

private theorem extend_simple (b : H.I → ℂ) :
    ∃ f : H.Y →ₗ[ℤ] ℂ, ∀ i ∈ H.simple, f (H.datum.coroot i) = b i := by
  let : DivisibleBy ℂ ℤ := divisibleByIntOfCharZero
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible ℂ).extension_property
    (Finsupp.linearCombination ℤ fun i : H.base.support => H.datum.coroot i)
    H.base.linearIndepOn_coroot (Finsupp.linearCombination ℤ fun i => b i.val)
  refine ⟨f, fun i hi => ?_⟩
  simpa only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul] using
    LinearMap.congr_fun hf (Finsupp.single ⟨i, hi⟩ 1)

/-- The principal logarithms on the simple coroots are constant on orbits.
Averaging an additive extension therefore leaves these values unchanged. -/
theorem invariantSimpleCorootLog [Finite Γ] (t : DualTorus H)
    (ht : ∀ γ, dualAction H (ρ γ).val t = t) :
    ∃ f : H.Y →+ ℂ, (∀ γ y, f ((ρ γ).val.coweightEquiv y) = f y) ∧
      ∀ i ∈ H.simple, f (H.datum.coroot i) = Complex.log (t (ofAdd (H.datum.coroot i))) := by
  let := Fintype.ofFinite Γ
  let b (i : H.I) := Complex.log (t (ofAdd (H.datum.coroot i)))
  obtain ⟨g, hg⟩ := extend_simple (H := H) b
  let f : H.Y →+ ℂ :=
    { toFun y := (∑ γ, g ((ρ γ).val.coweightEquiv y)) / (Fintype.card Γ : ℂ)
      map_zero' := by simp
      map_add' := fun y z => by simp only [map_add, Finset.sum_add_distrib, add_div] }
  refine ⟨f, ?_, ?_⟩
  · intro σ y
    have hcomp (γ : Γ) : (ρ γ).val.coweightEquiv ((ρ σ).val.coweightEquiv y) =
        (ρ (σ * γ)).val.coweightEquiv y := by rw [map_mul]; rfl
    apply congrArg (fun a : ℂ => a / (Fintype.card Γ : ℂ))
    simp only [hcomp]
    exact Equiv.sum_comp (Equiv.mulLeft σ) (fun γ => g ((ρ γ).val.coweightEquiv y))
  · intro i hi
    have hval (γ : Γ) : g ((ρ γ).val.coweightEquiv (H.datum.coroot i)) = b i := by
      have hs : (ρ γ).val.indexEquiv.symm i ∈ H.simple := by
        apply ((ρ γ).property _).mpr
        rw [Equiv.apply_symm_apply]
        exact hi
      have ht' := DFunLike.congr_fun (ht γ) (ofAdd (H.datum.coroot i))
      simp only [dualAction_apply, RootPairing.Equiv.coweightEquiv_apply,
        RootPairing.Hom.coroot_coweightMap_apply] at ht' ⊢
      rw [hg _ hs]
      exact congrArg (fun u : ℂˣ => Complex.log u) ht'
    change (∑ γ, g ((ρ γ).val.coweightEquiv (H.datum.coroot i))) / (Fintype.card Γ : ℂ) = b i
    have hn : (Fintype.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hn
/-- An invariant logarithm gives a point in the identity component with the
same evaluations as `t` on all simple coroots. -/
theorem matchSimpleInNeutral [Finite Γ] (S : Set H.I) (hS : S ⊆ H.simple)
    (t : DualTorus H) (ht : t ∈ fixedLeviCentre ρ S) :
    ∃ u ∈ fixedLeviCentreNeutral ρ S,
      ∀ i ∈ H.simple, u (ofAdd (H.datum.coroot i)) = t (ofAdd (H.datum.coroot i)) := by
  let := evaluationTopology H.Y
  obtain ⟨f, hf, hlog⟩ := invariantSimpleCorootLog ρ t ht.2
  let F : ℂ → DualTorus H := fun z =>
    Complex.expMonoidHom.toHomUnits.comp (z • f).toMultiplicative
  have hF : Set.range F ⊆ (fixedLeviCentre ρ S : Set (DualTorus H)) := by
    rintro _ ⟨z, rfl⟩
    constructor
    · intro i hi
      apply Units.ext
      change Complex.exp (z * f (H.datum.coroot i)) = 1
      rw [hlog _ (hS hi), ht.1 i hi, Units.val_one, Complex.log_one, mul_zero, Complex.exp_zero]
    · intro γ
      refine MonoidHom.ext fun y => Units.ext ?_
      change Complex.exp (z * f ((ρ γ).val.coweightEquiv y.toAdd)) = Complex.exp (z * f y.toAdd)
      rw [hf]
  have hc : Continuous F := by
    apply (continuous_induced_rng (f := fun κ : DualTorus H => fun y => κ (ofAdd y))).mpr
    refine continuous_pi fun y => Units.isEmbedding_val₀.continuous_iff.mpr ?_
    change Continuous (fun z : ℂ => Complex.exp (z * f y))
    exact Complex.continuous_exp.comp (continuous_id.mul continuous_const)
  have h0 : (1 : DualTorus H) ∈ Set.range F := by
    refine ⟨0, MonoidHom.ext fun x => Units.ext ?_⟩
    change Complex.exp (0 * f x.toAdd) = 1
    rw [zero_mul, Complex.exp_zero]
  refine ⟨F 1, (isPreconnected_range hc).subset_connectedComponentIn h0 hF ⟨1, rfl⟩, ?_⟩
  intro i hi
  apply Units.ext
  change Complex.exp (1 * f (H.datum.coroot i)) = (t (ofAdd (H.datum.coroot i)) : ℂ)
  rw [one_mul, hlog _ hi, Complex.exp_log (Units.ne_zero _)]

/-- The fixed centre is generated by the full group's fixed centre and the neutral part. -/
theorem leviCentreFixedPoints : LeviCentreFixedPointsStatement.{u, v, w, x} := by
  intro D A _ _ s S hS _
  let := evaluationTopology D.Y
  have hsub : fixedLeviCentreNeutral s S ⊆ (fixedLeviCentre s S : Set (DualTorus D)) :=
    connectedComponentIn_subset _ _
  apply Set.Subset.antisymm
  · intro t ht
    obtain ⟨u, hu, he⟩ := matchSimpleInNeutral s S hS t ht
    refine ⟨t / u, ⟨?_, ((fixedLeviCentre s S).div_mem ht (hsub hu)).2⟩, u, hu,
      div_mul_cancel t u⟩
    rw [← leviCentre_simple_eq_univ]
    intro i hi
    rw [MonoidHom.div_apply, he i hi, div_self']
  · rintro _ ⟨z, hz, u, hu, rfl⟩
    exact (fixedLeviCentre s S).mul_mem ⟨fun i _ => hz.1 i trivial, hz.2⟩ (hsub hu)

end Langlands.Stabilization.Local.WeightedCharacters
