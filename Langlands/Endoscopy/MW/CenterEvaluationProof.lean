import Langlands.Endoscopy.MW.CenterEvaluation
import Langlands.Endoscopy.Weighted.PlacedFixedCenterProof
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Orbit coordinates for the fixed center and descent of central translates -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Nonstandard Weighted Multiplicative

variable {H : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]

namespace StandardLevi

/-- A character that vanishes on the simple coroots vanishes on all coroots. -/
theorem central_of_simple {z : DualTorus H}
    (h : ∀ i ∈ H.simple, z (ofAdd (H.datum.coroot i)) = 1) : z ∈ dualCentre H := by
  have hz : z ∈ latticeAnnihilator (Submodule.span ℤ
      (H.datum.coroot '' H.base.support)).toAddSubgroup :=
    (mem_latticeAnnihilator_span _ z).mpr fun _ ⟨i, hi, he⟩ => he ▸ h i hi
  exact fun i => hz (ofAdd (H.datum.coroot i)) (H.base.coroot_mem_span_int i)

/-- Extend from the free span of the simple coroots by divisibility. -/
private theorem extend_simple (b : H.I → ℂ) :
    ∃ f : H.Y →ₗ[ℤ] ℂ, ∀ i ∈ H.simple, f (H.datum.coroot i) = b i := by
  let : DivisibleBy ℂ ℤ := divisibleByIntOfCharZero
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible ℂ).extension_property
    (Finsupp.linearCombination ℤ fun i : H.base.support => H.datum.coroot i)
    H.base.linearIndepOn_coroot (Finsupp.linearCombination ℤ fun i => b i.val)
  refine ⟨f, fun i hi => ?_⟩
  simpa only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul] using
    LinearMap.congr_fun hf (Finsupp.single ⟨i, hi⟩ 1)

/-- Average an extension of invariant simple values as in the fixed-center
calculation of `Weighted.LeviCenterProductProof`. -/
private theorem invariant_extension [Finite Γ] (ρ : Γ →* basedAutomorphisms H.datum H.base)
    (b : H.I → ℂ) (hb : ∀ γ i, i ∈ H.simple → b ((ρ γ).val.indexEquiv i) = b i) :
    ∃ f : H.Y →+ ℂ, (∀ γ y, f ((ρ γ).val.coweightEquiv y) = f y) ∧
      ∀ i ∈ H.simple, f (H.datum.coroot i) = b i := by
  let := Fintype.ofFinite Γ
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
      rw [RootPairing.Equiv.coweightEquiv_apply,
        RootPairing.Hom.coroot_coweightMap_apply, hg _ hs]
      simpa only [Equiv.apply_symm_apply] using (hb γ _ hs).symm
    change (∑ γ, g ((ρ γ).val.coweightEquiv (H.datum.coroot i))) / (Fintype.card Γ : ℂ) = b i
    have hn : (Fintype.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hn

variable (M : StandardLevi H Γ)

/-- Exponentiating the extension of principal logarithms gives a simultaneous
lift on the original integral lattice. -/
theorem lift_simple [Finite Γ] (b : H.I → ℂˣ)
    (hb : ∀ γ i, i ∈ H.simple → b ((M.ρ γ).val.indexEquiv i) = b i)
    (hJ : ∀ i ∈ M.J, b i = 1) :
    ∃ z ∈ M.fixed, ∀ i ∈ H.simple, z (ofAdd (H.datum.coroot i)) = b i := by
  obtain ⟨f, hf, hlog⟩ := invariant_extension M.ρ (fun i => Complex.log (b i))
    fun γ i hi => congrArg (fun u : ℂˣ => Complex.log u) (hb γ i hi)
  let z : DualTorus H := Complex.expMonoidHom.toHomUnits.comp f.toMultiplicative
  have hz (i) (hi : i ∈ H.simple) : z (ofAdd (H.datum.coroot i)) = b i := by
    apply Units.ext
    change Complex.exp (f (H.datum.coroot i)) = b i
    rw [hlog i hi, Complex.exp_log (b i).ne_zero]
  refine ⟨z, ⟨fun i hi => (hz i (M.subset hi)).trans (hJ i hi), ?_⟩, hz⟩
  exact fun γ => MonoidHom.ext fun y => Units.ext
    (congrArg Complex.exp (hf γ y.toAdd))

/-- The coboundary condition makes all coroot values constant along orbits. -/
theorem invariant_values (z : DualTorus H)
    (hz : ∀ γ, z / dualAction H (M.ρ γ).val z ∈ dualCentre H) (γ : Γ) (i : H.I) :
    z (ofAdd (H.datum.coroot ((M.ρ γ).val.indexEquiv i))) =
      z (ofAdd (H.datum.coroot i)) := by
  have h := (mem_dualCentre H _).mp (hz γ) ((M.ρ γ).val.indexEquiv i)
  simpa only [MonoidHom.div_apply, div_eq_one, dualAction_apply,
    RootPairing.Equiv.coweightEquiv_apply, RootPairing.Hom.coroot_coweightMap_apply,
    Equiv.symm_apply_apply] using h

theorem eval_mk (z : M.fixed) (i : ↥(H.simple \ M.J)) :
    M.eval z (Quotient.mk M.orbitRel i) = z.val (ofAdd (H.datum.coroot i)) := by
  have h : ∀ γ, z.val / dualAction H (M.ρ γ).val z.val ∈ dualCentre H := by
    intro γ
    rw [z.property.2 γ]
    exact fun i => div_self' (z.val (ofAdd (H.datum.coroot i)))
  have he := Quotient.exact (Quotient.out_eq (Quotient.mk M.orbitRel i))
  obtain ⟨γ, hγ⟩ := he
  exact ((M.invariant_values z.val h γ _).symm.trans
    (congrArg (fun j => z.val (ofAdd (H.datum.coroot j))) hγ))

theorem eval_surjective [Finite Γ] : Function.Surjective M.eval := by
  classical
  intro v
  let b (i : H.I) := if h : i ∈ H.simple \ M.J then
    v (Quotient.mk M.orbitRel ⟨i, h⟩) else 1
  have hJ (i) (hi : i ∈ M.J) : b i = 1 := dite_eq_right fun h => h.2 hi
  have hb (γ : Γ) (i) (hi : i ∈ H.simple) : b ((M.ρ γ).val.indexEquiv i) = b i := by
    by_cases h : i ∈ M.J
    · rw [hJ _ ((M.stable γ i).mp h), hJ i h]
    have hj : (M.ρ γ).val.indexEquiv i ∈ H.simple \ M.J :=
      ⟨((M.ρ γ).property i).mp hi, mt (M.stable γ i).mpr h⟩
    dsimp only [b]
    rw [dite_eq_left hj, dite_eq_left (show i ∈ H.simple \ M.J from ⟨hi, h⟩)]
    symm
    exact congrArg v (Quotient.sound ⟨γ, rfl⟩)
  obtain ⟨z, hz, he⟩ := M.lift_simple b hb hJ
  refine ⟨⟨z, hz⟩, funext fun o => ?_⟩
  induction o using Quotient.inductionOn with
  | _ i =>
    rw [M.eval_mk]
    exact (he i i.property.1).trans (dite_eq_left i.property)

theorem eval_ker : M.eval.ker = (LocalDuality.pinnedFixedCentre H M.ρ).comap
    M.fixed.subtype := by
  ext z
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    refine ⟨central_of_simple (z := z.val) ?_, z.property.2⟩
    intro i hi
    by_cases hJ : i ∈ M.J
    · exact z.property.1 i hJ
    let j : ↥(H.simple \ M.J) := ⟨i, hi, hJ⟩
    exact (M.eval_mk z j).symm.trans (congrFun h (Quotient.mk M.orbitRel j))
  · intro h
    exact funext fun o => h.1 o.out.val

theorem descent [Finite Γ] (z : DualTorus H) (hz : z ∈ M.center) :
    (∀ γ, z / dualAction H (M.ρ γ).val z ∈ dualCentre H) ↔
      ∃ u ∈ M.fixed, z / u ∈ dualCentre H := by
  constructor
  · intro h
    obtain ⟨u, hu, he⟩ := M.lift_simple (fun i => z (ofAdd (H.datum.coroot i)))
      (fun γ i _ => M.invariant_values z h γ i) hz
    refine ⟨u, hu, central_of_simple ?_⟩
    intro i hi
    rw [MonoidHom.div_apply, he i hi, div_self']
  · rintro ⟨u, hu, hc⟩ γ
    have h := (dualCentre H).div_mem hc
      ((dualAction_mem_dualCentre_iff H (M.ρ γ).val _).mpr hc)
    rw [map_div (dualAction H (M.ρ γ).val) z u, hu.2 γ] at h
    intro i
    simpa only [MonoidHom.div_apply, div_div_div_cancel_right] using h i

end StandardLevi

theorem centerEvaluation : CenterEvaluationStatement := by
  intro H Γ _ _ M
  exact ⟨M.lift_simple, M.eval_mk, M.eval_surjective, M.eval_ker, M.descent⟩

end Langlands.Endoscopy.MW
