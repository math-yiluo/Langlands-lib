import Langlands.Endoscopy.Weighted.LeviCenterProduct
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Components of simultaneous fixed centres of a standard Levi pair -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Multiplicative

variable {D H : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
  (ρ : Γ →* basedAutomorphisms H.datum H.base)

/-- Pull back the common kernel of the characters in the fixed centre. The
simple coroots selected by `J` and the action differences lie in that kernel. -/
private theorem fixedCenter_kernel (π : D.Y →+ H.Y) (hπ : Function.Surjective π)
    (J : Set H.I) :
    IsTorusKernel D ((standardFixedCenter H ρ J).map (dualProjection π)) := by
  let U := standardFixedCenter H ρ J
  let A : Subgroup (Multiplicative H.Y) := ⨅ t : U, t.val.ker
  let p := π.toMultiplicative
  have hp : Function.Surjective p := hπ
  refine ⟨(A.comap p).toAddSubgroup, ?_⟩
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩ x hx
    exact MonoidHom.mem_ker.mp ((Subgroup.mem_iInf.mp (show p x ∈ A from hx)) ⟨u, hu⟩)
  · intro ht
    change ∀ x, p x ∈ A → t x = 1 at ht
    have hker : p.ker ≤ t.ker := fun x hx => MonoidHom.mem_ker.mpr
      (ht x ((MonoidHom.mem_ker.mp hx).symm ▸ A.one_mem))
    let u : DualTorus H := p.liftOfSurjective hp ⟨t, hker⟩
    have hu : u.comp p = t := p.liftOfRightInverse_comp _
      (Function.rightInverse_surjInv hp) ⟨t, hker⟩
    have hA : A ≤ u.ker := by
      intro y hy
      obtain ⟨x, rfl⟩ := hp y
      exact MonoidHom.mem_ker.mpr ((DFunLike.congr_fun hu x).trans (ht x hy))
    refine ⟨u, ⟨fun j hj => MonoidHom.mem_ker.mp (hA (Subgroup.mem_iInf.mpr
      fun v => MonoidHom.mem_ker.mpr (v.property.1 j hj))), ?_⟩, hu⟩
    intro γ
    refine MonoidHom.ext fun y => ?_
    let a := (ρ γ).val.coweightMap.toAddMonoidHom.toMultiplicative
    change u (a y) = u y
    have hdiff : a y / y ∈ A := by
      refine Subgroup.mem_iInf.mpr fun v => MonoidHom.mem_ker.mpr ?_
      rw [map_div, div_eq_one]
      exact DFunLike.congr_fun (v.property.2 γ) y
    simpa only [map_div, div_eq_one] using MonoidHom.mem_ker.mp (hA hdiff)

/-- Prescribe arbitrary complex values on the simple coroots, without assuming
that the coroot lattice is a direct summand of the cocharacter lattice. -/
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
private theorem invariant_log [Finite Γ] (t : DualTorus H)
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

/-- A complex family through one is tested in the topology used by `dualNeutral`
by evaluating at each integral character. -/
private theorem family_mem_neutral (S : Subgroup (DualTorus D)) (F : ℂ → DualTorus D)
    (hF : ∀ z, F z ∈ S) (h0 : F 0 = 1)
    (hc : ∀ y, Continuous (fun z => (F z (ofAdd y) : ℂ))) :
    F 1 ∈ dualNeutral D S := by
  let ev : S → D.Y → ℂˣ := fun t y => t.val (ofAdd y)
  let : TopologicalSpace S := TopologicalSpace.induced ev inferInstance
  let f : ℂ → S := fun z => ⟨F z, hF z⟩
  have hf : Continuous f := by
    apply (continuous_induced_rng (f := ev)).mpr
    exact continuous_pi fun y => Units.isEmbedding_val₀.continuous_iff.mpr (hc y)
  have : PreconnectedSpace ℂ := ⟨(convex_univ (𝕜 := ℝ)).isPreconnected⟩
  refine ⟨f 1, ?_, rfl⟩
  change f 1 ∈ connectedComponent (1 : S)
  exact (isPreconnected_range hf).subset_connectedComponent ⟨0, Subtype.ext h0⟩ ⟨1, rfl⟩

/-- Exponentiate scalar multiples of the invariant logarithm. At parameter one
this recovers the original values on every simple coroot. -/
private theorem match_simple [Finite Γ] (π : D.Y →+ H.Y) (J : Set H.I) (hJ : J ⊆ H.simple)
    (t : DualTorus H) (ht : t ∈ standardFixedCenter H ρ J) :
    ∃ u ∈ standardFixedCenter H ρ J,
      dualProjection (E := D) π u ∈ dualNeutral D
        ((standardFixedCenter H ρ J).map (dualProjection π)) ∧
      ∀ i ∈ H.simple, u (ofAdd (H.datum.coroot i)) = t (ofAdd (H.datum.coroot i)) := by
  obtain ⟨f, hf, hlog⟩ := invariant_log ρ t ht.2
  let F : ℂ → DualTorus H := fun z =>
    Complex.expMonoidHom.toHomUnits.comp (z • f).toMultiplicative
  have hF (z : ℂ) : F z ∈ standardFixedCenter H ρ J := by
    constructor
    · intro i hi
      apply Units.ext
      change Complex.exp (z * f (H.datum.coroot i)) = 1
      rw [hlog _ (hJ hi), ht.1 i hi, Units.val_one, Complex.log_one, mul_zero, Complex.exp_zero]
    · intro γ
      refine MonoidHom.ext fun y => Units.ext ?_
      change Complex.exp (z * f ((ρ γ).val.coweightEquiv y.toAdd)) = Complex.exp (z * f y.toAdd)
      rw [hf]
  refine ⟨F 1, hF 1, ?_, ?_⟩
  · refine family_mem_neutral _ (fun z => dualProjection (D := H) (E := D) π (F z))
      (fun z => ⟨F z, hF z, rfl⟩) ?_ ?_
    · refine MonoidHom.ext fun x => Units.ext ?_
      change Complex.exp (0 * f (π x.toAdd)) = 1
      rw [zero_mul, Complex.exp_zero]
    · intro y
      change Continuous (fun z : ℂ => Complex.exp (z * f (π y)))
      exact Complex.continuous_exp.comp (continuous_id.mul continuous_const)
  · intro i hi
    apply Units.ext
    change Complex.exp (1 * f (H.datum.coroot i)) = (t (ofAdd (H.datum.coroot i)) : ℂ)
    rw [one_mul, hlog _ hi, Complex.exp_log (Units.ne_zero _)]

/-- Every component of the fixed Levi centre meets the fixed ambient centre. -/
theorem leviCenterProduct (D : BasedDatum.{0,0,0}) : LeviCenterProductStatement D := by
  rintro R S ⟨H, π, hπ, Γ, hgrp, hfin, ρ, J, hJ, _, rfl, rfl⟩
  have hle : standardFixedCenter H ρ H.simple ≤ standardFixedCenter H ρ J :=
    fun _ ht => ⟨fun i hi => ht.1 i (hJ hi), ht.2⟩
  let p := dualProjection (D := H) (E := D) π
  have hsub := Subgroup.map_mono (f := p) hle
  refine ⟨fixedCenter_kernel ρ π hπ J, fixedCenter_kernel ρ π hπ H.simple, hsub,
    le_antisymm ?_ (sup_le hsub ?_)⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨u, hu, hu₀, hu'⟩ := match_simple ρ π J hJ t ht
    have htu : t / u ∈ standardFixedCenter H ρ H.simple := by
      constructor
      · intro i hi
        rw [MonoidHom.div_apply, hu' i hi, div_self']
      · exact ((standardFixedCenter H ρ J).div_mem ht hu).2
    refine Subgroup.mem_sup.mpr ⟨p (t / u), ⟨_, htu, rfl⟩, p u, hu₀, ?_⟩
    exact (map_mul p (t / u) u).symm.trans (congrArg p (div_mul_cancel t u))
  · rintro _ ⟨u, _, rfl⟩
    exact u.property

end Langlands.Endoscopy.Weighted
