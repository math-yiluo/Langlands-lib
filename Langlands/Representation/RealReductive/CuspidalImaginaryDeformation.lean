import Langlands.Representation.RealReductive.RefinedStandardInductionStatement
import Langlands.Representation.RealReductive.LeviClassRepresentativesProof

/-! # Recovering cuspidal data from imaginary parameters -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open _root_.Polynomial Langlands.Archimedean

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace ParabolicPair

variable (P : ParabolicPair R)

/-- The imaginary linear form with imaginary part `Im ν + t Re ν`. -/
def imaginaryDeformation (ν : P.ComplexDual) (t : ℕ) : P.ComplexDual :=
  Complex.I • ComplexDual.ofReal P ((Complex.imCLM.toLinearMap +
    (t : ℝ) • Complex.reCLM.toLinearMap) ∘ₗ (show P.splitPart →ₗ[ℝ] ℂ from ν))

theorem imaginaryDeformation_apply (ν : P.ComplexDual) (t : ℕ) (H : P.splitPart) :
    P.imaginaryDeformation ν t H = Complex.I * ((↑((ν H).im + (t : ℝ) * (ν H).re)) : ℂ) := rfl

@[simp] theorem imaginaryDeformation_re (ν : P.ComplexDual) (t : ℕ) (H : P.splitPart) :
    (P.imaginaryDeformation ν t H).re = 0 := by simp [imaginaryDeformation_apply]

@[simp] theorem imaginaryDeformation_im (ν : P.ComplexDual) (t : ℕ) (H : P.splitPart) :
    (P.imaginaryDeformation ν t H).im = (ν H).im + (t : ℝ) * (ν H).re := by
  simp [imaginaryDeformation_apply]

private theorem repeated_ad_on_splitPart (Q : ParabolicPair R) (k : ℕ → G)
    (hk : ∀ t, Submodule.map (R.ad (k t)) P.splitPart = Q.splitPart) :
    ∃ t s, t ≠ s ∧ ∀ H : P.splitPart, R.ad (k t) H = R.ad (k s) H := by
  let B := Algebra.adjoin ℝ (Q.splitPart : Set A)
  let : IsMulCommutative B := by
    apply Algebra.isMulCommutative_adjoin
    exact fun a ha b hb _ => Q.commute a ha b hb
  let : CommRing B := { (inferInstance : Ring B) with
    mul_comm := fun x y => Subtype.ext (setLike_mul_comm x.property y.property) }
  have hd (x : B) : R.dagger (x : A) = (x : A) := by
    refine Algebra.adjoin_induction (p := fun y _ => R.dagger y = y) Q.dagger_eq
      R.dagger.apply_algebraMap ?_ ?_ x.property
    · intro a b _ _ ha hb
      rw [R.dagger.apply_add, ha, hb]
    · intro a b ha hb hda hdb
      rw [R.dagger.apply_mul, hda, hdb, setLike_mul_comm (s := B) hb ha]
  let : IsReduced B := by
    refine ⟨fun x hx => Subtype.ext ?_⟩
    change (x : A) = 0
    by_contra hn
    have hc : Commute (R.dagger (x : A)) (x : A) := by rw [hd]
    have hf := hc.isNilpotent_mul_left (hx.map B.val)
    have ht := LinearMap.isNilpotent_trace_of_isNilpotent
      ((LinearMap.isNilpotent_mulLeft_iff ℝ _).mpr hf)
    have hz : regularTrace A (R.dagger (x : A) * (x : A)) = 0 := isNilpotent_iff_eq_zero.mp ht
    have hpos := involutionTraceForm_self_pos R.dagger_isPositive hn
    rw [involutionTraceForm_apply, hz, add_zero] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos
  let b := Module.finBasis ℝ P.splitPart
  let p i := (Algebra.lmul ℝ A (b i : A)).charpoly
  have (i : Fin (Module.finrank ℝ P.splitPart)) : Finite {x : B // aeval x (p i) = 0} :=
    finite_aeval_eq_zero_of_isReduced (LinearMap.charpoly_monic _)
  let f (t : ℕ) (i : Fin (Module.finrank ℝ P.splitPart)) : {x : B // aeval x (p i) = 0} :=
    ⟨⟨R.ad (k t) (b i), Algebra.subset_adjoin (show R.ad (k t) (b i) ∈ Q.splitPart by
      rw [← hk t]; exact ⟨_, (b i).property, rfl⟩)⟩, by
      apply Subtype.val_injective
      rw [aeval_subalgebra_coe]
      change aeval (R.ad (k t) (b i)) (p i) = (0 : A)
      let c := MulSemiringAction.toAlgEquiv ℝ A (ConjAct.toConjAct (R.toUnits (k t)))
      rw [R.ad_apply]
      change aeval (c (b i : A)) (p i) = 0
      rw [aeval_algHom_apply,
        Algebra.aeval_self_charpoly_lmul, map_zero]⟩
  have h : ¬ Function.Injective f := fun hi => Infinite.not_finite (Finite.of_injective f hi)
  unfold Function.Injective at h
  push Not at h
  obtain ⟨t, s, he, hne⟩ := h
  refine ⟨t, s, hne, ?_⟩
  have heq : (R.ad (k t)).comp P.splitPart.subtype = (R.ad (k s)).comp P.splitPart.subtype := by
    apply b.ext
    intro i
    exact congrArg (fun x : {x : B // aeval x (p i) = 0} => ((x : B) : A)) (congrFun he i)
  exact fun H => DFunLike.congr_fun heq H

end ParabolicPair

/-- Compact conjugacy at every imaginary deformation implies compact conjugacy of
all the original data, including the full complex exponent. -/
theorem isKConjugateCuspidalData_of_imaginaryDeformation
    {P Q : ParabolicPair R} {δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
    {δ' : HilbertRepresentation.{v, w} Q.zeroLeviSubgroup} {ν : P.ComplexDual} {ν' : Q.ComplexDual}
    (h : ∀ t, IsKConjugateCuspidalData P δ (P.imaginaryDeformation ν t)
      Q δ' (Q.imaginaryDeformation ν' t)) : IsKConjugateCuspidalData P δ ν Q δ' ν' := by
  unfold IsKConjugateCuspidalData at h
  choose k hk using h
  obtain ⟨t, s, hne, he⟩ := P.repeated_ad_on_splitPart Q (fun t => (k t : G))
    (fun t => (hk t).2.2.1)
  obtain ⟨hL, hM, hA, ht, hδ⟩ := hk t
  refine ⟨k t, hL, hM, hA, ?_, hδ⟩
  intro H H' hH
  have e₁ := congrArg Complex.im (ht H H' hH)
  have e₂ := congrArg Complex.im ((hk s).2.2.2.1 H H' (hH.trans (he H)))
  simp only [ParabolicPair.imaginaryDeformation_im] at e₁ e₂
  have hts : (t : ℝ) - s ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hr : (ν' H').re = (ν H).re := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show ((t : ℝ) - s) * ((ν' H').re - (ν H).re) = 0 by
      linarith only [e₁, e₂])).resolve_left hts
  rw [hr] at e₁
  exact Complex.ext hr (add_right_cancel e₁)

end Langlands.RealReductive
