import Langlands.Endoscopy.Tempered.MixedLeviCycleStatement
import Langlands.Endoscopy.Tempered.MixedCycle
import Langlands.Representation.Induction.OpenNormalRestrictionSemisimple
import Langlands.Representation.Tensor.ExternalSubquotient

/-! # Fixed Levi classes give fixed factors and GL cycle inputs

This file proves `MixedLeviCycleStatement`: fixedness of a Levi class under an
automorphism acting factorwise gives forward extensions of every factor, and in
a signed cycle chart of general linear groups it gives the strict degree bound,
the repeated-factor equivalence and `IsGLCycle` for the original factor. -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis BaseChange Whittaker
open FiniteTensor

universe h p c y x u v w i g r o a e l b d

namespace MixedLeviCycle

variable {L P X Y : Type*} [Group L] [Group P] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]

/-- Transfer a forward extension into coordinates where the new action is `R'`. -/
private theorem transport {s : L ≃* L} {π : Representation ℂ L X}
    (α : L ≃* P) (R R' : Representation ℂ P Y)
    (e : π.Equiv (R.comp α.toMonoidHom)) (A : Extension s π)
    (heq : ∀ h, R' (α h) = R (α (s h))) : Nonempty (R.Equiv R') := by
  refine ⟨Representation.Equiv.mk ((e.symm.toLinearEquiv.trans A.toLinearEquiv).trans
    e.toLinearEquiv) ?_⟩
  intro g
  obtain ⟨h, rfl⟩ := α.surjective g
  apply LinearMap.ext
  intro z
  have h1 : e.symm (R (α h) z) = π h (e.symm z) :=
    LinearMap.congr_fun (e.symm.isIntertwining' h) z
  have h2 : A (π h (e.symm z)) = π (s h) (A (e.symm z)) :=
    LinearMap.congr_fun (A.isIntertwining' h) (e.symm z)
  have h3 : e (π (s h) (A (e.symm z))) = R (α (s h)) (e (A (e.symm z))) :=
    LinearMap.congr_fun (e.isIntertwining' (s h)) (A (e.symm z))
  change e (A (e.symm (R (α h) z))) = R' (α h) (e (A (e.symm z)))
  rw [h1, h2, h3, heq]

/-- An equivalence of the pullback along `β⁻¹` with `R` is an equivalence of `π`
with the pullback of `R` along `β`. -/
private def pullback [TopologicalSpace L] [TopologicalSpace P] (β : L ≃ₜ* P)
    (π : Representation ℂ L X) (R : Representation ℂ P Y)
    (e : Representation.Equiv (π.comp β.symm.toMonoidHom) R) :
    π.Equiv (R.comp β.toMonoidHom) := by
  refine Representation.Equiv.mk e.toLinearEquiv ?_
  intro h
  have he := e.isIntertwining' (β h)
  change e.toLinearMap.comp (π (β.symm (β h))) = (R (β h)).comp e.toLinearMap at he
  rw [β.symm_apply_apply] at he
  exact he

/-- Fixedness of the whole Levi class gives a forward extension of every factor. -/
private theorem fixedFactors (s : L ≃* L) {ι : Type c} [Fintype ι] [DecidableEq ι]
    {H : ι → Type p} [∀ j, Group (H j)] (α : L ≃* (∀ j, H j)) (θ : ∀ j, H j ≃* H j)
    (hα : ∀ h j, α (s h) j = θ j (α h j))
    {V : ι → Type y} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (ρ : ∀ j, Representation ℂ (H j) (V j)) (π : Representation ℂ L X)
    (e : π.Equiv ((external ρ).comp α.toMonoidHom))
    (hir : ∀ j, (ρ j).IsIrreducible) (A : Representation.Equiv (π.comp s.symm.toMonoidHom) π)
    (j : ι) : Nonempty (Extension (θ j) (ρ j)) := by
  let ρ' : ∀ k, Representation ℂ (H k) (V k) := fun k => (ρ k).comp (θ k).toMonoidHom
  have hir' (k) : (ρ' k).IsIrreducible := Induction.isIrreducible_comp_of_surjective
    (ρ k) (θ k).toMonoidHom (θ k).surjective (hir k)
  have hA : Nonempty (Extension s π) := by
    refine ⟨Representation.Equiv.mk A.toLinearEquiv ?_⟩
    intro h
    have he := A.isIntertwining' (s h)
    change A.toLinearMap.comp (π (s.symm (s h))) = (π (s h)).comp A.toLinearMap at he
    rw [s.symm_apply_apply] at he
    exact he
  obtain ⟨T⟩ := hA
  have heq (h) : external ρ' (α h) = external ρ (α (s h)) := by
    rw [show α (s h) = fun k => θ k (α h k) from funext (hα h)]
    rfl
  obtain ⟨ep⟩ := transport α (external ρ) (external ρ') e T heq
  have hs := isSubquotient_factor_of_external ρ ρ' hir'
    (WeylBranchPieces.IsSubquotient.of_equiv ep) j
  exact CuspidalInductionJacquetConstituent.nonempty_equiv_of_isSubquotient (hir j) (hir' j) hs

end MixedLeviCycle

open MixedLeviCycle

theorem mixedLeviCycle : MixedLeviCycleStatement.{h,p,c,y,x,u,v,w,i,g,r,o,a,e,l,b,d} := by
  intro L _ s ι _ _ H _ α θ hα V _ _ ρ X _ _ π e hir hfixed
  obtain ⟨A⟩ := hfixed
  have hf := fixedFactors s α θ hα ρ π e hir A
  refine ⟨hf, ?_⟩
  intro j _ _ W _ _ K B D G M hlow F _ E _ _ _ _ _ n hn hlc htd hsc hms hbs σ hσ t μ hμ
    m β hβ U χ hχ Y hY hYm τ ha ℓ hτ hd hℓ he
  obtain ⟨ej⟩ := he
  obtain ⟨T⟩ := hf j
  let η := (β.toMulEquiv.symm.trans (θ j)).trans β.toMulEquiv
  have hη (g) : η g = β (θ j (β.symm g)) := rfl
  have hrot (g) (k) : η g k = if k = Fin.last m then
      cycleTwist σ hσ n t (g (finRotate (m + 1) k)) else g (finRotate (m + 1) k) := by
    rw [hη, hβ, β.apply_symm_apply]
  have hT : Nonempty (Extension η (external τ)) := by
    refine transport β.toMulEquiv (external τ) ((external τ).comp η.toMonoidHom)
      (pullback β _ _ ej) T ?_
    intro h
    change external τ (η (β h)) = external τ (β (θ j h))
    rw [hη, β.symm_apply_apply]
  obtain ⟨hn', ⟨et⟩, -⟩ := mixedCycle.{u,v,w,i,g,r,o,a,e,l,b,d} B D G M hlow n hn σ hσ t μ
    m η hrot U χ hχ τ ha ℓ hτ hd hℓ hT
  refine ⟨hn', ⟨ej.trans et⟩, ?_⟩
  intro ν N ψ axis hν haxis hψ Single hsrc Match hMatch
  obtain ⟨S, hS, hfix, htot, hval⟩ := extension_of_blockCharacterSource B D G M hlow n hn
    σ hσ t μ (τ 0) (ha 0) U χ Single hsrc
  let slot : Fin (m + 1) → U →* cycleSubgroup U m := fun k =>
    ((MonoidHom.mulSingle (fun _ : Fin (m + 1) => GeneralLinear n E) k).comp U.subtype).codRestrict
      (cycleSubgroup U m) (fun u => (mulSingle_mem_cycleSubgroup k u.val).mpr u.prop)
  have h0 : ℓ 0 ≠ 0 := fun h => hℓ 0 (congrArg Subtype.val h)
  refine ⟨hlc, htd, hsc, hms, hbs, μ, hμ, β, Y 0, hY 0, hYm 0, τ 0, ha 0, S,
    U, χ, ℓ 0, fun k => axis.comp (slot k), Single, hν, hβ, ⟨pullback β _ _ (ej.trans et)⟩,
    ?_, ?_, h0, ?_, hS, hfix _, htot, hval, hMatch⟩
  · exact fun k u => haxis (slot k u)
  · intro k u
    exact (hψ (slot k u)).trans (cycleCharacter_mulSingle U m χ k u _)
  · intro f
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (ℓ 0) h0).mp (hd 0) f
    exact ⟨c, hc.symm⟩

end Langlands.Endoscopy.Tempered
