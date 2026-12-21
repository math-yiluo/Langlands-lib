import Langlands.Endoscopy.Tempered.LeviFixedClassesStatement
import Langlands.Endoscopy.Tempered.BlockExtensionProof
import Langlands.Endoscopy.Tempered.ResidualSlotProof
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.Representation.Induction.OpenNormalRestrictionSemisimple
import Langlands.Representation.Tensor.ExternalSubquotient

/-! # Fixed inducing classes of a Levi product -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open scoped TensorProduct

universe h m b j y x g v

/-- An intertwiner of pullbacks already intertwines the original actions if every
group element lifts. This applies to both the Levi chart and its residual coordinate. -/
private theorem equivOfSurjectivePullback {K G V U : Type*} [Group K] [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {π : Representation ℂ G V} {σ : Representation ℂ G U}
    (f : K →* G) (hf : Function.Surjective f)
    (e : Representation.Equiv (π.comp f) (σ.comp f)) : Nonempty (π.Equiv σ) := by
  refine ⟨Representation.Equiv.mk e.toLinearEquiv ?_⟩
  intro g
  obtain ⟨k, rfl⟩ := hf g
  exact e.isIntertwining' k

/-- Reinterpret the forward extension operator on the inverse pullback. -/
private theorem fixedOfExtension {M V : Type*} [Group M] [AddCommGroup V] [Module ℂ V]
    {W : M ≃* M} {π : Representation ℂ M V} (T : Extension W π) :
    Nonempty (Representation.Equiv (π.comp W.symm.toMonoidHom) π) := by
  refine ⟨Representation.Equiv.mk T.toLinearEquiv ?_⟩
  intro h
  have ht := T.isIntertwining' (W.symm h)
  change T.toLinearMap.comp (π (W.symm h)) =
    (π (W (W.symm h))).comp T.toLinearMap at ht
  rw [W.apply_symm_apply] at ht
  exact ht

/-- The residual classes distinguish the inducing models, and every index is fixed. -/
theorem leviFixedClasses : LeviFixedClassesStatement.{h,m,b,j,y,x,g,v} := by
  intro M _ _ W ι _ _ r H _ _ α θ hα I _ G _ _ R η β hsep hη hβ V _ _ ρ hρ hr hother
  dsimp only
  constructor
  · refine ⟨{
      V a := ⨂[ℂ] i, V a i
      rep a := (FiniteTensor.external (ρ a)).comp α.toMonoidHom
      adm a := isAdmissible_comp_continuousMulEquiv _ α
        (FiniteTensor.isAdmissible_external (ρ a) fun i => (hρ a i).1)
      irr a := ?_ }, fun a => ⟨Representation.Equiv.refl _⟩⟩
    apply Induction.isIrreducible_comp_of_surjective _ _ α.surjective
    have : ∀ i, (ρ a i).IsIrreducible := fun i => (hρ a i).2
    exact FiniteTensor.isIrreducible_external (ρ a) fun i φ =>
      (admissibleSchur_scalarEndomorphism _ (hρ a i).1 (hρ a i).2 φ).exists
  intro L hL
  constructor
  · rintro a d had ⟨e⟩
    obtain ⟨ea⟩ := hL a
    obtain ⟨ed⟩ := hL d
    obtain ⟨ep⟩ := equivOfSurjectivePullback α.toMonoidHom α.surjective
      (ea.symm.trans (e.trans ed))
    have hsub := FiniteTensor.isSubquotient_factor_of_external (ρ a) (ρ d)
      (fun i => (hρ d i).2) (WeylBranchPieces.IsSubquotient.of_equiv ep) r
    obtain ⟨er⟩ := CuspidalInductionJacquetConstituent.nonempty_equiv_of_isSubquotient
      (hρ a r).2 (hρ d r).2 hsub
    obtain ⟨fa⟩ := hr a
    obtain ⟨fd⟩ := hr d
    exact hsep had (equivOfSurjectivePullback β.toMonoidHom β.surjective
      (fa.symm.trans (er.trans fd)))
  · have hfixed : ∀ a,
        Nonempty (Representation.Equiv ((L.rep a).comp W.symm.toMonoidHom) (L.rep a)) := by
      intro a
      have hfactor : ∀ i, Nonempty (Extension (θ i) (ρ a i)) := by
        intro i
        by_cases hi : i = r
        · subst i
          obtain ⟨f⟩ := hr a
          obtain ⟨T⟩ := hη a
          exact ⟨extensionTransport β.toMonoidHom hβ f T⟩
        · exact hother a i hi
      let Θ := MulEquiv.piCongrRight θ
      let B := tensorExtension θ Θ (fun _ _ => rfl) (ρ a)
        (fun i => Classical.choice (hfactor i)) 1
      obtain ⟨e⟩ := hL a
      exact fixedOfExtension (extensionTransport (η := W) (θ := Θ) α.toMonoidHom
        (fun h => funext (hα h)) e B)
    exact ⟨(Equiv.subtypeUnivEquiv hfixed).symm, fun _ => rfl⟩

end Langlands.Endoscopy.Tempered
