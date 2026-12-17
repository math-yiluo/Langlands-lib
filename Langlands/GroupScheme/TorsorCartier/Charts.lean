import Langlands.GroupScheme.TorsorCartierPatch
import Langlands.AlgebraicGeometry.AffinePatching.Local
import Langlands.CommutativeAlgebra.BeauvilleLaszlo.Patch
import WeilConjectures.AlgebraicGeometry.EffectiveCartier

/-! # Rings of sections on a Cartier patch -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.AffinePatching
open Langlands.CommutativeAlgebra.BeauvilleLaszlo

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.GroupScheme.FppfTorsor.Cartier

variable {S : Scheme.{u}} {I : S.IdealSheafData} {U D K : Over S}
  {i : K ⟶ U} {j : K ⟶ D}

/-- An affine open on which the two restrictions realize the principal ring diagram. -/
def LocalPatch (U D : Over S) (V : S.AffineZariskiSite) : Prop :=
  Langlands.CommutativeAlgebra.BeauvilleLaszlo.Patch ((scalar U).app (op V)) ((scalar D).app (op V))

private lemma image (h : IsCartierPatch I i j) (V : S.affineOpens) (t : Γ(S, V.1))
    (ht : I.ideal V = Ideal.span {t}) :
    letI := h.openImmersion
    U.hom ''ᵁ (U.hom ⁻¹ᵁ V.1) = S.basicOpen t := by
  have := h.openImmersion
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, h.complement]
  have h₁ := I.supportSet_subset_zeroLocus V
  have h₂ := I.zeroLocus_inter_subset_supportSet V
  rw [ht, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton] at h₁ h₂
  ext s
  change (s ∉ I.supportSet ∧ s ∈ V.1) ↔ s ∈ S.basicOpen t
  exact ⟨fun ⟨hs, hv⟩ => Classical.byContradiction fun hn => hs (h₂ ⟨hn, hv⟩),
    fun hs => ⟨fun hn => h₁ hn hs, S.basicOpen_le t hs⟩⟩

lemma affine_open (h : IsCartierPatch I i j) : IsAffineHom U.hom := by
  have := h.openImmersion
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro s
  obtain ⟨V, hs, t, -, ht⟩ := h.cartier s
  refine ⟨V.1, hs, V.2, ?_⟩
  rw [← U.hom.isAffineOpen_iff_of_isOpenImmersion, image h V t ht]
  exact V.2.basicOpen t

private lemma localization (h : IsCartierPatch I i j) (V : S.affineOpens) (t : Γ(S, V.1))
    (ht : I.ideal V = Ideal.span {t}) :
    letI := (U.hom.app V.1).hom.toAlgebra
    IsLocalization.Away t Γ(U.left, U.hom ⁻¹ᵁ V.1) := by
  have := h.openImmersion
  let W := U.hom ⁻¹ᵁ V.1
  let k : U.hom ''ᵁ W ⟶ V.1 := homOfLE (Set.image_preimage_subset U.hom V.1.1)
  let := (U.hom.app V.1).hom.toAlgebra
  let := (S.presheaf.map k.op).hom.toAlgebra
  have : IsLocalization.Away t Γ(S, U.hom ''ᵁ W) :=
    V.2.isLocalization_of_eq_basicOpen t k (image h V t ht)
  let e : Γ(U.left, W) ≃ₐ[Γ(S, V.1)] Γ(S, U.hom ''ᵁ W) := {
    __ := (U.hom.appIso W).symm.commRingCatIsoToRingEquiv
    commutes' := fun a => congrArg (fun l : Γ(S, V.1) ⟶ Γ(S, U.hom ''ᵁ W) => l a)
      (U.hom.app_appIso_inv V.1) }
  exact IsLocalization.isLocalization_of_algEquiv (.powers t) e.symm

private lemma residue_of_closed {T : Scheme.{u}} (f : T ⟶ S) [IsClosedImmersion f]
    (V : S.affineOpens) (t : Γ(S, V.1)) (ht : f.ker.ideal V = Ideal.span {t})
    (W : T.Opens) (hW : W = f ⁻¹ᵁ V.1) :
    letI := (f.appLE V.1 W hW.le).hom.toAlgebra
    Residue t Γ(T, W) := by
  subst W
  rw [Scheme.Hom.appLE_eq_app]
  let := (f.app V.1).hom.toAlgebra
  refine ⟨f.app_surjective _ V.2, fun x => ?_⟩
  rw [Scheme.Hom.ker_apply] at ht
  change x ∈ RingHom.ker (f.app V.1).hom ↔ t ∣ x
  rw [ht, Ideal.mem_span_singleton]

lemma covers_localPatch (h : IsCartierPatch I i j) : Covers (LocalPatch U D) := by
  intro s
  obtain ⟨V, hs, t, ht, he⟩ := h.cartier s
  have := h.affine
  have := h.over_divisor
  let W : D.left.affineOpens := ⟨D.hom ⁻¹ᵁ V.1, V.2.preimage D.hom⟩
  have he' : (I.comap D.hom).ideal W = Ideal.span {D.hom.app V.1 t} := by
    rw [I.ideal_comap_appLE D.hom V W le_rfl, he, Ideal.map_span, Set.image_singleton,
      Scheme.Hom.appLE_eq_app]
  let l := inv (pullback.snd D.hom I.subschemeι) ≫ pullback.fst D.hom I.subschemeι
  have hl : l ≫ D.hom = I.subschemeι := by simp [l, pullback.condition]
  have hk : l.ker = I.comap D.hom := by
    unfold l
    rw [Scheme.Hom.ker_comp_of_isIso,
      Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, I.ker_subschemeι]
  have : IsClosedImmersion l := by unfold l; infer_instance
  let T := I.subschemeι ⁻¹ᵁ V.1
  have e : T = l ⁻¹ᵁ W.1 := by
    change _ = l ⁻¹ᵁ D.hom ⁻¹ᵁ V.1
    rw [← Scheme.Hom.comp_preimage, hl]
  let r := l.appLE W.1 T e.le
  refine ⟨V, hs, t, Γ(I.subscheme, T), r, isRegular_iff_mem_nonZeroDivisors.mpr ht,
    isRegular_iff_mem_nonZeroDivisors.mpr (h.pullback_cartier.mem_nonZeroDivisors he'),
    localization h V t he, ?_, residue_of_closed l W (D.hom.app V.1 t) (by rw [hk, he']) T e⟩
  have hr : D.hom.app V.1 ≫ r = I.subschemeι.appLE V.1 T le_rfl := by
    unfold r
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact Scheme.Hom.appLE_congr_hom hl _ _ _ _
  change letI := (D.hom.app V.1 ≫ r).hom.toAlgebra; Residue t Γ(I.subscheme, T)
  rw [hr]
  exact residue_of_closed I.subschemeι V t (by rw [I.ker_subschemeι, he]) T rfl

end Langlands.GroupScheme.FppfTorsor.Cartier
