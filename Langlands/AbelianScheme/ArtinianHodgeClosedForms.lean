import Langlands.AbelianScheme.ArtinianHodgeFormParity
import Langlands.AlgebraicGeometry.AffineCechDeRhamOrdinaryNaturality

/-! # Closed forms on an Artinian abelian scheme -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

open Langlands.Scheme
open Langlands.AlgebraicGeometry.AffineCechDeRham
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter)

variable {R : Type u} [CommRing R] (B : AbelianScheme (Spec (CommRingCat.of R)))
  (U : Scheme.AffineOpenCover.{u} B.X.left) {κ : Type u} [Fintype κ]
  (E : SheafOfModules.free (R := B.X.left.ringCatSheaf) κ ≅ relativeDifferentials B.X.hom)

private def scalarFunction : R →ₗ[R] C0 B.X.hom U :=
  LinearMap.pi fun σ => Algebra.linearMap R (sectionRing B.X.hom (inter (coverOpens U) σ))

private lemma cechD_scalarFunction (r : R) : cechD U (functions B.X.hom) 0 (scalarFunction B U r) = 0 := by
  let s := algebraMap R (sectionRing B.X.hom ⊤) r
  have h : globalCochain U (functions B.X.hom) s = scalarFunction B U r := by
    funext σ
    let hV : inter (coverOpens U) σ ≤ ⊤ := le_top
    exact ((sectionAlgebras B.X.hom).map (homOfLE hV).op).hom.commutes r
  rw [← h]
  exact cechD_globalCochain U (functions B.X.hom) s

private def scalarForms : (κ → R) →ₗ[R] Cochains U (oneForms B.X.hom) 0 :=
  (oneCochainCoordinates B.X.hom U E 0).symm.toLinearMap.comp
    (LinearMap.pi fun i => (scalarFunction B U).comp (LinearMap.proj i))

private lemma scalarForms_coordinates (r : κ → R) (i : κ) :
    oneCochainCoordinates B.X.hom U E 0 (scalarForms B U E r) i = scalarFunction B U (r i) :=
  congrFun ((oneCochainCoordinates B.X.hom U E 0).apply_symm_apply _) i

private lemma cechD_scalarForms (r : κ → R) :
    cechD U (oneForms B.X.hom) 0 (scalarForms B U E r) = 0 := by
  apply (oneCochainCoordinates B.X.hom U E 1).injective
  funext i
  rw [oneCochainCoordinates_cechD, scalarForms_coordinates, cechD_scalarFunction, map_zero]
  rfl

private def compatibleFormsFromScalars : (κ → R) ≃ₗ[R] (cechD U (oneForms B.X.hom) 0).ker := by
  let F := (scalarForms B U E).codRestrict (cechD U (oneForms B.X.hom) 0).ker (cechD_scalarForms B U E)
  have hIso : IsIso B.X.hom.appTop := Langlands.AlgebraicGeometry.smoothProperConnectedGlobalFunctions
    _ _ _ inferInstance inferInstance inferInstance ⊤
  refine LinearEquiv.ofBijective F ⟨?_, ?_⟩
  · intro r s hrs
    funext i
    have h : scalarFunction B U (r i) = scalarFunction B U (s i) := by
      rw [← scalarForms_coordinates B U E r i, ← scalarForms_coordinates B U E s i,
        show scalarForms B U E r = scalarForms B U E s from congrArg Subtype.val hrs]
    obtain ⟨t, _, hu⟩ := existsUnique_scalar_of_cechD_zero U B.X.hom _ (cechD_scalarFunction B U (r i))
    exact (hu (r i) (fun _ => rfl)).trans ((hu (s i) (congrFun h)).symm)
  · intro b
    have h (i : κ) : cechD U (functions B.X.hom) 0 (oneCochainCoordinates B.X.hom U E 0 b.val i) = 0 := by
      rw [← oneCochainCoordinates_cechD, b.property, map_zero]
      rfl
    have he (i : κ) : ∃ r : R,
        oneCochainCoordinates B.X.hom U E 0 b.val i = scalarFunction B U r := by
      obtain ⟨r, hr, _⟩ := existsUnique_scalar_of_cechD_zero U B.X.hom _ (h i)
      exact ⟨r, funext hr⟩
    choose r hr using he
    refine ⟨r, Subtype.ext ((oneCochainCoordinates B.X.hom U E 0).injective ?_)⟩
    exact funext fun i => (scalarForms_coordinates B U E r i).trans (hr i).symm

private lemma scalarForms_odd (β : U.I₀ → U.I₀)
    (hβ : ∀ i, coverOpens U i ≤ ι[B.X].left ⁻¹ᵁ coverOpens U (β i)) (r : κ → R) :
    oneFormInversion B U β hβ 0 (scalarForms B U E r) = -scalarForms B U E r := by
  apply (oneCochainCoordinates B.X.hom U E 0).injective
  funext i
  rw [oneCochainCoordinates_inversion, map_neg, Pi.neg_apply, scalarForms_coordinates]
  apply congrArg Neg.neg
  funext σ
  exact (tupleAlgHomOver ι[B.X].left (Over.w ι[B.X]) β hβ σ).commutes (r i)

private lemma pullScalarForms_original (r : κ → R) :
    pullOneForms (𝟙 B.X.left) (Category.id_comp B.X.hom) (inversionOriginalChart B U)
      (inversionOriginalChart_le B U) 0 (scalarForms B (inversionCover B U) E r) = scalarForms B U E r := by
  let α := inversionOriginalChart B U
  funext σ
  rw [pullOneForms_apply]
  have h : tupleAlgHomOver (𝟙 B.X.left) (Category.id_comp B.X.hom) α (inversionOriginalChart_le B U) σ =
      AlgHom.id R (sectionRing B.X.hom (inter (coverOpens U) σ)) :=
    sectionAlgHomOver_id (inter (coverOpens U) σ)
  rw [h]
  let A := sectionRing B.X.hom (inter (coverOpens U) σ)
  let b : Ω[A⁄R] := scalarForms B (inversionCover B U) E r (α ∘ σ)
  change RelativeForms.mapOne (AlgHom.id R A) b = scalarForms B U E r σ
  rw [RelativeForms.mapOne_id]
  apply (hodgeOneBasis B.X.hom E _ (isAffineOpen_inter B.X.hom U σ)).equivFun.injective
  funext i
  exact (congrFun (scalarForms_coordinates B (inversionCover B U) E r i) (α ∘ σ)).trans
    ((congrFun (scalarForms_coordinates B U E r i) σ).symm)

variable [Algebra ℚ R] [LinearOrder κ]

private lemma exteriorD1_scalarForms (r : κ → R) :
    cochainMap U (exteriorD1 B.X.hom) 0 (scalarForms B U E r) = 0 := by
  let V := inversionCover B U
  let β := swapChart U ι[B.X].left
  let hβ := doubledCover_le_preimage U ι[B.X].left (inversion_left_sq B)
  let b := scalarForms B V E r
  have hd : cochainMap V (exteriorD1 B.X.hom) 0 b = 0 := by
    apply exteriorD1_eq_zero_of_odd_of_cechD_zero B V β hβ E b (scalarForms_odd B V E β hβ r)
    rw [cechD_cochainMap, cechD_scalarForms, map_zero]
  rw [← pullScalarForms_original B U E r, ← pullTwoForms_exteriorD1, hd, map_zero]

/-- On each chart the one-form of a global differential frame is closed. -/
theorem hodgeOneBasis_dOne (σ : Fin 1 → U.I₀) (k : κ) :
    RelativeForms.dOne R (sectionRing B.X.hom (inter (coverOpens U) σ))
      (hodgeOneBasis B.X.hom E _ (isAffineOpen_inter B.X.hom U σ) k) = 0 := by
  classical
  let c : κ → R := Pi.single k 1
  let b := hodgeOneBasis B.X.hom E _ (isAffineOpen_inter B.X.hom U σ)
  have hb : scalarForms B U E c σ = b k := by
    apply b.equivFun.injective
    funext j
    have h := congrFun (scalarForms_coordinates B U E c j) σ
    change b.equivFun (scalarForms B U E c σ) j =
      algebraMap R (sectionRing B.X.hom (inter (coverOpens U) σ)) (c j) at h
    rw [h, Module.Basis.equivFun_self]
    by_cases hj : j = k
    · subst j
      simp [c]
    · simp [c, Ne.symm hj]
  have h := congrFun (exteriorD1_scalarForms B U E c) σ
  change RelativeForms.dOne R (sectionRing B.X.hom (inter (coverOpens U) σ))
    (scalarForms B U E c σ) = 0 at h
  exact hb ▸ h

private def closedFormsFromScalars : (κ → R) ≃ₗ[R] closedForms B.X.hom U :=
  (compatibleFormsFromScalars B U E).trans (LinearEquiv.ofEq _ _ (by
    refine (inf_eq_left.mpr ?_).symm
    intro b hb
    obtain ⟨r, hr⟩ := (compatibleFormsFromScalars B U E).surjective ⟨b, hb⟩
    change cochainMap U (exteriorD1 B.X.hom) 0 b = 0
    rw [← show scalarForms B U E r = b from congrArg Subtype.val hr]
    exact exteriorD1_scalarForms B U E r))

/-- A local rational base admits a finite global frame whose vectors
are closed on every chart. -/
theorem exists_hodgeFrame_closed {R : Type u} [CommRing R] [IsLocalRing R] [Algebra ℚ R]
    (B : AbelianScheme (Spec (CommRingCat.of R))) (U : Scheme.AffineOpenCover.{u} B.X.left) :
    ∃ (κ : Type u) (hκ : Fintype κ),
      letI := hκ
      ∃ E : SheafOfModules.free (R := B.X.left.ringCatSheaf) κ ≅ relativeDifferentials B.X.hom,
        ∀ (σ : Fin 1 → U.I₀) (k : κ),
          RelativeForms.dOne R (sectionRing B.X.hom (inter (coverOpens U) σ))
            (hodgeOneBasis B.X.hom E _ (isAffineOpen_inter B.X.hom U σ) k) = 0 := by
  obtain ⟨κ, hκ, ⟨E⟩⟩ := exists_finiteFreeRelativeDifferentials B
  let := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  let : LinearOrder κ := LinearOrder.lift' e e.injective
  exact ⟨κ, inferInstance, E, hodgeOneBasis_dOne B U E⟩

/-- The closed-form term on the supplied cover is finite free over the local base. -/
theorem closedForms_finite_free {R : Type u} [CommRing R] [IsLocalRing R] [Algebra ℚ R]
    (B : AbelianScheme (Spec (CommRingCat.of R))) (U : Scheme.AffineOpenCover.{u} B.X.left) :
    Module.Finite R (closedForms B.X.hom U) ∧ Module.Free R (closedForms B.X.hom U) := by
  obtain ⟨κ, hκ, ⟨E⟩⟩ := exists_finiteFreeRelativeDifferentials B
  let := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  let : LinearOrder κ := LinearOrder.lift' e e.injective
  let c := closedFormsFromScalars B U E
  exact ⟨Module.Finite.equiv c, Module.Free.of_equiv c⟩

/-- Closed forms have the rank of the cotangent module at the identity. -/
theorem finrank_closedForms_eq_cotangent {R : Type u} [CommRing R] [IsLocalRing R]
    [Algebra ℚ R] (B : AbelianScheme (Spec (CommRingCat.of R)))
    (U : Scheme.AffineOpenCover.{u} B.X.left) :
    Module.finrank R (closedForms B.X.hom U) =
      Module.finrank Γ(Spec (CommRingCat.of R), ⊤) Γ(GroupScheme.cotangentAtIdentity B.toGrp, ⊤) := by
  obtain ⟨κ, hκ, ⟨e⟩⟩ := exists_finiteFreeCotangentAtIdentity B
  let := Fintype.ofFinite κ
  let i := Fintype.equivFin κ
  let : LinearOrder κ := LinearOrder.lift' i i.injective
  let : Nontrivial Γ(Spec (CommRingCat.of R), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  let : (SheafOfModules.pushforward B.X.hom.toRingCatSheafHom).IsRightAdjoint :=
    (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction B.X.hom).isRightAdjoint
  let E := (SheafOfModules.pullbackObjFreeIso B.X.hom.toRingCatSheafHom κ).symm ≪≫
    (AlgebraicGeometry.Scheme.Modules.pullback B.X.hom).mapIso e ≪≫
      (relativeDifferentialsIsoPullbackCotangent B).symm
  rw [← (closedFormsFromScalars B U E).finrank_eq, Module.finrank_eq_card_basis (Pi.basisFun R κ),
    Module.finrank_eq_card_basis (Langlands.Scheme.Modules.globalSectionBasis e ⊤)]

/-- Restriction of compatible closed one-forms to an affine refinement
is a bijection over a local rational base. -/
theorem closedFormsPullback_refinement_bijective {R : Type u} [CommRing R] [IsLocalRing R]
    [Algebra ℚ R] (B : AbelianScheme (Spec (CommRingCat.of R)))
    (U V : Scheme.AffineOpenCover.{u} B.X.left) (α : U.I₀ → V.I₀)
    (hα : ∀ i, coverOpens U i ≤ (𝟙 B.X.left) ⁻¹ᵁ coverOpens V (α i)) :
    Function.Bijective (closedFormsPullback (𝟙 B.X.left) (Category.id_comp B.X.hom) α hα) := by
  obtain ⟨κ, hκ, ⟨E⟩⟩ := exists_finiteFreeRelativeDifferentials B
  let := Fintype.ofFinite κ
  let i := Fintype.equivFin κ
  let : LinearOrder κ := LinearOrder.lift' i i.injective
  let cU := closedFormsFromScalars B U E
  let cV := closedFormsFromScalars B V E
  let p := closedFormsPullback (𝟙 B.X.left) (Category.id_comp B.X.hom) α hα
  have hp (r : κ → R) : p (cV r) = cU r := by
    apply Subtype.ext
    change pullOneForms (𝟙 B.X.left) (Category.id_comp B.X.hom) α hα 0 (scalarForms B V E r) =
      scalarForms B U E r
    funext σ
    rw [pullOneForms_apply]
    let W := inter (coverOpens U) σ
    let W' := inter (coverOpens V) (α ∘ σ)
    let hW := isAffineOpen_inter B.X.hom U σ
    let hW' := isAffineOpen_inter B.X.hom V (α ∘ σ)
    let e := tupleAlgHomOver (𝟙 B.X.left) (Category.id_comp B.X.hom) α hα σ
    let b := hodgeOneBasis B.X.hom E W hW
    let b' := hodgeOneBasis B.X.hom E W' hW'
    have d : W ≤ W' := Langlands.Cohomology.Cech.inter_le_preimage (𝟙 B.X.left) hα σ
    have he (j : κ) : RelativeForms.mapOne e (b' j) = b j :=
      hodgeOneBasis_restrict B.X.hom E hW' hW d j
    apply b.equivFun.injective
    funext j
    change b.equivFun (RelativeForms.mapOne e (scalarForms B V E r (α ∘ σ))) j =
      b.equivFun (scalarForms B U E r σ) j
    rw [basis_coordinates_map (RelativeForms.mapOne e) b' b he]
    have hV := congrFun (scalarForms_coordinates B V E r j) (α ∘ σ)
    have hU := congrFun (scalarForms_coordinates B U E r j) σ
    change b'.equivFun (scalarForms B V E r (α ∘ σ)) j =
      algebraMap R (sectionRing B.X.hom W') (r j) at hV
    change b.equivFun (scalarForms B U E r σ) j =
      algebraMap R (sectionRing B.X.hom W) (r j) at hU
    rw [hV, hU]
    exact e.commutes (r j)
  have h : p = (cV.symm.trans cU).toLinearMap := by
    ext b : 1
    obtain ⟨r, rfl⟩ := cV.surjective b
    change p (cV r) = cU (cV.symm (cV r))
    rw [LinearEquiv.symm_apply_apply, hp]
  rw [show closedFormsPullback (𝟙 B.X.left) (Category.id_comp B.X.hom) α hα = p from rfl, h]
  exact (cV.symm.trans cU).bijective

end Langlands.AbelianScheme
