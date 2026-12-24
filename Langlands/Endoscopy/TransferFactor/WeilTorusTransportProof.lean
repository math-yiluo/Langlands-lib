import Langlands.Endoscopy.TransferFactor.WeilTorusTransportStatements
import Langlands.Endoscopy.TransferFactor.TorusTransportFields
import Langlands.Endoscopy.TransferFactor.TorusTransportWeyl
import Langlands.Endoscopy.TransferFactor.TorusIsoTransport
import Langlands.GroupScheme.Torus.SplitSubtorusRetract

/-! # Langlands–Shelstad Theorem 3.7.A, transport of tori, Weil-type group: proof

This module proves `Weil.DeltaZeroTorusTransportReductionStatement`
(`Weil.deltaZeroTorusTransportReduction`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- The base change of an affine group scheme is affine. -/
private local instance torusTransportBaseChangeIsAffineHom {F K : Type u} [Field F] [Field K]
    [Algebra F K] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- `EndoscopicRootCorrespondenceStatement` implies `DeltaZeroTorusTransportStatement`. -/
theorem deltaZeroTorusTransportReduction : DeltaZeroTorusTransportReductionStatement.{u} := by
  intro hroot F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH
    hd γH γG c c' hreg hc hc' hcT hcT' hcH hcH' h h' hy hy'
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have hG := hd.reductive
  have hHr := hd.reductiveH
  have : Smooth H.X.hom := hHr.smooth
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨g, e, gH, eH, he, heH, hadm⟩ := hc.admissible
  obtain ⟨g', e', gH', eH', he', heH', hadm'⟩ := hc'.admissible
  have hiH : IsMaximalTorus c.inclusionH :=
    conjugatingIsoMaximalTorus F K H hHr dH c.torusH c.inclusionH gH eH heH
  have hiH' : IsMaximalTorus c'.inclusionH :=
    conjugatingIsoMaximalTorus F K H hHr dH c'.torusH c'.inclusionH gH' eH' heH'
  set y := coverPoints F K a₀ h
  set y' := coverPoints F K a₀ h'
  have hx : coverPoints F K a₀ (h' * h⁻¹) = y' * y⁻¹ := by rw [map_mul, map_inv]
  -- the isomorphism `φ : T ≅ T'`
  obtain ⟨φ, hφ⟩ := exists_torusIso_of_centralizer (K := K) c.inclusion c.isMaximal
    c'.inclusion c'.isMaximal γG y y' c.image c'.image hy hy' hcT hcT'
  -- the isomorphism `φ_sc : T_sc ≅ T'_sc`
  obtain ⟨φsc, hφsc⟩ := exists_scTorusIso_of_conj (K := K) a₀ c.inclusion c.isMaximal
    c'.inclusion c'.isMaximal (h' * h⁻¹)
    (by
      rw [hx]
      exact exists_conj_eq_of_centralizer c.inclusion c'.inclusion (GaloisPoint.extend F K G γG)
        y y' (GaloisPoint.extend F K c.torus.toGrp c.image)
        (GaloisPoint.extend F K c'.torus.toGrp c'.image) hy hy' hcT)
    (by
      rw [hx]
      exact conj_inv_conjugate_mem_range c.inclusion c'.inclusion γG y y' c.image c'.image hy hy'
        hcT hcT')
  -- the isomorphism `ψ : T_H ≅ T'_H`
  obtain ⟨ψ, hψ, hψpt⟩ := exists_torusHIso_of_centralizer (K := K) c.inclusionH hiH
    c'.inclusionH hiH' γH c.point c'.point hc.point hc'.point hcH
  refine ⟨φ, φsc, ψ, ⟨hy, hy', ?_, hφsc, ?_, hψ, hψpt⟩⟩
  · intro t
    rw [hx]
    exact hφ t
  -- `φ ∘ f = f' ∘ ψ`: the Weyl argument over `K`
  have hiGK : IsMaximalTorus
      (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion) :=
    (maximalTorusBaseChange F K G c.torus c.inclusion c.isMaximal.1 c.isMaximal.2.1).1
      c.isMaximal
  have : IsClosedImmersion
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion).hom.hom.left := hiGK.2.1
  have : IsClosedImmersion c'.inclusion.hom.hom.left := c'.isMaximal.2.1
  have : Mono c'.inclusion.hom.hom := Over.mono_of_mono_left _
  -- the map `L : T̄_H → T̄` of split tori
  let Lm : dH.toSplitPinning.torus ⟶ dG.toSplitPinning.torus :=
    eH.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding ≫ e.inv
  let Lm' : dH.toSplitPinning.torus ⟶ dG.toSplitPinning.torus :=
    eH'.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c'.embedding ≫ e'.inv
  have hLy : ∀ y₀, ℓ y₀ = y₀ ≫ Lm := by
    intro y₀
    change ℓ y₀ = y₀ ≫ eH.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding ≫
      e.inv
    rw [← Category.assoc eH.hom, ← Category.assoc y₀, hadm y₀, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hLy' : ∀ y₀, ℓ y₀ = y₀ ≫ Lm' := by
    intro y₀
    change ℓ y₀ = y₀ ≫ eH'.hom ≫
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map c'.embedding ≫ e'.inv
    rw [← Category.assoc eH'.hom, ← Category.assoc y₀, hadm' y₀, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hLL : Lm = Lm' := IsSplitTorus.hom_ext_of_cocharacters_over_field
    dH.toSplitPinning.isSplitTorus (fun y₀ => (hLy y₀).symm.trans (hLy' y₀))
  have hcorr : ∀ j, ∃ a, dH.toSplitPinning.rootDatum.coroot j ≫ Lm =
        dG.toSplitPinning.rootDatum.coroot a ∧
      ∀ y₀ : cocharacterLattice dH.toSplitPinning.torus,
        dG.toSplitPinning.rootDatum.toLinearMap (dG.toSplitPinning.rootDatum.root a) (y₀ ≫ Lm) =
          dH.toSplitPinning.rootDatum.toLinearMap (dH.toSplitPinning.rootDatum.root j) y₀ := by
    intro j
    obtain ⟨a, h1, h2⟩ := hroot F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hd j
    exact ⟨a, by rw [← hLy, h1], fun y₀ => by rw [← hLy, h2]⟩
  have hf : eH.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding =
      Lm ≫ e.hom := by
    simp only [Lm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hf' : eH'.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c'.embedding =
      Lm ≫ e'.hom := by
    rw [hLL]
    simp only [Lm', Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- `φ` and `ψ` over `K`
  have hφK := (baseChange_innerIso_eq_of_points (K := K) c.isMaximal.1 c.inclusion c'.inclusion
    φ.hom (y' * y⁻¹) hφ).symm
  have hψK : CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso ψ).hom ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map c'.inclusionH =
      (GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH := by
    rw [← hψ, Functor.map_comp]
    rfl
  -- the points `δ_H` and `γ_T` over `K`
  have hδ : (basePoints F K c.torusH.toGrp).symm (GaloisPoint.extend F K _ c.point) ≫
      (CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding)).hom.hom =
      (basePoints F K c.torus.toGrp).symm (GaloisPoint.extend F K _ c.image) := by
    apply (basePoints F K c.torus.toGrp).injective
    change basePoints F K c.torus.toGrp
      ((basePoints F K c.torusH.toGrp).symm (GaloisPoint.extend F K _ c.point) ≫
        ((GroupScheme.baseChange (algebraBaseMap F K)).map
          (CommGroupScheme.groupHom c.embedding)).hom.hom) = _
    rw [basePoints_comp_baseChange, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
      affinePointsTarget_galoisExtend]
    rfl
  -- `φ(γ_T) = γ_{T'}` on `K`-points
  have hφγ : affinePointsTarget c.torus.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K)
      (GaloisPoint.extend F K _ c.image) = GaloisPoint.extend F K _ c'.image := by
    apply (cancel_mono c'.inclusion.hom.hom).mp
    have h1 := hφ (GaloisPoint.extend F K _ c.image)
    change torusPoints F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal) _ =
      torusPoints F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal) _
    rw [h1, ← hy, ← hy']
    group
  -- `f'(ψ(δ_H)) = γ_{T'}` on `K`-points
  have hψγ : affinePointsTarget c.torusH.toGrp
      (CommGroupScheme.groupHom (ψ.hom ≫ c'.embedding)) (CommAlgCat.of F K)
      (GaloisPoint.extend F K _ c.point) = GaloisPoint.extend F K _ c'.image := by
    rw [affinePointsTarget_galoisExtend]
    congr 1
    change affinePointsTarget c'.torusH.toGrp (CommGroupScheme.groupHom c'.embedding)
      (CommAlgCat.of F F)
      (affinePointsTarget c.torusH.toGrp (CommGroupScheme.groupHom ψ.hom) (CommAlgCat.of F F)
        c.point) = _
    rw [hψpt]
    rfl
  have hfix : (basePoints F K c.torusH.toGrp).symm (GaloisPoint.extend F K _ c.point) ≫
      (CommGroupScheme.groupHom
        (((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso ψ).hom ≫
          (CommGroupScheme.baseChange (algebraBaseMap F K)).map c'.embedding)).hom.hom =
      (basePoints F K c.torus.toGrp).symm (GaloisPoint.extend F K _ c.image) ≫
        (CommGroupScheme.groupHom
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso φ).hom).hom.hom := by
    apply (basePoints F K c'.torus.toGrp).injective
    rw [Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp,
      basePoints_comp_baseChange_groupHom, basePoints_comp_baseChange_groupHom,
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, hφγ, hψγ]
  -- the centralizer of `γ_T` in `G(K)` lies in `T(K)`
  have hcent : ∀ x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X,
      x * ((basePoints F K c.torus.toGrp).symm (GaloisPoint.extend F K _ c.image) ≫
          ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion).hom.hom) =
        ((basePoints F K c.torus.toGrp).symm (GaloisPoint.extend F K _ c.image) ≫
          ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion).hom.hom) * x →
      x ∈ (SubgroupFunctor.range
        ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion)).carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of K)))) := by
    intro x hx
    have h1 := (commute_iff_basePoints c.inclusion (GaloisPoint.extend F K _ c.image)
      (basePoints F K G x)).mpr (by rwa [MulEquiv.symm_apply_apply])
    have h2 := (mem_range_iff_basePoints c.inclusion (basePoints F K G x)).mp (hcT _ h1)
    rwa [MulEquiv.symm_apply_apply] at h2
  have hweyl := comp_eq_comp_of_weyl dG.toSplitPinning.inclusion
    ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion)
    ((GroupScheme.baseChange (algebraBaseMap F K)).map c'.inclusion)
    dH.toSplitPinning.inclusion
    ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH)
    ((GroupScheme.baseChange (algebraBaseMap F K)).map c'.inclusionH)
    dH.toSplitPinning.isConnectedReductive dH.toSplitPinning.isMaximalTorus
    dH.toSplitPinning.isSplitTorus dG.toSplitPinning.isSplitTorus
    dH.toSplitPinning.rootDatum dH.toSplitPinning.isRootDatum
    dG.toSplitPinning.rootDatum dG.toSplitPinning.isRootDatum Lm hcorr e e' eH eH'
    ((basePoints F K G).symm g) ((basePoints F K G).symm g')
    ((basePoints F K H).symm gH) ((basePoints F K H).symm gH')
    (IsConjugatingIso.groupHom_comp_baseChange_eq he)
    (IsConjugatingIso.groupHom_comp_baseChange_eq he')
    (IsConjugatingIso.groupHom_comp_baseChange_eq heH)
    (IsConjugatingIso.groupHom_comp_baseChange_eq heH')
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding)
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).map c'.embedding) hf hf'
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso φ)
    ((basePoints F K G).symm (y' * y⁻¹)) hφK
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso ψ) hψK
    ((basePoints F K c.torus.toGrp).symm (GaloisPoint.extend F K _ c.image)) hcent
    ((basePoints F K c.torusH.toGrp).symm (GaloisPoint.extend F K _ c.point)) hδ hfix
  -- descend the equality along the faithful base change
  let := GaloisCocharacterDescent.faithful_algebraPullback F K
  apply Additive.toMul.injective
  apply (GroupScheme.baseChange (algebraBaseMap F K)).map_injective
  change CommGroupScheme.groupHom
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map (c.embedding ≫ φ.hom)) =
    CommGroupScheme.groupHom
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map (ψ.hom ≫ c'.embedding))
  rw [Functor.map_comp, Functor.map_comp]
  exact congrArg _ hweyl

end Langlands.Endoscopy.TransferFactor.Weil
