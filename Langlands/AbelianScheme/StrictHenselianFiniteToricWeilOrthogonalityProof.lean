import Langlands.AbelianScheme.StrictHenselianFiniteToricWeilOrthogonalityStatement
import Langlands.AbelianScheme.ToricWeilSpecialization
import Langlands.AbelianScheme.NeronDivisibleTorsionSpecializationProof
import Langlands.GroupScheme.CommutativeSubquotients
import Langlands.GroupScheme.IntegralModel.KernelCentralizerTorus
import Langlands.GroupScheme.IntegralModel.RelativeComponentConstruction
import Langlands.GroupScheme.RelativeIdentityComponent.OverField
import Langlands.GroupScheme.RelativeIdentityComponent.SmoothBaseChangeProof
import Langlands.GroupScheme.RelativeIdentityComponent.SmoothExistenceProof
import Langlands.GroupScheme.Torus.SplitTorusCharacterIdempotents

/-! # Finite-level orthogonality for toric Néron points -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TopologicalSpace
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.Tate

namespace Langlands.AbelianScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

private lemma exists_level_lift {S : Scheme.{u}} {H G : GroupScheme S}
    [IsCommMonObj H.X] [IsCommMonObj G.X] {U : Over S} {n : ℕ}
    (i : H ⟶ G) [Mono i.hom.hom] (x : Level G U n)
    (h : ∃ w : U ⟶ H.X, w ≫ i.hom.hom = x.toMul.val) :
    ∃ w : Level H U n, w.toMul.val ≫ i.hom.hom = x.toMul.val := by
  obtain ⟨w, hw⟩ := h
  let f := postcompPoints U i
  have hw' : w ^ n = 1 := by
    apply (cancel_mono i.hom.hom).mp
    change f (w ^ n) = f 1
    rw [map_pow, map_one, show f w = x.toMul.val from hw]
    exact (mem_levelGroup G U n _).mp x.toMul.property
  exact ⟨Additive.ofMul ⟨w, (mem_levelGroup H U n _).mpr hw'⟩, hw⟩

private lemma baseChangeSectionHom_eq_restrictPoints {S S' : Scheme.{u}} (b : S' ⟶ S)
    (G : GroupScheme S) (x : Over.mk (𝟙 S) ⟶ G.X) :
    baseChangeSectionHom b G x = NeronBaseChange.restrictPoints b G x := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [baseChangeSectionHom_fst, NeronBaseChange.restrictPoints_left_fst]
  · exact (baseChangeSectionHom b G x).w.trans
      (NeronBaseChange.restrictPoints_left_snd b G x).symm

private lemma exists_section_lift_of_geometricSpecialPoint {W : Type u} [CommRing W] [IsLocalRing W]
    {G H : GroupScheme (Spec (CommRingCat.of W))} (i : H ⟶ G) [IsOpenImmersion i.hom.hom.left]
    (x : Over.mk (𝟙 (Spec (CommRingCat.of W))) ⟶ G.X)
    (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W))))) ⟶
      ((GroupScheme.baseChange (geometricSpecialPoint W)).obj H).X)
    (hx : x₀ ≫ ((GroupScheme.baseChange (geometricSpecialPoint W)).map i).hom.hom =
      baseChangeSectionHom (geometricSpecialPoint W) G x) :
    ∃ w : Over.mk (𝟙 (Spec (CommRingCat.of W))) ⟶ H.X, w ≫ i.hom.hom = x := by
  let b := geometricSpecialPoint W
  change x₀ ≫ ((GroupScheme.baseChange b).map i).hom.hom = baseChangeSectionHom b G x at hx
  have h := (baseChangeBasePointsEquiv_comp b i x₀).symm
  rw [hx] at h
  have hl := congrArg (fun q : Over.mk b ⟶ G.X => q.left) h
  simp only [baseChangeBasePointsEquiv_left, Over.comp_left, baseChangeSectionHom_fst] at hl
  let p := closedPoint (AlgebraicClosure (ResidueField W))
  have hp : b p = closedPoint W := NeronDivisibleTorsionSpecialization.residueFieldPoint_apply
    (algebraMap (ResidueField W) (AlgebraicClosure (ResidueField W))) p
  have hc : x.left (closedPoint W) ∈ i.hom.hom.left.opensRange := by
    refine ⟨(x₀.left ≫ pullback.fst H.X.hom b) p, ?_⟩
    rw [← Scheme.Hom.comp_apply, hl, Scheme.Hom.comp_apply]
    exact congrArg (fun s : Spec (CommRingCat.of W) => x.left s) hp
  have ht := Scheme.preimage_eq_top_of_closedPoint_mem x.left hc
  have hrange : Set.range x.left ⊆ Set.range i.hom.hom.left := by
    rintro _ ⟨s, rfl⟩
    exact (show s ∈ x.left ⁻¹ᵁ i.hom.hom.left.opensRange from ht ▸ trivial)
  exact ⟨FiniteEtaleImage.liftOver i.hom.hom x hrange, FiniteEtaleImage.liftOver_fac _ _ _⟩

section Generic

variable {W L : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
  [Field L] [Algebra W L] [IsFractionRing W L]
  {A : AbelianScheme (Spec (CommRingCat.of L))} (N : NeronModel W L A)
  {H : GroupScheme (Spec (CommRingCat.of W))}

local notation "b" => Spec.algebraMap W L
local notation "U" => Over.mk (𝟙 (Spec (CommRingCat.of W)))

private lemma exists_genericIso_of_component (i : H ⟶ N.group.toGrp)
    (hi : IsRelativeIdentityComponent N.group.toGrp i) :
    ∃ e : A.toGrp ≅ (GroupScheme.baseChange (Spec.algebraMap W L)).obj H,
      ∀ v : U ⟶ H.X, postcompPoints _ e.inv (baseChangeSectionHom b H v) =
        N.genericPointsHom (v ≫ i.hom.hom) := by
  let F := GroupScheme.baseChange b
  let eN : A.toGrp ≅ F.obj N.group.toGrp := CommGroupScheme.groupIso N.genericIso
  let e' : A.X ≅ (F.obj N.group.toGrp).X := (Grp.forget _).mapIso eN
  let : GeometricallyConnected (F.obj N.group.toGrp).X.hom := by
    let : IsIso e'.inv.left := (Over.forget _).map_isIso e'.inv
    rw [← Over.w e'.inv]
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @GeometricallyConnected)
      e'.inv.left A.X.hom).mpr A.geometricallyConnected
  have hiL : IsRelativeIdentityComponent (F.obj N.group.toGrp) (F.map i) :=
    RelativeIdentityComponent.smoothBaseChange _ N.group.toGrp N.property.smooth H i hi _ b
  let eH := hiL.isoOfGeometricallyConnected
  refine ⟨eN ≪≫ eH.symm, fun v => ?_⟩
  change baseChangeSectionHom b H v ≫ (eH.hom ≫ eN.inv).hom.hom =
    NeronBaseChange.restrictPoints b N.group.toGrp (v ≫ i.hom.hom) ≫ eN.inv.hom.hom
  rw [Grp.comp_hom_hom, ← baseChangeSectionHom_eq_restrictPoints, baseChangeSectionHom_naturality,
    hiL.isoOfGeometricallyConnected_hom, Category.assoc]

end Generic

/-- The finite Weil pairing along the Mumford homomorphism vanishes on a toric torsion section
paired with a torsion section of the relative identity component. -/
theorem strictHenselianFiniteToricWeilOrthogonality :
    StrictHenselianFiniteToricWeilOrthogonalityStatement.{u} := by
  intro W L _ _ _ _ _ _ _ _ A N r t ht n hn P M x y hx hy
  let G := N.group.toGrp
  let S := Spec (CommRingCat.of W)
  let k := AlgebraicClosure (ResidueField W)
  let S₀ := Spec (CommRingCat.of k)
  let U := Over.mk (𝟙 S)
  let b := Spec.algebraMap W L
  let b₀ := geometricSpecialPoint W
  let F₀ := GroupScheme.baseChange b₀
  let T := (GroupScheme.splitTorus.commGroupScheme S₀ (ULift.{u} (Fin r))).toGrp
  let tG : T ⟶ F₀.obj G := CommGroupScheme.groupHom t
  have : Smooth G.X.hom := N.property.smooth
  have : IsSeparated G.X.hom := N.property.separated
  have : QuasiCompact G.X.hom := N.property.quasiCompact
  obtain ⟨H, i, hi, hsm, hconn⟩ := RelativeIdentityComponent.smoothExistence S G N.property.smooth
  have : Mono i.hom.hom := hi.mono_hom
  have : IsCommMonObj H.X := isCommMonObj_of_mono i
  have : IsOpenImmersion i.hom.hom.left := hi.isOpenImmersion
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : CompactSpace G.X.left := QuasiCompact.compactSpace_of_compactSpace G.X.hom
  have : IsNoetherian G.X.left := {}
  have : NoetherianSpace H.X.left :=
    i.hom.hom.left.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  have : QuasiCompact H.X.hom := inferInstance
  have : IsSeparated H.X.hom := by
    rw [← Over.w i.hom.hom]
    infer_instance
  let i₀ := F₀.map i
  have hi₀ : IsRelativeIdentityComponent (F₀.obj G) i₀ :=
    RelativeIdentityComponent.smoothBaseChange S G N.property.smooth H i hi S₀ b₀
  have : Mono i₀.hom.hom := hi₀.mono_hom
  have : IsOpenImmersion i₀.hom.hom.left := hi₀.isOpenImmersion
  have : IsCommMonObj T.X := inferInstanceAs
    (IsCommMonObj (GroupScheme.splitTorus.commGroupScheme S₀ (ULift.{u} (Fin r))).X)
  have : GeometricallyConnected T.X.hom :=
    (isSplitTorus_splitTorus (S := S₀) (ULift.{u} (Fin r))).geometricallyConnected
  obtain ⟨t₀, ht₀⟩ := hi₀.exists_hom_lift tG
  have : Mono tG.hom.hom.left := ht
  have : Mono tG.hom.hom := Over.mono_of_mono_left _
  let sx := pointLevelMap N.specialPointsHom n x
  obtain ⟨z, hz⟩ := exists_level_lift tG sx hx
  have hspecial (v : U ⟶ G.X) : baseChangeSectionHom b₀ G v = N.specialPointsHom v :=
    (baseChangeSectionHom_eq_restrictPoints b₀ G v).trans
      (congrArg (fun f => f v) (NeronBaseChange.specialPointsHom_eq_commRestrictPoints N)).symm
  have hzx : (z.toMul.val ≫ t₀.hom.hom) ≫ i₀.hom.hom = baseChangeSectionHom b₀ G x.toMul.val := by
    rw [Category.assoc, ← Grp.comp_hom_hom, ht₀, hspecial]
    exact hz
  obtain ⟨x', hx'⟩ := exists_level_lift i x
    (exists_section_lift_of_geometricSpecialPoint i x.toMul.val (z.toMul.val ≫ t₀.hom.hom) hzx)
  obtain ⟨y₀, hy₀⟩ := (IdentityComponent.mem_rationalIdentityKernel_iff_lift (F₀.obj G) i₀
    (RelativeIdentityComponent.range_eq_connectedComponent hi₀) _).mp hy
  obtain ⟨y', hy'⟩ := exists_level_lift i y
    (exists_section_lift_of_geometricSpecialPoint i y.toMul.val y₀ (hy₀.trans (hspecial _).symm))
  have hxz : z.toMul.val ≫ t₀.hom.hom = baseChangeSectionHom b₀ H x'.toMul.val := by
    apply (cancel_mono i₀.hom.hom).mp
    rw [hzx, ← baseChangeSectionHom_naturality, hx']
  obtain ⟨e, he⟩ := exists_genericIso_of_component N i hi
  let gen := (postcompPoints _ e.inv).comp (baseChangeSectionHom b H)
  have hlevel (v : Level H U n) (w : Level G U n) (hw : v.toMul.val ≫ i.hom.hom = w.toMul.val) :
      pointLevelMap gen n v = pointLevelMap N.genericPointsHom n w := by
    apply toSection_injective A.toGrp _ n
    change gen v.toMul.val = N.genericPointsHom w.toMul.val
    exact (he v.toMul.val).trans (congrArg N.genericPointsHom hw)
  let D := PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A
  let lam := PolarizedFiniteLevel.lineBundleMumford P A D M
  let E : (Diagonalizable.groupScheme (CommRingCat.of k) (ULift.{u} (Fin r) → ℤ)).toGrp ≅ T :=
    splitTorus.diagIso
  have h := finiteWeilLevel_eq_zero_of_toric_specialization P D lam e _ E t₀ n hn x' y' z hxz
  rwa [hlevel x' x hx', hlevel y' y hy'] at h

end Langlands.AbelianScheme
