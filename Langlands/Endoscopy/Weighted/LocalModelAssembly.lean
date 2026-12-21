import Langlands.Endoscopy.Weighted.LocalModelGroup

/-! # Assembling the ambient group from the twisted group over the integers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalModel

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open Nonstandard Langlands.GroupScheme.SplitExistence.ChevalleyData Langlands.LinearAlgebra
open scoped CategoryTheory.MonObj ValuativeRel

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
local notation "K" => SeparableClosure F

set_option maxHeartbeats 1600000

/-- The ambient group of the local model, from a twisted torus `Bt` and a twisted pinned group
`H` of the copy of `D` over `𝒪[F]`, with the descended torus inclusion `j`, once the facts read
through frames over fields are available: the torus splits over `K` and is maximal there and
in the special fibre, and over `K` it carries a reduced root datum identified with the copy of
`D`, on whose characters the Galois action is the action of the copy. -/
theorem exists_ambient_of_frames (π : UnramifiedQuotient F Γ) (σ : Γ →* D.datum.Aut)
    (B : D.datum.Base) (hB : ∀ g, σ g ∈ basedAutomorphisms D.datum B)
    {k : Type u} [Field k] (f : Spec (CommRingCat.of ↥𝒪[F]) ⟶ Spec (CommRingCat.of k))
    {P : EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[F]))
      (basedAutomorphisms (copy.{u} D B).datum (copy.{u} D B).base)}
    (Bt : TwistedGroup P (torusAction (copy.{u} D B) f)) (H : PinnedForm (copy.{u} D B) f P)
    (j : Bt.bundle ⟶ H.bundle) [IsAffineHom Bt.bundle.X.hom] [IsAffineHom H.bundle.X.hom]
    [IsAffineHom ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj H.bundle).X.hom]
    (hH : IsReductive H.bundle)
    (hj : ∀ {T : Over (Spec (CommRingCat.of ↥𝒪[F]))} (e : P.F.obj (op T))
      (x : T ⟶ ((GroupScheme.baseChange f).obj (Tk (X := (copy.{u} D B).X) k).toGrp).X),
      Bt.chart e x ≫ j.hom.hom = H.chart e
        (x ≫ ((GroupScheme.baseChange f).map (splitPinning (copy.{u} D B) k).inclusion).hom.hom))
    (hmax : IsMaximalTorus (T := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj
        (twistedTorus Bt)) ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).map j))
    (hsplit : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj
      ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj (twistedTorus Bt))).toGrp)
    (hmaxSplit : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj
        ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj (twistedTorus Bt)))
      ((GroupScheme.baseChange (algebraBaseMap F K)).map
        ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map j)))
    (hroot : ∃ (R : Type u) (_ : Finite R)
      (Q : RootDatum R
        (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj
          ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj (twistedTorus Bt))))
        (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj
          ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj (twistedTorus Bt))))),
      IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj
          ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj (twistedTorus Bt)))
        ((GroupScheme.baseChange (algebraBaseMap F K)).map
          ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map j)) Q ∧
      Q.IsReduced ∧
      ∃ (weight' : (copy.{u} D B).X ≃ₗ[ℤ] characterLattice
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj
            ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj (twistedTorus Bt))))
        (index' : R ≃ (copy.{u} D B).I),
        (∀ i, weight' ((copy.{u} D B).datum.root (index' i)) = Q.root i) ∧
        (∀ i χ, Q.toLinearMap (weight' χ) (Q.coroot i) =
          (copy.{u} D B).datum.toLinearMap χ ((copy.{u} D B).datum.coroot (index' i))) ∧
        ∀ (s : K ≃ₐ[F] K) χ, characterLattice.galoisRepresentation F K
            ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj (twistedTorus Bt)) s
              (weight' χ) =
          weight' ((copyAction.{u} σ B hB (π.proj s)).val.weightEquiv χ)) :
    Nonempty (Ambient F π σ) := by
  obtain ⟨R, _, Q, hQ, hred, weight', index', root', pairing', action'⟩ := hroot
  obtain ⟨weight, index, hroot, hpairing, haction⟩ := copy_transport σ B hB π.proj Q
    (fun s x => characterLattice.galoisRepresentation F K
      ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj (twistedTorus Bt)) s x)
    weight' index' root' pairing' action'
  have : Smooth H.bundle.X.hom := hH.smooth
  have hG := hH.isConnectedReductive_algebraMap F
  have : Smooth ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj H.bundle).X.hom :=
    hG.smooth
  have : IsAffineHom ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj
      (twistedTorus Bt)).toGrp.X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback Bt.bundle.X.hom (Spec.algebraMap ↥𝒪[F] F)) inferInstance
  have he : (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map j ≫
      (integralModel H.bundle).genericIso.hom =
        (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map j :=
    Category.comp_id _
  exact ⟨{
    G := (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj H.bundle
    reductive := hG
    model := integralModel H.bundle
    smooth := integralModel_isSmooth H.bundle
    special := hH.isConnectedReductive_algebraMap 𝓀[F]
    T := twistedTorus Bt
    j := j
    isTorus := isTorus_twist Bt
    closed := isClosedSubgroup_torusMap Bt H j hj
    maximal := hmax
    split := hsplit
    maximalSplit := he ▸ hmaxSplit
    rootIndex := R
    rootDatum := Q
    isRootDatum := he ▸ hQ
    reduced := hred
    weight := weight
    index := index
    root := hroot
    pairing := hpairing
    action := haction }⟩

end Langlands.Endoscopy.Weighted.LocalModel
