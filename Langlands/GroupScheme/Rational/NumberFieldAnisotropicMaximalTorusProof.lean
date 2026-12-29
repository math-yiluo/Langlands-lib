import Langlands.GroupScheme.Rational.NumberFieldAnisotropicMaximalTorus
import Langlands.Endoscopy.LocalDuality.EllipticTorusProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof
import Langlands.GroupScheme.Derived.SemisimplePerfectProof
import Langlands.GroupScheme.Reductive.AlmostAllPlacesQuasiSplitProof
import Langlands.GroupScheme.SimplyConnected.SimplyConnectedFieldExtensionProof
import Langlands.GroupScheme.Torus.CocharacterAnisotropy
import Langlands.GroupScheme.Torus.LatticeBaseInvariants
import Langlands.GroupScheme.Lie.OpenMaximalTorusLieCentralizer
import Langlands.GroupScheme.Lie.ElementCentralizerFieldBaseChange
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeReflection
import Langlands.GroupScheme.Torus.MaximalAmbient
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Langlands.Global.CompletionPadic
import Langlands.Global.AdelicSpaceLocalFields
import Langlands.Global.GlobalPlaceTopologyFacts

/-! # Producing an anisotropic maximal torus by approximation at one finite place -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField Limits
open Langlands.Global Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private theorem local_torus {K : Type u} [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (G : GroupScheme (Spec (CommRingCat.of K))) (hG : IsSimplyConnected G)
    (hq : IsQuasiSplit G) :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of K))) (s : S.toGrp ⟶ G),
      IsMaximalTorus s ∧ ∀ ν : cocharacterLattice S, ν = 0 := by
  let E := AlgebraicClosure K
  obtain ⟨a,ha⟩ := localEllipticTorus K E G hq
  have hid : IsDerivedSubgroup (𝟙 G) :=
    ⟨(derivedSubgroup_total_admissible G).1,
      (SubgroupFunctor.range_id G).trans (semisimplePerfect K G hG.isSemisimple).symm⟩
  let e : a.derived ≅ G :=
    a.isCover.isDerivedSubgroup.isRepresentedBy.isoOfIsRepresentedBy hid.isRepresentedBy
  have hπ := a.isCover.isSimplyConnectedCover
  have : IsIso (a.covering ≫ e.hom) :=
    hG.central_isogeny_isIso _ _ hπ.isSimplyConnected.isSemisimple
      (hπ.isCentralIsogeny.comp_iso e)
  refine ⟨a.scTorus, _, a.scInclusion_isMaximalTorus.comp_iso (asIso (a.covering ≫ e.hom)), ?_⟩
  intro ν
  apply cocharacterLattice.algebraBaseChange_injective K E a.scTorus
  rw [map_zero]
  exact ha _ (fun σ => cocharacterLattice.galoisRepresentation_baseChange K E a.scTorus σ ν)

private theorem approximate {F K : Type u} [Field F] [CharZero F]
    [NontriviallyNormedField K] [CompleteSpace K] [CharZero K] [Algebra F K]
    (hd : DenseRange (algebraMap F K))
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    {S : CommGroupScheme (Spec (CommRingCat.of K))}
    {s : S.toGrp ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj G}
    (hs : IsMaximalTorus s) (hν : ∀ ν : cocharacterLattice S, ν = 0) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ G),
      IsMaximalTorus t ∧ IsAnisotropic T.toGrp := by
  let := hG.isAffineHom
  let := hG.smooth
  let b := algebraBaseMap F K
  let B := GroupScheme.baseChange b
  let H := B.obj G
  let : IsAffineHom H.X.hom := inferInstanceAs (IsAffineHom (pullback.snd G.X.hom b))
  let n := Lie.dimension G
  let c : Lie.FiniteCoordinates G n := Lie.finiteCoordinates G
  let cH := c.baseChange F K
  obtain ⟨U,hU,hUn,hcentral⟩ := Lie.exists_open_identityComponent_elementCentralizer_conjugate
    cH s (connectedReductiveFieldExtensionStatement F K G hG) hs
  obtain ⟨v,hv⟩ := (DenseRange.piMap fun _ : Fin n => hd).exists_mem_open hU hUn
  let vK : Fin n → K := fun i => algebraMap F K (v i)
  let X : lieKernel G F := ((c.equiv (.of (CommRingCat.of F) F)).symm v).toMul
  let Y := Lie.kernelFieldExtension (K := K) G X
  have hY : cH.equiv (.of (CommRingCat.of K) K) (Additive.ofMul Y) = vK := by
    change (c.baseChange F K).equiv (.of (CommRingCat.of K) K)
      (Additive.ofMul (Lie.kernelFieldExtension (K := K) G X)) = vK
    rw [Lie.FiniteCoordinates.baseChange_equiv_apply, Lie.kernelBaseChangeLinearEquiv_ofMul,
      Lie.kernelFieldExtension, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply]
    have hc := c.naturality (CommAlgCat.ofHom (Algebra.ofId F K)) (Additive.ofMul X)
    change c.equiv (.of (CommRingCat.of F) K)
      (lieKernelMapLinear G (Algebra.ofId F K) (Additive.ofMul X)) = _ at hc
    change c.equiv (.of (CommRingCat.of F) K)
      (lieKernelMapLinear G (Algebra.ofId F K) (Additive.ofMul X)) = vK
    rw [hc]
    simp only [X, ofMul_toMul, LinearEquiv.apply_symm_apply]
    rfl
  obtain ⟨C,i,hrep,hi⟩ := Lie.elementCentralizer_isClosedRepresentable G X
  let : IsAffineHom C.X.hom := hi.isAffineHom
  let : LocallyOfFiniteType C.X.hom := by
    have : IsClosedImmersion i.hom.hom.left := hi
    rw [← Over.w i.hom.hom]
    infer_instance
  let : Smooth C.X.hom := affineCartierSmooth F C inferInstance inferInstance
  let : IsAffineHom (B.obj C).X.hom := inferInstanceAs (IsAffineHom (pullback.snd C.X.hom b))
  let : Smooth (B.obj C).X.hom := inferInstanceAs (Smooth (pullback.snd C.X.hom b))
  have hrepK : (Lie.elementCentralizer H
      ((cH.equiv (.of (CommRingCat.of K) K)).symm vK).toMul).IsRepresentedBy (B.map i) := by
    rw [← hY, LinearEquiv.symm_apply_apply, toMul_ofMul]
    change (Lie.elementCentralizer ((GroupScheme.baseChange (algebraBaseMap F K)).obj G)
      (Lie.kernelFieldExtension (K := K) G X)).IsRepresentedBy (B.map i)
    rw [Lie.elementCentralizer_fieldBaseChange (E := K) X]
    exact hrep.baseChange b
  obtain ⟨g,a,ha⟩ := hcentral vK hv (B.obj C) (B.map i) (hi.baseChange b) hrepK
  let e := IdentityComponent.baseChangeIso C (algebraMap F K)
  let z : B.obj (identityComponent C) ≅ S.toGrp := e ≪≫ a.symm
  have hT := IsTorus.of_baseChange (K := K) (T := identityComponent C) (IsTorus.of_iso z hs.1)
  let T : CommGroupScheme (Spec (CommRingCat.of F)) :=
    { identityComponent C with comm := hT.isCommMonObj }
  let t := identityComponentι C ≫ i
  have ht : IsClosedSubgroup t := (IdentityComponent.isClosedSubgroup_identityComponentι C).comp hi
  let TK := (CommGroupScheme.baseChange b).obj T
  refine ⟨T,t,?_,isAnisotropic_of_cocharacter_eq_zero T ?_⟩
  · apply IsMaximalTorus.of_baseChange (K := K) ht
    have he : B.map t = z.hom ≫ s ≫ (H.innerIso g).hom := by
      rw [← ha, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
      change B.map (identityComponentι C ≫ i) =
        (IdentityComponent.baseChangeIso C (algebraMap F K)).hom ≫
          identityComponentι (B.obj C) ≫ B.map i
      rw [IdentityComponent.baseChangeIso_hom_identityComponentι_assoc, Functor.map_comp]
    change IsMaximalTorus (T := TK) (B.map t)
    rw [he]
    exact IsMaximalTorus.iso_comp (T' := TK) z (hs.comp_iso (H.innerIso g))
  · intro ν
    apply cocharacterLattice.algebraBaseChange_injective F K T
    let w : TK ≅ S := CommGroupScheme.isoOfGroupIso z
    apply (cancel_mono w.hom).mp
    rw [map_zero, Limits.zero_comp]
    exact hν _

/-- A semisimple simply connected group over a number field has an
anisotropic maximal torus. -/
theorem numberFieldAnisotropicMaximalTorus : NumberFieldAnisotropicMaximalTorusStatement.{u} := by
  intro F _ _ G hG
  have hgr := hG.isSemisimple.isConnectedReductive
  let : Infinite (Langlands.Global.FinitePlace F) := numberField_finitePlaces_infinite F
  obtain ⟨v,hv⟩ := (almostAllPlacesQuasiSplit F G hgr).1.exists
  let K := FiniteCompletion F v
  let : CharZero K := charZero_of_injective_ringHom (algebraMap F K).injective
  let : ValuativeRel K := (CompletionPadic.topologicalData v).valuativeRel
  let : IsNonarchimedeanLocalField K := (CompletionPadic.topologicalData v).localField
  obtain ⟨S,s,hs,hν⟩ := local_torus _ (isSimplyConnectedFieldExtension F K G hG) hv
  let : NontriviallyNormedField K := AdelicSpaceLocalFields.normedField (𝓞 F) F v
  let : CompleteSpace K := AdelicSpaceLocalFields.completeSpace (𝓞 F) F v
  exact approximate (K := K) (v.denseRange_algebraMap F) hgr hs hν

end Langlands.GroupScheme
