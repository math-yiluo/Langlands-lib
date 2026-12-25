import Langlands.Endoscopy.TwistedTransferFactor.ZCentreLattice
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof
import Langlands.GroupScheme.Torus.CharacterFaithfullyFlat
import Langlands.GroupScheme.Torus.DiagonalizableClosedCharacterSurjection
import Langlands.GroupScheme.Torus.DiagonalizablePower
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof
import Langlands.GroupScheme.Torus.SplitSubtorusRetract

/-! # Integral splitting for the dual centre of the source of a z-extension -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup

universe u v
set_option backward.isDefEq.respectTransparency false

namespace CentreLattice

open Diagonalizable

variable {F : Type u} [Field F]

/-- Restriction to a closed split subtorus splits on characters and hence on tori. -/
theorem split_retraction {T Q : CommGroupScheme (Spec (CommRingCat.of F))}
    (hT : IsSplitTorus T.toGrp) (hQ : IsSplitTorus Q.toGrp) (f : T ⟶ Q)
    (hf : IsClosedSubgroup (CommGroupScheme.groupHom f)) : ∃ r : Q ⟶ T, f ≫ r = 𝟙 T := by
  let eT := splitTorusDiagonalizableIso T hT
  let eQ := splitTorusDiagonalizableIso Q hQ
  let i := CommGroupScheme.groupHom f
  let q := characterLattice.comapHom i
  let R := CommRingCat.of F
  have hn : i ≫ eQ.hom = eT.hom ≫ restrictMap R q :=
    splitTorusDiagonalizableIso_naturality hT hQ i
  have hc : IsClosedSubgroup (restrictMap R q) := by
    have he : restrictMap R q = eT.inv ≫ i ≫ eQ.hom := by
      rw [hn, Iso.inv_hom_id_assoc]
    rw [he]
    exact (IsClosedSubgroup.of_iso eT.symm).comp (hf.comp (IsClosedSubgroup.of_iso eQ))
  have hq := surjective_of_isClosedSubgroup_restrictMap q hc
  let := (TorusSurjectionIsogenySection.characterLattice_free_finite hT).1
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q.toIntLinearMap LinearMap.id hq
  have hs' : q.comp s.toAddMonoidHom = AddMonoidHom.id _ :=
    congrArg LinearMap.toAddMonoidHom hs
  have hid : restrictMap R (AddMonoidHom.id (characterLattice T)) =
      𝟙 (groupScheme R (characterLattice T)).toGrp := by
    simpa only [one_smul, powerHom, pow_one] using
      (restrictMap_nsmul_id R (A := characterLattice T) 1)
  refine ⟨Additive.ofMul (eQ.hom ≫ restrictMap R s.toAddMonoidHom ≫ eT.inv), ?_⟩
  change i ≫ eQ.hom ≫ restrictMap R s.toAddMonoidHom ≫ eT.inv = 𝟙 T.toGrp
  rw [← Category.assoc, hn, Category.assoc, ← Category.assoc (restrictMap R q),
    restrictMap_comp, hs', hid, Category.id_comp, eT.hom_inv_id]

variable {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The cover becomes an isomorphism, so its preimage of the maximal torus maps
by a closed immersion. -/
theorem closed_scToTorus (a : Choice F G) (h : HasSimplyConnectedDerivedGroup G) :
    IsClosedSubgroup (CommGroupScheme.groupHom a.scToTorus) := by
  obtain ⟨D, d, hd, hsc⟩ := h
  have hD := hsc.of_iso (a.isCover.isDerivedSubgroup.isRepresentedBy.isoOfIsRepresentedBy
    hd.isRepresentedBy)
  have hc := a.isCover.isSimplyConnectedCover
  have hi : IsIso a.covering := hD.central_isogeny_isIso a.cover a.covering
    hc.isSimplyConnected.isSemisimple hc.isCentralIsogeny
  have hclosed : IsClosedSubgroup (a.covering ≫ a.derivedInclusion) :=
    (IsClosedSubgroup.of_iso (asIso a.covering)).comp a.isCover.isDerivedSubgroup.1
  unfold IsClosedSubgroup at hclosed ⊢
  exact MorphismProperty.of_isPullback (subgroupIntersection_isPullback_scheme
    (a.covering ≫ a.derivedInclusion) a.inclusion) hclosed

private theorem free_quotient {L : Type*} [AddCommGroup L] [Module.Free ℤ L]
    [Module.Finite ℤ L] {U V : Submodule ℤ L} (h : IsCompl U V) :
    Module.Free ℤ (L ⧸ U) :=
  Module.Free.of_equiv (U.quotientEquivOfIsCompl V h).symm

variable (E : Type u) [Field E] [Algebra F E] [IsSepClosure F E]

/-- The coroot image is a direct summand of the geometric cocharacter lattice. -/
theorem free_atChoice (a : Choice F G) (h : HasSimplyConnectedDerivedGroup G) :
    Module.Free ℤ (a.atChoice E) := by
  let b := algebraBaseMap F E
  let f := (CommGroupScheme.baseChange b).map a.scToTorus
  have hf : IsClosedSubgroup (CommGroupScheme.groupHom f) :=
    (closed_scToTorus a h).baseChange b
  have hT := isSplitTorus_baseChange_of_isSepClosure (E := E) a.torus a.isMaximal.1
  have hS := isSplitTorus_baseChange_of_isSepClosure (E := E) a.scTorus a.scPreimage_isTorus
  obtain ⟨r, hr⟩ := split_retraction hS hT f hf
  let R : a.lattice E →ₗ[ℤ] a.scLattice E :=
    (AddMonoidHom.mk' (fun ν => ν ≫ r) (fun _ _ => Preadditive.add_comp _ _ _ _ _ _)).toIntLinearMap
  let P : a.lattice E →ₗ[ℤ] a.corootImage E := (a.corootMap E).rangeRestrict.comp R
  have hp : IsCompl (a.corootImage E) P.ker := by
    apply LinearMap.isCompl_of_proj (f := P)
    rintro ⟨_, ν, rfl⟩
    apply Subtype.ext
    change ((ν ≫ f) ≫ r) ≫ f = ν ≫ f
    rw [Category.assoc ν f r, hr, Category.comp_id]
  let : Module.Free ℤ (a.lattice E) := hT.free_finite_cocharacterLattice.1
  let : Module.Finite ℤ (a.lattice E) := hT.free_finite_cocharacterLattice.2
  exact free_quotient hp

/-- Evaluation at an element of the source becomes evaluation at its image. -/
theorem continuous_pull {M : Type u} {N : Type v} [AddCommGroup M] [AddCommGroup N]
    (l : M →ₗ[ℤ] N) : letI := evaluationTopology N
                      letI := evaluationTopology M
                      Continuous (pull l) := by
  let := evaluationTopology N
  let := evaluationTopology M
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro x
  exact (continuous_apply (l x)).comp (show Continuous
    (fun (χ : Points N) y => χ (Multiplicative.ofAdd y)) from continuous_induced_dom)

end CentreLattice

open CentreLattice

/-- Integral lifts and continuous extension on complex points for every z-extension. -/
theorem zCentreLattice : ZCentreLatticeStatement.{u,v} := by
  intro F E _ _ _ _ H z A B
  let a := chosenChoice F z.H z.isZExtension.source_reductive
  let : Module.Free ℤ A := free_atChoice E a z.isZExtension.derived_simplyConnected
  refine ⟨a.atChoice_finite E, inferInstance, ?_⟩
  intro M _ q hq
  obtain ⟨l, hl⟩ := Module.projective_lifting_property q (projection E z) hq
  refine ⟨l, hl, continuous_pull l, ?_⟩
  rw [← hl]
  rfl

end Langlands.Endoscopy.TwistedTransferFactor
