import Langlands.GroupScheme.RelativeIdentityComponentFiberComparison
import Langlands.Ngo.Hitchin.PicardExtension
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import WeilConjectures.Mathlib.Topology.KrullDimension

/-! # Affineness of the neutral subgroup over a curve -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.GroupScheme.RelativeIdentityComponent

namespace Langlands.Ngo.Hitchin

variable {X Y Z : Scheme.{u}} [IrreducibleSpace X] [NoetherianSpace X]

/-- An open immersion which contains all fibres over a nonempty open of a curve
and is closed on each closed fibre is affine. -/
theorem affineOpen_of_closedFibers (hdim : topologicalKrullDim X ≤ 1)
    (p : Y ⟶ X) (j : Z ⟶ Y) [IsOpenImmersion j]
    (U : X.Opens) (hne : (U : Set X).Nonempty)
    (hU : p ⁻¹' (U : Set X) ⊆ Set.range j)
    (hcl : ∀ s : X, IsClosed ({s} : Set X) → IsClosed (Set.range j ∩ (p ⁻¹' {s}))) :
    IsAffineHom j := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro y
  by_cases hy : y ∈ Set.range j
  · obtain ⟨V, hV, hyV, hVj⟩ :=
      exists_isAffineOpen_mem_and_subset (show y ∈ j.opensRange from hy)
    exact ⟨V, hyV, hV, hV.preimage_of_isOpenImmersion j hVj⟩
  obtain ⟨A, hA, hyA, _⟩ :=
    exists_isAffineOpen_mem_and_subset (show p y ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hrU, hr⟩ := hA.exists_basicOpen_le
    (⟨genericPoint X, (genericPoint_specializes x).mem_open U.isOpen hx⟩ : U)
    ((genericPoint_specializes (p y)).mem_open A.isOpen hyA)
  let D := X.basicOpen r
  have hD : (D : Set X).Nonempty := ⟨genericPoint X, hr⟩
  have hfin := D.isOpen.finite_compl_of_topologicalKrullDim_le_one hdim hD
  let C := ⋃ s ∈ (D : Set X)ᶜ, Set.range j ∩ p ⁻¹' {s}
  have hc : IsClosed C := hfin.isClosed_biUnion fun s hs =>
    hcl s (D.isOpen.isClosed_singleton_of_mem_compl hdim hD hs)
  let E : Y.Opens := ⟨Cᶜ, hc.isOpen_compl⟩
  have hyE : y ∈ E := by
    intro h
    obtain ⟨s, _, hys, _⟩ := Set.mem_iUnion₂.mp (show y ∈ C from h)
    exact hy hys
  obtain ⟨V, hV, hyV, hVE⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ (p ⁻¹ᵁ A) ⊓ E from ⟨hyA, hyE⟩)
  refine ⟨V, hyV, hV, ?_⟩
  rw [← j.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf]
  have hVA : V ≤ p ⁻¹ᵁ A := hVE.trans inf_le_left
  have he : j.opensRange ⊓ V =
      Y.basicOpen (Y.presheaf.map (homOfLE hVA).op (p.app A r)) := by
    rw [Scheme.basicOpen_res, ← p.preimage_basicOpen]
    ext z
    constructor
    · rintro ⟨hz, hzV⟩
      refine ⟨hzV, ?_⟩
      by_contra hzD
      exact (hVE hzV).2 (Set.mem_iUnion₂.mpr ⟨p z, hzD, hz, rfl⟩)
    · rintro ⟨hzV, hzD⟩
      exact ⟨hU (hrU hzD), hzV⟩
  rw [he]
  exact hV.basicOpen _

/-- Over an irreducible noetherian curve the relative identity component
is affine if the original group is affine and has connected fibres on
a nonempty open. -/
theorem relativeIdentityComponent_affine (hdim : topologicalKrullDim X ≤ 1)
    (G : GroupScheme X) [IsAffineHom G.X.hom] {H : GroupScheme X} (i : H ⟶ G)
    (hi : IsRelativeIdentityComponent G i) (U : X.Opens) (hne : (U : Set X).Nonempty)
    (hconn : ∀ s ∈ U, ConnectedSpace (residueFiber G s).X.left) : IsAffineHom H.X.hom := by
  have : IsOpenImmersion i.hom.hom.left := hi.isOpenImmersion
  have hU : G.X.hom ⁻¹' (U : Set X) ⊆ Set.range i.hom.hom.left := by
    intro y hy
    let s := G.X.hom y
    have : ConnectedSpace (residueFiber G s).X.left := hconn s hy
    obtain ⟨z, hz⟩ : y ∈ Set.range (G.X.hom.fiberι s) := by
      rw [Scheme.Hom.range_fiberι]
      rfl
    rw [← hz]
    change z ∈ G.X.hom.fiberι s ⁻¹' Set.range i.hom.hom.left
    rw [preimage_range_inclusion_eq_identitySet G i hi s]
    change z ∈ connectedComponent (IdentityComponent.identityPoint (residueFiber G s))
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  have : IsAffineHom i.hom.hom.left :=
    affineOpen_of_closedFibers hdim G.X.hom i.hom.hom.left U hne hU
      (isClosed_inter_fiber_range_inclusion G i hi)
  rw [← Over.w i.hom.hom]
  infer_instance

/-- A fibrewise neutral subgroup on a curve, with connected ambient
fibres over a nonempty open. -/
structure NeutralInclusion {S : Scheme.{u}} {H G : CommGroupScheme S} (i : H ⟶ G) : Prop where
  dim : topologicalKrullDim S ≤ 1
  neutral : IsRelativeIdentityComponent G.toGrp (CommGroupScheme.groupHom i)
  connected : ∃ U : S.Opens, (U : Set S).Nonempty ∧
    ∀ s ∈ U, ConnectedSpace (residueFiber G.toGrp s).X.left

namespace NeutralInclusion

variable {H G : CommGroupScheme X} {i : H ⟶ G}

theorem affine [IsAffineHom G.X.hom] (h : NeutralInclusion i) : IsAffineHom H.X.hom := by
  obtain ⟨U, hne, hc⟩ := h.connected
  exact relativeIdentityComponent_affine h.dim G.toGrp (CommGroupScheme.groupHom i)
    h.neutral U hne hc

omit [IrreducibleSpace X] [NoetherianSpace X] in
theorem smooth [Smooth G.X.hom] (h : NeutralInclusion i) : Smooth H.X.hom := by
  let j := CommGroupScheme.groupHom i
  have : IsOpenImmersion j.hom.hom.left := h.neutral.isOpenImmersion
  change Smooth H.toGrp.X.hom
  rw [← Over.w j.hom.hom]
  infer_instance

variable {k : Type u} [Field k] (C : Over (Spec (.of k)))
  [IrreducibleSpace C.left] [NoetherianSpace C.left] {J K : CommGroupScheme C.left}
  [IsAffineHom K.X.hom] [Smooth K.X.hom] {f : J ⟶ K}

/-- The component homomorphism of §4.10 for extension from the
neutral subgroup. Only the ambient group needs to be given affine and smooth. -/
def componentMap (h : NeutralInclusion f) :
    letI := h.affine
    letI := h.smooth
    picardComponents C J →+ picardComponents C K :=
  letI := h.affine
  letI := h.smooth
  picardComponentsMap C f

theorem componentMap_class (h : NeutralInclusion f)
    {P : FppfTorsor J.toGrp} {Q : FppfTorsor K.toGrp}
    (a : FppfTorsor.Along (CommGroupScheme.groupHom f) P Q) :
    h.componentMap C (picardClass C J P) = picardClass C K Q := by
  let _ := h.affine
  let _ := h.smooth
  exact picardComponentsMap_class C f a

end NeutralInclusion
end Langlands.Ngo.Hitchin
