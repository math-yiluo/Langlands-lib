import Langlands.GroupScheme.RelativeIdentityComponent.UnderlyingSet
import Langlands.GroupScheme.IdentityComponent

/-! # Relative identity components over a field -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.RelativeIdentityComponent

variable {k : Type u} [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))

/-- The residue-fibre inclusion applied to a pulled-back test point. -/
theorem fiberι_residueFiberPoint_apply {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ G.X)
    (s : Spec (CommRingCat.of k)) (w : ((Over.pullback
      ((Spec (CommRingCat.of k)).fromSpecResidueField s)).obj T).left) :
    G.X.hom.fiberι s ((residueFiberPoint G x s).left w) = x.left (T.hom.fiberι s w) := by
  exact congrArg (fun f : _ ⟶ G.X.left ↦ f w) (residueFiberPoint_fiberι G x s)

/-- The inclusion of a residue fibre sends its identity point to the identity point. -/
theorem fiberι_identityPoint (s : Spec (CommRingCat.of k)) :
    G.X.hom.fiberι s (IdentityComponent.identityPoint (residueFiber G s)) =
      IdentityComponent.identityPoint G := by
  let F := Over.pullback ((Spec (CommRingCat.of k)).fromSpecResidueField s)
  change G.X.hom.fiberι s ((residueFiberPoint G η[G.X] s).left
    ((Functor.LaxMonoidal.ε F).left (IdentityComponent.basePoint _))) = _
  rw [fiberι_residueFiberPoint_apply]
  exact IdentityComponent.unit_left_apply G _

/-- Over a field, the residue-fibre inclusion is a homeomorphism onto the group scheme. -/
def fiberHomeomorph (s : Spec (CommRingCat.of k)) :
    (residueFiber G s).X.left ≃ₜ G.X.left :=
  (G.X.hom.fiberHomeo s).trans
    ((Homeomorph.setCongr (by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact Subsingleton.elim _ _)).trans (Homeomorph.Set.univ _))

theorem fiberHomeomorph_apply (s : Spec (CommRingCat.of k)) (y : (residueFiber G s).X.left) :
    fiberHomeomorph G s y = G.X.hom.fiberι s y := rfl

/-- Over a field, the residue-fibre inclusion maps the identity component of the residue fibre
onto the connected component of the identity point. -/
theorem fiberι_image_identitySet (s : Spec (CommRingCat.of k)) :
    G.X.hom.fiberι s '' IdentityComponent.identitySet (residueFiber G s) =
      connectedComponent (IdentityComponent.identityPoint G) := by
  let h := fiberHomeomorph G s
  have he : h (IdentityComponent.identityPoint (residueFiber G s)) =
      IdentityComponent.identityPoint G := fiberι_identityPoint G s
  have h₁ := h.continuous.image_connectedComponent_subset
    (IdentityComponent.identityPoint (residueFiber G s))
  have h₂ := h.symm.continuous.image_connectedComponent_subset
    (IdentityComponent.identityPoint G)
  rw [he] at h₁
  have he' : h.symm (IdentityComponent.identityPoint G) =
      IdentityComponent.identityPoint (residueFiber G s) := by
    rw [← he, h.symm_apply_apply]
  rw [he'] at h₂
  refine subset_antisymm h₁ fun x hx ↦ ⟨h.symm x, h₂ ⟨x, hx, rfl⟩, h.apply_symm_apply x⟩

/-- Over a field, the underlying set of the relative identity component is the connected
component of the identity point. -/
theorem underlyingSet_eq_connectedComponent :
    underlyingSet G = connectedComponent (IdentityComponent.identityPoint G) := by
  ext x
  constructor
  · rintro ⟨s, y, hy, rfl⟩
    rw [← fiberι_image_identitySet G s]
    exact ⟨y, hy, rfl⟩
  · intro hx
    rw [← fiberι_image_identitySet G (G.X.hom x)] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    exact ⟨_, y, hy, hyx⟩

variable {G}

/-- Over a field, a test point factors through the relative identity component exactly when its
image lies in the connected component of the identity point. -/
theorem factors_iff_range_subset_connectedComponent {H : GroupScheme (Spec (CommRingCat.of k))}
    {i : H ⟶ G} (hi : IsRelativeIdentityComponent G i) (T : Over (Spec (CommRingCat.of k)))
    (x : T ⟶ G.X) :
    (∃ y : T ⟶ H.X, y ≫ i.hom.hom = x) ↔
      Set.range x.left ⊆ connectedComponent (IdentityComponent.identityPoint G) := by
  rw [factors_iff_range_subset _ hi, underlyingSet_eq_connectedComponent]

/-- Over a field, the relative identity component is the connected component of the identity
point. -/
theorem range_eq_connectedComponent {H : GroupScheme (Spec (CommRingCat.of k))}
    {i : H ⟶ G} (hi : IsRelativeIdentityComponent G i) :
    Set.range i.hom.hom.left = connectedComponent (IdentityComponent.identityPoint G) := by
  refine subset_antisymm ((factors_iff_range_subset_connectedComponent hi H.X _).1
    ⟨𝟙 _, Category.id_comp _⟩) fun x hx ↦ ?_
  let T : Over (Spec (CommRingCat.of k)) :=
    Over.mk (G.X.left.fromSpecResidueField x ≫ G.X.hom)
  let t : T ⟶ G.X := Over.homMk (G.X.left.fromSpecResidueField x) rfl
  obtain ⟨y, hy⟩ := (factors_iff_range_subset_connectedComponent hi T t).2 (by
    rintro _ ⟨z, rfl⟩
    change G.X.left.fromSpecResidueField x z ∈ _
    rw [Scheme.fromSpecResidueField_apply]
    exact hx)
  obtain ⟨z⟩ : Nonempty T.left := inferInstanceAs (Nonempty (Spec (G.X.left.residueField x)))
  refine ⟨y.left z, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hy]
  exact Scheme.fromSpecResidueField_apply _ _

/-- Over a field, the relative identity component is connected. -/
theorem connectedSpace_of_isRelativeIdentityComponent {H : GroupScheme (Spec (CommRingCat.of k))}
    {i : H ⟶ G} (hi : IsRelativeIdentityComponent G i) : ConnectedSpace H.X.left := by
  have : IsOpenImmersion i.hom.hom.left := hi.isOpenImmersion
  have hc := isConnected_connectedComponent (x := IdentityComponent.identityPoint G)
  rw [← range_eq_connectedComponent hi, ← Set.image_univ] at hc
  rw [connectedSpace_iff_univ]
  exact ⟨hc.1.of_image,
    (i.hom.hom.left.isOpenEmbedding.isInducing.isPreconnected_image).1 hc.2⟩

/-- Over a field, the relative identity component is its own relative identity component. -/
theorem isRelativeIdentityComponent_id {H : GroupScheme (Spec (CommRingCat.of k))}
    {i : H ⟶ G} (hi : IsRelativeIdentityComponent G i) : IsRelativeIdentityComponent H (𝟙 H) := by
  have := connectedSpace_of_isRelativeIdentityComponent hi
  refine ⟨?_, fun T x ↦ ⟨fun _ ↦ ?_, fun _ ↦ ⟨x, Category.comp_id x⟩⟩⟩
  · change IsOpenImmersion (𝟙 H.X.left)
    infer_instance
  · rw [inRelativeIdentityComponent_iff_range_subset, underlyingSet_eq_connectedComponent,
      PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.subset_univ _

end Langlands.GroupScheme.RelativeIdentityComponent
