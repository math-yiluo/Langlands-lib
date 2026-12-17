import Langlands.Ngo.Local.AuxiliaryImageDual
import Langlands.Ngo.Local.InertiaImageTransportProof
import Langlands.Ngo.Local.WeylTransportProof

/-! # Proof of the auxiliary image comparison -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard
open Langlands.Endoscopy.ConnectedCentreDatum
open CategoryTheory Langlands.GroupScheme.Diagonalizable Representation

universe u v t z r s l m

variable (D : BasedDatum.{u,v,v}) {I : Type t} [Group I] (w w' : I →* D.datum.weylGroup)

section Transport

variable (a : D.datum.Aut)

private theorem rootSpan_stable : Q D ≤ (Q D).comap a.weightMap := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change a.weightMap (D.datum.root i) ∈ Q D
  rw [RootPairing.Hom.root_weightMap_apply]
  exact Submodule.subset_span ⟨_, rfl⟩

/-- Apply the character action of the datum automorphism to both factors. -/
private def auxWeight : X D →ₗ[ℤ] X D :=
  (a.weightMap.restrict (rootSpan_stable D a)).prodMap a.weightMap

private theorem restrict_auxWeight (x : X D) :
    restrict D (auxWeight D a x) = a.weightMap (restrict D x) := by
  change a.weightMap x.1.val + a.weightMap x.2 = a.weightMap (x.1.val + x.2)
  rw [map_add]

private theorem auxWeight_weyl (s s' : D.datum.weylGroup)
    (hs : s'.val * a = a * s.val) (x : X D) :
    weylEquiv D s' • auxWeight D a x = auxWeight D a (weylEquiv D s • x) := by
  apply (pullbackEquiv D).injective
  apply Subtype.ext
  rw [pullbackEquiv_apply, pullbackEquiv_apply, restrict_weyl, restrict_auxWeight,
    restrict_auxWeight, restrict_weyl, snd_weyl]
  apply Prod.ext
  · exact congrArg (fun b : D.datum.Aut => b.weightMap (restrict D x)) hs
  · change a.weightMap x.2 = a.weightMap (weylEquiv D s • x).2
    rw [snd_weyl]

private theorem auxDual_embed (y : D.Y) :
    (auxWeight D a).dualMap (embed D y) = embed D (a.coweightMap y) := by
  apply LinearMap.ext
  intro x
  change D.datum.toLinearMap (restrict D (auxWeight D a x)) y =
    D.datum.toLinearMap (restrict D x) (a.coweightEquiv y)
  rw [restrict_auxWeight]
  exact a.toLinearMap_weightEquiv _ _

private theorem auxDual_weyl (s s' : D.datum.weylGroup)
    (hs : s'.val * a = a * s.val) (y : Y D) :
    (auxWeight D a).dualMap ((weylEquiv D s').val.coweightEquiv y) =
      (weylEquiv D s).val.coweightEquiv ((auxWeight D a).dualMap y) := by
  apply LinearMap.ext
  intro x
  change (datum D).toLinearMap (auxWeight D a x) ((weylEquiv D s').val.coweightEquiv y) =
    (datum D).toLinearMap x ((weylEquiv D s).val.coweightEquiv ((auxWeight D a).dualMap y))
  rw [← (weylEquiv D s').val.toLinearMap_weightEquiv, ← (weylEquiv D s).val.toLinearMap_weightEquiv]
  exact congrArg y (auxWeight_weyl D a s s' hs x)

private theorem auxDual_cocharacter (δ : I ≃* I)
    (h : ∀ i, (w' (δ i)).val = a * (w i).val * a⁻¹) (j : I) (y : Y D) :
    (auxWeight D a).dualMap (cocharacterRep (auxiliary D) (auxiliaryWeyl D w') j y) =
      cocharacterRep (auxiliary D) (auxiliaryWeyl D w) (δ.symm j) ((auxWeight D a).dualMap y) := by
  have hs : ((w' j)⁻¹).val * a = a * ((w (δ.symm j))⁻¹).val := by
    have hj := h (δ.symm j)
    rw [δ.apply_symm_apply] at hj
    rw [Subgroup.coe_inv, Subgroup.coe_inv, hj]
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  have eq := auxDual_weyl D a _ _ hs y
  rw [map_inv, map_inv] at eq
  exact eq

private theorem map_auxiliaryImage (δ : I ≃* I)
    (h : ∀ i, (w' (δ i)).val = a * (w i).val * a⁻¹) :
    ∃ f : auxiliaryImage D w' →+ auxiliaryImage D w,
      ∀ y, f (auxiliaryProjection D w' y) = auxiliaryProjection D w (a.coweightMap y) := by
  have hex := inertiaImage_map_exists (intertwiner D w') (intertwiner D w)
    δ.symm.toMonoidHom a.coweightMap.toAddMonoidHom (auxWeight D a).dualMap.toAddMonoidHom
    (auxDual_cocharacter D w w' a δ h) (auxDual_embed D a)
  obtain ⟨f, hf⟩ := hex.exists
  exact ⟨f, fun y => DFunLike.congr_fun hf y⟩

theorem auxiliaryProjection_surjective : Function.Surjective (auxiliaryProjection D w) :=
  inertiaImageProjection_surjective (intertwiner D w)

/-- The equivalence induced on image groups by conjugation of the inertia map. -/
theorem identifiesAuxiliaryImages (δ : I ≃* I)
    (h : ∀ i, (w' (δ i)).val = a * (w i).val * a⁻¹) :
    IdentifiesAuxiliaryImages D w w' a := by
  obtain ⟨f, hf⟩ := map_auxiliaryImage D w w' a δ h
  obtain ⟨g, hg⟩ := map_auxiliaryImage D w' w a⁻¹ δ.symm (by
    intro i
    have hi := h (δ.symm i)
    rw [δ.apply_symm_apply] at hi
    rw [hi, inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, mul_assoc, inv_mul_cancel, mul_one])
  let e : auxiliaryImage D w' ≃+ auxiliaryImage D w :=
    { toFun := f
      invFun := g
      map_add' := map_add f
      left_inv := by
        intro x
        obtain ⟨y, rfl⟩ := auxiliaryProjection_surjective D w' x
        rw [hf, hg]
        exact congrArg (auxiliaryProjection D w') (a.coweightEquiv.symm_apply_apply y)
      right_inv := by
        intro x
        obtain ⟨y, rfl⟩ := auxiliaryProjection_surjective D w x
        rw [hg, hf]
        exact congrArg (auxiliaryProjection D w) (a.coweightEquiv.apply_symm_apply y) }
  have he : e.toAddMonoidHom.comp (auxiliaryProjection D w') =
      (auxiliaryProjection D w).comp a.coweightMap.toAddMonoidHom := AddMonoidHom.ext hf
  refine ⟨e, ⟨he, fun R => ?_⟩, fun k hk => ?_⟩
  · rw [restrictMap_comp, restrictMap_comp, he]
  · apply AddEquiv.ext
    intro x
    obtain ⟨y, rfl⟩ := auxiliaryProjection_surjective D w' x
    exact DFunLike.congr_fun (hk.1.trans he.symm) y

end Transport

section Arithmetic

variable {G : Type t} [Group G] (S : Subgroup G) [S.Normal] (π : S →* D.datum.weylGroup)
  (a : G →* D.datum.Aut) (ha : ∀ i : S, a i.val = (π i).val)

include ha in
private theorem auxAmbientMap_exists (g : G) :
    ∃ f : auxiliaryImage D π →+ auxiliaryImage D π,
      ∀ y, f (auxiliaryProjection D π y) = auxiliaryProjection D π (((a g)⁻¹).coweightMap y) := by
  let δ : S ≃* S := S.normalizerMonoidHom ⟨g⁻¹, by rw [Subgroup.normalizer_eq_top]; trivial⟩
  apply map_auxiliaryImage D π π (a g)⁻¹ δ
  intro i
  rw [← ha, ← ha]
  change a (g⁻¹ * i.val * (g⁻¹)⁻¹) = _
  rw [map_mul, map_mul, map_inv, map_inv, map_inv]

private def auxAmbientMap (g : G) : Module.End ℤ (auxiliaryImage D π) :=
  (auxAmbientMap_exists D S π a ha g).choose.toIntLinearMap

private theorem auxAmbientMap_proj (g : G) (y : D.Y) :
    auxAmbientMap D S π a ha g (auxiliaryProjection D π y) =
      auxiliaryProjection D π (((a g)⁻¹).coweightMap y) :=
  (auxAmbientMap_exists D S π a ha g).choose_spec y

private def auxAmbientRep : Representation ℤ G (auxiliaryImage D π) where
  toFun := auxAmbientMap D S π a ha
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := auxiliaryProjection_surjective D π x
    rw [auxAmbientMap_proj, map_one, inv_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := auxiliaryProjection_surjective D π x
    rw [Module.End.mul_apply, auxAmbientMap_proj, auxAmbientMap_proj, auxAmbientMap_proj,
      map_mul, mul_inv_rev]
    rfl

/-- The arithmetic action on the auxiliary image, allowing outer datum automorphisms. -/
def auxiliaryImageAction : Representation ℤ (G ⧸ S) (auxiliaryImage D π) :=
  QuotientGroup.lift S (auxAmbientRep D S π a ha) (by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := auxiliaryProjection_surjective D π x
    change auxAmbientMap D S π a ha g (auxiliaryProjection D π y) = auxiliaryProjection D π y
    rw [auxAmbientMap_proj, show a g = (π ⟨g, hg⟩).val from ha ⟨g, hg⟩]
    exact congrArg (coinvariantMap D π).toAddMonoidHom.rangeRestrict
      (Coinvariants.mk_self_apply (cocharacterRep D π) ⟨g, hg⟩ y))

theorem auxiliaryImageAction_proj (g : G) (y : D.Y) :
    auxiliaryImageAction D S π a ha (QuotientGroup.mk g) (auxiliaryProjection D π y) =
      auxiliaryProjection D π (((a g)⁻¹).coweightMap y) :=
  auxAmbientMap_proj D S π a ha g y

end Arithmetic

theorem auxiliaryImageDual : AuxiliaryImageDualStatement.{u,v,t,z,r,s,l,m} := by
  intro D
  refine ⟨?_, ?_, ?_⟩
  · intro I _ w
    refine ⟨fun R => isClosedImmersion_restrictMap R _ (auxiliaryProjection_surjective D w),
      ?_, fun w' a δ => identifiesAuxiliaryImages D w w' a δ⟩
    intro K _ _ κ
    exact inertiaWeylCriterion D (auxiliary D) (Equiv.refl D.I) (weylEquiv D)
      (weylEquiv_ofIdx D) w (cocharacterRep D w)
      (cocharacterRep (auxiliary D) (auxiliaryWeyl D w)) (fun _ _ => rfl)
      (intertwiner D w) (intertwiner_injective D w) (intertwiner_coroot D w) κ
  · intro F _ Ω _ _ k _ _ A _ _ ρ x h u
    obtain ⟨h', he⟩ := monodromy_translate F ρ x h u
    refine ⟨h', identifiesAuxiliaryImages D _ _ (u⁻¹).val (MulEquiv.refl _) ?_⟩
    intro σ
    rw [MulEquiv.refl_apply, he, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
  · intro G _ S _ π a ha q
    refine ⟨auxiliaryImageAction D S π a ha,
      fun g => ⟨auxiliaryImageAction_proj D S π a ha g, fun R => ?_⟩, ?_⟩
    · rw [restrictMap_comp, restrictMap_comp]
      exact congrArg (restrictMap R) (AddMonoidHom.ext (auxiliaryImageAction_proj D S π a ha g))
    · intro ξ hξ
      apply MonoidHom.ext
      intro b
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective b
      apply LinearMap.ext
      intro x
      obtain ⟨y, rfl⟩ := auxiliaryProjection_surjective D π x
      exact ((hξ g).1 y).trans (auxiliaryImageAction_proj D S π a ha g y).symm

end Langlands.Ngo.Local
