import Langlands.Ngo.ToralTangentProof
import Langlands.Ngo.ToralTransport
import Langlands.Ngo.KostantSection
import Langlands.Ngo.PrincipalIsoProof
import Langlands.GroupScheme.Lie.VectorMapProof
import Langlands.GroupScheme.Reductive.PinnedAutomorphismLift
import Langlands.GroupScheme.SplitExistence.LieMatrix

/-! # Pinned equivariance by invariant restriction -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj
universe u w z

namespace Langlands.Ngo

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {X : Type u} [AddCommGroup X] {I : Type w} {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y}

section Restriction

variable {A : Type u} [CommRing A] [Algebra k A]

private theorem vector_toral_comp (r : toralInvariants k P →ₐ[k] functionAlgebra G)
    (x : Additive (lieKernel G A)) :
    vectorPoints G A x ≫ toralBasePoints k P (functionAlgebra G) r =
      toralBasePoints k P A ((evaluation G A x).comp r) := by
  change (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (evaluation G A x)).op ≫
    (algSpec (CommRingCat.of k)).map _ = _
  rw [← Functor.map_comp]
  rfl

/-- Restriction to the pinned torus detects invariant maps to another toral quotient. -/
theorem IsCharacteristicMap.invariant_ext (hχ : IsCharacteristicMap p χ)
    {r s : vectorScheme G ⟶ toralBase k P}
    (hr : ∀ (C : Type u) [CommRing C] [Algebra k C] (g : Lie.AffinePoints G C)
      (x : Additive (lieKernel G C)), vectorPoints G C (adjoint G C g x) ≫ r = vectorPoints G C x ≫ r)
    (hs : ∀ (C : Type u) [CommRing C] [Algebra k C] (g : Lie.AffinePoints G C)
      (x : Additive (lieKernel G C)), vectorPoints G C (adjoint G C g x) ≫ s = vectorPoints G C x ≫ s)
    (he : ∀ (C : Type u) [CommRing C] [Algebra k C] (ξ : lieKernel p.torus.toGrp C),
      vectorPoints G C (Additive.ofMul (targetMap p.inclusion C ξ)) ≫ r =
        vectorPoints G C (Additive.ofMul (targetMap p.inclusion C ξ)) ≫ s) : r = s := by
  obtain ⟨e, ⟨f, hf, hres⟩, _⟩ := hχ
  obtain ⟨t, ht, _⟩ := toralTangent k p.torus p.isSplitTorus
  obtain ⟨a, rfl⟩ := (toralBasePoints k P (functionAlgebra G)).surjective r
  obtain ⟨b, rfl⟩ := (toralBasePoints k P (functionAlgebra G)).surjective s
  congr 1
  apply AlgHom.ext
  intro y
  have ha : a y ∈ adjointInvariants G := by
    intro C _ _ g x
    have h := hr C g x
    rw [vector_toral_comp, vector_toral_comp, (toralBasePoints k P C).injective.eq_iff] at h
    exact DFunLike.congr_fun h y
  have hb : b y ∈ adjointInvariants G := by
    intro C _ _ g x
    have h := hs C g x
    rw [vector_toral_comp, vector_toral_comp, (toralBasePoints k P C).injective.eq_iff] at h
    exact DFunLike.congr_fun h y
  let R := toralAlgebra k (characterLattice p.torus)
  obtain ⟨ξ, hξ⟩ := (t R).surjective (AlgHom.id k R)
  have h := he R ξ
  rw [vector_toral_comp, vector_toral_comp, (toralBasePoints k P R).injective.eq_iff,
    ← hf R ξ _ (ht R ξ), hξ, AlgHom.id_comp] at h
  apply congrArg Subtype.val (e.injective (a₁ := ⟨a y, ha⟩) (a₂ := ⟨b y, hb⟩) ?_)
  apply Subtype.ext
  rw [hres, hres]
  exact DFunLike.congr_fun h y

end Restriction

section Pinned

variable (d : p.basedRootDatumAut) {C : Type u} [CommRing C] [Algebra k C]

/-- The split action on the Lie vector scheme by the differentials of pinned lifts. -/
def pinnedLieAction (p : SplitPinning G) : p.basedRootDatumAut →* Aut (vectorScheme G) where
  toFun d := .of
    { hom := vectorMap (p.basedRootDatumAutLift d).asIso.hom
      inv := vectorMap (p.basedRootDatumAutLift d).asIso.inv
      hom_inv_id := by
        rw [← ((vectorMap_spec G).2.2.2.2 G _).2.2, Iso.hom_inv_id, (vectorMap_spec G).1]
      inv_hom_id := by
        rw [← ((vectorMap_spec G).2.2.2.2 G _).2.2, Iso.inv_hom_id, (vectorMap_spec G).1] }
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    change vectorMap (p.basedRootDatumAutLift 1).asIso.hom = 𝟙 _
    rw [map_one]
    exact (vectorMap_spec G).1
  map_mul' d e := by
    apply Aut.ext
    apply Iso.ext
    change vectorMap (p.basedRootDatumAutLift (d * e)).asIso.hom =
      vectorMap (p.basedRootDatumAutLift e).asIso.hom ≫ vectorMap (p.basedRootDatumAutLift d).asIso.hom
    rw [map_mul, ← ((vectorMap_spec G).2.2.2.2 G _).2.2]
    rfl

theorem IsToralTangent.pinned {ξ : lieKernel p.torus.toGrp C}
    {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] C} (hx : IsToralTangent ξ x) :
    IsToralTangent
      (targetMap (CommGroupScheme.groupHom (p.basedRootDatumAutTorusLift d).asIso.hom) C ξ)
      (x.comp (toralTransport k p.rootDatum d.val⁻¹)) := by
  intro y
  rw [AlgHom.comp_apply, toralTransport_linear, hx]
  have h := DFunLike.congr_fun (p.basedRootDatumAutTorusLift_character d⁻¹) y
  rw [map_inv] at h
  change (p.basedRootDatumAutTorusLift d).asIso.hom ≫ y = (d.val⁻¹).weightEquiv y at h
  rw [← h, characterValue_comp]
  rfl

private theorem target_inclusion (ξ : lieKernel p.torus.toGrp C) :
    targetMapLinear (p.basedRootDatumAutLift d).asIso.hom C
      (Additive.ofMul (targetMap p.inclusion C ξ)) =
    Additive.ofMul (targetMap p.inclusion C
      (targetMap (CommGroupScheme.groupHom (p.basedRootDatumAutTorusLift d).asIso.hom) C ξ)) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change (ξ.val ≫ p.inclusion.hom.hom) ≫ (p.basedRootDatumAutLift d).asIso.hom.hom.hom =
    (ξ.val ≫ (CommGroupScheme.groupHom (p.basedRootDatumAutTorusLift d).asIso.hom).hom.hom) ≫
      p.inclusion.hom.hom
  rw [Category.assoc, Category.assoc]
  exact congrArg (fun i => ξ.val ≫ i.hom.hom) (p.basedRootDatumAutLift_square d)

/-- The differential of the pinned lift induces the given action on the quotient. -/
theorem IsCharacteristicMap.pinned (h : IsCharacteristicMap p χ) (d : p.basedRootDatumAut) :
    vectorMap (p.basedRootDatumAutLift d).asIso.hom ≫ χ =
      χ ≫ (toralBaseTransport k p.rootDatum d.val).asIso.hom := by
  apply h.invariant_ext
  · intro A _ _ g x
    rw [← Category.assoc, ← Category.assoc, vectorPoints_vectorMap, vectorPoints_vectorMap,
      SplitExistence.targetMapLinear_adjoint, h.adjoint_eq]
  · intro A _ _ g x
    rw [← Category.assoc, ← Category.assoc, h.adjoint_eq]
  · intro A _ _ ξ
    obtain ⟨t, ht, _⟩ := toralTangent k p.torus p.isSplitTorus
    rw [← Category.assoc, ← Category.assoc, vectorPoints_vectorMap, target_inclusion,
      h.toral_eq (IsToralTangent.pinned d (ht A ξ)), h.toral_eq (ht A ξ), Category.assoc,
      ← toralSpaceTransport_cover, ← Category.assoc, toralSpaceTransport_hom,
      ← Functor.map_comp]
    rfl

end Pinned

theorem InKostantSlice.map {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
    {q : SplitPinning H} (i : SplitPinning.Iso p q) (hc : GoodCharacteristic k p.base)
    {C : Type u} [CommRing C] [Algebra k C] {x : Additive (lieKernel G C)}
    (hx : InKostantSlice p x) : InKostantSlice q (targetMapLinear i.groupIso.hom C x) := by
  unfold InKostantSlice at hx ⊢
  let L := targetMapLinear i.groupIso.hom C
  have h := Submodule.mem_map_of_mem (f := L) hx
  rw [Submodule.map_span, ← Set.image_comp] at h
  have he : L ∘ lieKernelMapLinear G (Algebra.ofId k C) =
      lieKernelMapLinear H (Algebra.ofId k C) ∘ targetMapLinear i.groupIso.hom k := by
    funext y
    exact lieKernelTargetLinear_map i.groupIso.hom (Algebra.ofId k C) y
  rw [he, Set.image_comp, ← Submodule.map_coe, map_principalCentralizer, map_sub] at h
  change targetMapLinear i.groupIso.hom C x - targetMapLinear i.groupIso.hom C _ ∈ _ at h
  rw [lieKernelTargetLinear_map, map_principalMinus i hc] at h
  exact h

theorem IsKostantSection.pinned {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
    (h : IsKostantSection p χ ε) (hχ : IsCharacteristicMap p χ) (hc : GoodCharacteristic k p.base)
    (d : p.basedRootDatumAut) :
    (toralBaseTransport k p.rootDatum d.val).asIso.hom ≫ ε =
      ε ≫ vectorMap (p.basedRootDatumAutLift d).asIso.hom := by
  have H (C : Type u) [CommRing C] [Algebra k C]
      (a : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k C)) ⟶ toralBase k p.rootDatum) :
      a ≫ (toralBaseTransport k p.rootDatum d.val).asIso.hom ≫ ε =
        a ≫ ε ≫ vectorMap (p.basedRootDatumAutLift d).asIso.hom := by
    have he := (h.mem a).map (p.isoOfBasedRootDatumAut d) hc
    have hfix := (h.2 C _).mp he
    rw [← vectorPoints_vectorMap, (vectorPoints G C).apply_symm_apply] at hfix
    change (((a ≫ ε) ≫ vectorMap (p.basedRootDatumAutLift d).asIso.hom) ≫ χ) ≫ ε = _ at hfix
    rw [Category.assoc _ _ χ, hχ.pinned d, Category.assoc a ε, ← Category.assoc ε χ,
      h.1, Category.id_comp, Category.assoc, Category.assoc] at hfix
    exact hfix
  have he := H (toralInvariants k p.rootDatum) (𝟙 _)
  rw [Category.id_comp, Category.id_comp] at he
  exact he

end Langlands.Ngo
