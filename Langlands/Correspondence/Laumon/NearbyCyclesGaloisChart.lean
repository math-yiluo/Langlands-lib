import Langlands.Correspondence.Laumon.NearbyCycles

/-!
# Multiplicativity of the Galois automorphisms of the strict chart
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k]

section Rings

theorem unramifiedGalois_mul (σ τ : Gal(endGenericClosure k/endField k)) :
    unramifiedGalois (σ * τ) = (unramifiedGalois σ).comp (unramifiedGalois τ) :=
  RingHom.ext fun _ => Subtype.ext rfl

theorem unramifiedGalois_one :
    unramifiedGalois (1 : Gal(endGenericClosure k/endField k)) = RingHom.id _ :=
  RingHom.ext fun _ => Subtype.ext rfl

theorem strictRingGalois_mul (σ τ : Gal(endGenericClosure k/endField k)) :
    strictRingGalois (σ * τ) = (strictRingGalois σ).comp (strictRingGalois τ) :=
  RingHom.ext fun _ => Subtype.ext (Subtype.ext rfl)

theorem strictRingGalois_one :
    strictRingGalois (1 : Gal(endGenericClosure k/endField k)) = RingHom.id _ :=
  RingHom.ext fun _ => Subtype.ext (Subtype.ext rfl)

theorem strictResidueGalois_mul (σ τ : Gal(endGenericClosure k/endField k)) :
    strictResidueGalois (σ * τ) = (strictResidueGalois σ).comp (strictResidueGalois τ) :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)

theorem strictResidueGalois_one :
    strictResidueGalois (1 : Gal(endGenericClosure k/endField k)) = RingHom.id _ :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)

theorem unramifiedGalois_of_mem_fixingSubgroup (σ : Gal(endGenericClosure k/endField k))
    (hI : σ ∈ (endUnramifiedField k).fixingSubgroup) : unramifiedGalois σ = RingHom.id _ :=
  RingHom.ext fun x => Subtype.ext (hI x)

theorem strictRingGalois_of_mem_fixingSubgroup (σ : Gal(endGenericClosure k/endField k))
    (hI : σ ∈ (endUnramifiedField k).fixingSubgroup) : strictRingGalois σ = RingHom.id _ :=
  RingHom.ext fun x => Subtype.ext (Subtype.ext (hI x.1))

theorem strictResidueGalois_of_mem_fixingSubgroup (σ : Gal(endGenericClosure k/endField k))
    (hI : σ ∈ (endUnramifiedField k).fixingSubgroup) : strictResidueGalois σ = RingHom.id _ :=
  Ideal.Quotient.ringHom_ext ((strictResidueGalois_comp σ).trans
    (by rw [strictRingGalois_of_mem_fixingSubgroup σ hI]; rfl))

end Rings

section Schemes

variable {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  {f : X ⟶ Spec (.of A)}

theorem strictTraitGalois_mul (σ τ : Gal(endGenericClosure k/endField k)) :
    strictTraitGalois σ ≫ strictTraitGalois τ = strictTraitGalois (σ * τ) := by
  refine (Spec.map_comp _ _).symm.trans ?_
  rw [← CommRingCat.ofHom_comp, ← strictRingGalois_mul]

theorem strictTraitGalois_one : strictTraitGalois (1 : Gal(endGenericClosure k/endField k)) = 𝟙 _ := by
  rw [strictTraitGalois, strictRingGalois_one, CommRingCat.ofHom_id, Spec.map_id]

theorem strictTraitGalois_of_mem_fixingSubgroup (σ : Gal(endGenericClosure k/endField k))
    (hI : σ ∈ (endUnramifiedField k).fixingSubgroup) : strictTraitGalois σ = 𝟙 _ := by
  rw [strictTraitGalois, strictRingGalois_of_mem_fixingSubgroup σ hI, CommRingCat.ofHom_id,
    Spec.map_id]

theorem strictChartGalois_mul (σ τ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) (hτ : (strictRingGalois τ).comp ι = ι)
    (hστ : (strictRingGalois (σ * τ)).comp ι = ι) :
    strictChartGalois f σ hσ ≫ strictChartGalois f τ hτ = strictChartGalois f (σ * τ) hστ := by
  apply pullback.hom_ext
  · simp [strictChartGalois]
  · simp only [strictChartGalois, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
      pullback.map]
    rw [strictTraitGalois_mul]

theorem strictChartGalois_one (h1 : (strictRingGalois (1 : Gal(endGenericClosure k/endField k))).comp ι = ι) :
    strictChartGalois f 1 h1 = 𝟙 _ := by
  apply pullback.hom_ext
  · simp [strictChartGalois]
  · simp only [strictChartGalois, pullback.map, pullback.lift_snd, Category.id_comp]
    rw [strictTraitGalois_one]
    exact Category.comp_id _

theorem strictChartGalois_of_mem_fixingSubgroup (σ : Gal(endGenericClosure k/endField k))
    (hI : σ ∈ (endUnramifiedField k).fixingSubgroup) (hσ : (strictRingGalois σ).comp ι = ι) :
    strictChartGalois f σ hσ = 𝟙 _ := by
  apply pullback.hom_ext
  · simp [strictChartGalois]
  · simp only [strictChartGalois, pullback.map, pullback.lift_snd, Category.id_comp]
    rw [strictTraitGalois_of_mem_fixingSubgroup σ hI]
    exact Category.comp_id _

theorem specUnramifiedGalois_mul (σ τ : Gal(endGenericClosure k/endField k)) :
    Spec.map (CommRingCat.ofHom (unramifiedGalois σ)) ≫
        Spec.map (CommRingCat.ofHom (unramifiedGalois τ)) =
      Spec.map (CommRingCat.ofHom (unramifiedGalois (σ * τ))) := by
  refine (Spec.map_comp _ _).symm.trans ?_
  rw [← CommRingCat.ofHom_comp, ← unramifiedGalois_mul]

theorem specUnramifiedGalois_one :
    Spec.map (CommRingCat.ofHom (unramifiedGalois (1 : Gal(endGenericClosure k/endField k)))) =
      𝟙 _ := by
  rw [unramifiedGalois_one, CommRingCat.ofHom_id, Spec.map_id]

theorem specUnramifiedGalois_of_mem_fixingSubgroup (σ : Gal(endGenericClosure k/endField k))
    (hI : σ ∈ (endUnramifiedField k).fixingSubgroup) :
    Spec.map (CommRingCat.ofHom (unramifiedGalois σ)) = 𝟙 _ := by
  rw [unramifiedGalois_of_mem_fixingSubgroup σ hI, CommRingCat.ofHom_id, Spec.map_id]

theorem specStrictResidueGalois_mul (σ τ : Gal(endGenericClosure k/endField k)) :
    Spec.map (CommRingCat.ofHom
        (strictResidueGalois σ : strictResidueRing k →+* strictResidueRing k)) ≫
        Spec.map (CommRingCat.ofHom
          (strictResidueGalois τ : strictResidueRing k →+* strictResidueRing k)) =
      Spec.map (CommRingCat.ofHom
        (strictResidueGalois (σ * τ) : strictResidueRing k →+* strictResidueRing k)) := by
  refine (Spec.map_comp _ _).symm.trans ?_
  rw [← CommRingCat.ofHom_comp, ← strictResidueGalois_mul]

theorem specStrictResidueGalois_one :
    Spec.map (CommRingCat.ofHom (strictResidueGalois (1 : Gal(endGenericClosure k/endField k)) :
      strictResidueRing k →+* strictResidueRing k)) = 𝟙 _ := by
  rw [strictResidueGalois_one, CommRingCat.ofHom_id, Spec.map_id]

theorem specStrictResidueGalois_of_mem_fixingSubgroup (σ : Gal(endGenericClosure k/endField k))
    (hI : σ ∈ (endUnramifiedField k).fixingSubgroup) :
    Spec.map (CommRingCat.ofHom
      (strictResidueGalois σ : strictResidueRing k →+* strictResidueRing k)) = 𝟙 _ := by
  rw [strictResidueGalois_of_mem_fixingSubgroup σ hI, CommRingCat.ofHom_id, Spec.map_id]

theorem specGalois_mul (σ τ : Gal(endGenericClosure k/endField k)) :
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) =
      Spec.map (CommRingCat.ofHom (σ * τ).toRingHom) := by
  refine (Spec.map_comp _ _).symm.trans ?_
  rw [← CommRingCat.ofHom_comp]
  rfl

theorem specGalois_one :
    Spec.map (CommRingCat.ofHom (1 : Gal(endGenericClosure k/endField k)).toRingHom) = 𝟙 _ := by
  rw [← Spec.map_id]
  rfl

theorem strictChartGenericGalois_mul (σ τ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) (hτ : (strictRingGalois τ).comp ι = ι)
    (hστ : (strictRingGalois (σ * τ)).comp ι = ι) :
    strictChartGenericGalois f σ hσ ≫ strictChartGenericGalois f τ hτ =
      strictChartGenericGalois f (σ * τ) hστ := by
  apply pullback.hom_ext
  · simp only [strictChartGenericGalois, pullback.map, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc]
    rw [strictChartGalois_mul]
  · simp only [strictChartGenericGalois, pullback.map, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc]
    rw [specUnramifiedGalois_mul]

theorem strictChartGenericGalois_one
    (h1 : (strictRingGalois (1 : Gal(endGenericClosure k/endField k))).comp ι = ι) :
    strictChartGenericGalois f 1 h1 = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [strictChartGenericGalois, pullback.map, pullback.lift_fst, Category.id_comp]
    rw [strictChartGalois_one]
    exact Category.comp_id _
  · simp only [strictChartGenericGalois, pullback.map, pullback.lift_snd, Category.id_comp]
    rw [specUnramifiedGalois_one]
    exact Category.comp_id _

theorem strictChartGenericGalois_of_mem_fixingSubgroup (σ : Gal(endGenericClosure k/endField k))
    (hI : σ ∈ (endUnramifiedField k).fixingSubgroup) (hσ : (strictRingGalois σ).comp ι = ι) :
    strictChartGenericGalois f σ hσ = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [strictChartGenericGalois, pullback.map, pullback.lift_fst, Category.id_comp]
    rw [strictChartGalois_of_mem_fixingSubgroup σ hI]
    exact Category.comp_id _
  · simp only [strictChartGenericGalois, pullback.map, pullback.lift_snd, Category.id_comp]
    rw [specUnramifiedGalois_of_mem_fixingSubgroup σ hI]
    exact Category.comp_id _

theorem strictChartSpecialGalois_mul (σ τ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) (hτ : (strictRingGalois τ).comp ι = ι)
    (hστ : (strictRingGalois (σ * τ)).comp ι = ι) :
    strictChartSpecialGalois f σ hσ ≫ strictChartSpecialGalois f τ hτ =
      strictChartSpecialGalois f (σ * τ) hστ := by
  apply pullback.hom_ext
  · simp only [strictChartSpecialGalois, pullback.map, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc]
    rw [strictChartGalois_mul]
  · simp only [strictChartSpecialGalois, pullback.map, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc]
    rw [specStrictResidueGalois_mul]

theorem strictChartSpecialGalois_one
    (h1 : (strictRingGalois (1 : Gal(endGenericClosure k/endField k))).comp ι = ι) :
    strictChartSpecialGalois f 1 h1 = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [strictChartSpecialGalois, pullback.map, pullback.lift_fst, Category.id_comp]
    rw [strictChartGalois_one]
    exact Category.comp_id _
  · simp only [strictChartSpecialGalois, pullback.map, pullback.lift_snd, Category.id_comp]
    rw [specStrictResidueGalois_one]
    exact Category.comp_id _

theorem strictChartSpecialGalois_of_mem_fixingSubgroup (σ : Gal(endGenericClosure k/endField k))
    (hI : σ ∈ (endUnramifiedField k).fixingSubgroup) (hσ : (strictRingGalois σ).comp ι = ι) :
    strictChartSpecialGalois f σ hσ = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [strictChartSpecialGalois, pullback.map, pullback.lift_fst, Category.id_comp]
    rw [strictChartGalois_of_mem_fixingSubgroup σ hI]
    exact Category.comp_id _
  · simp only [strictChartSpecialGalois, pullback.map, pullback.lift_snd, Category.id_comp]
    rw [specStrictResidueGalois_of_mem_fixingSubgroup σ hI]
    exact Category.comp_id _

theorem traitNearbyGenericGalois_mul (σ τ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) (hτ : (strictRingGalois τ).comp ι = ι)
    (hστ : (strictRingGalois (σ * τ)).comp ι = ι) :
    traitNearbyGenericGalois f σ hσ ≫ traitNearbyGenericGalois f τ hτ =
      traitNearbyGenericGalois f (σ * τ) hστ := by
  apply pullback.hom_ext
  · simp only [traitNearbyGenericGalois, pullback.map, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc]
    rw [strictChartGenericGalois_mul]
  · simp only [traitNearbyGenericGalois, pullback.map, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc]
    rw [specGalois_mul]

theorem traitNearbyGenericGalois_one
    (h1 : (strictRingGalois (1 : Gal(endGenericClosure k/endField k))).comp ι = ι) :
    traitNearbyGenericGalois f 1 h1 = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [traitNearbyGenericGalois, pullback.map, pullback.lift_fst, Category.id_comp]
    rw [strictChartGenericGalois_one]
    exact Category.comp_id _
  · simp only [traitNearbyGenericGalois, pullback.map, pullback.lift_snd, Category.id_comp]
    rw [specGalois_one]
    exact Category.comp_id _

theorem traitNearbyGenericGalois_eq_pullbackAction (σ : Gal(endGenericClosure k/endField k))
    (hI : σ ∈ (endUnramifiedField k).fixingSubgroup) (hσ : (strictRingGalois σ).comp ι = ι) :
    traitNearbyGenericGalois f σ hσ =
      ProEtale.pullbackAction (strictChartGenericPoint ι f) _
        (specGaloisAction_comp (F := endUnramifiedField k) (L := endGenericClosure k))
        (inertiaGalois σ hI) := by
  apply pullback.hom_ext
  · rw [ProEtale.pullbackAction_fst]
    simp only [traitNearbyGenericGalois, pullback.map, pullback.lift_fst]
    rw [strictChartGenericGalois_of_mem_fixingSubgroup σ hI]
    exact Category.comp_id _
  · rw [ProEtale.pullbackAction_snd]
    simp only [traitNearbyGenericGalois, pullback.map, pullback.lift_snd]
    rfl

end Schemes

end Langlands.Henniart.Laumon
