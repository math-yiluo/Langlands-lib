import Langlands.Stabilization.Descent.AdelicDensity

/-! # Openness on the finite adeles and surjectivity modulo a global subgroup -/

namespace Langlands.Stabilization.Descent

open Filter Set RestrictedProduct
open scoped RestrictedProduct

universe u v

section FinitePlaces

variable {ι : Type u} {G H : ι → Type v} [∀ i, Group (G i)] [∀ i, CommGroup (H i)]
  (K : ∀ i, Subgroup (G i)) (L : ∀ i, Subgroup (H i)) (φ : ∀ i, G i →* H i)
  (h : ∀ᶠ i in cofinite, φ i '' (K i : Set (G i)) = (L i : Set (H i)))

private theorem finite_surjective (hs : ∀ i, Function.Surjective (φ i)) :
    Function.Surjective (finitePlaceMap K L φ h) := by
  intro y
  have lift (i : ι) : ∃ x : G i, φ i x = y i ∧ (y i ∈ φ i '' (K i : Set (G i)) → x ∈ K i) := by
    by_cases hi : y i ∈ φ i '' (K i : Set (G i))
    · obtain ⟨x, hx, he⟩ := hi
      exact ⟨x, he, fun _ => hx⟩
    · obtain ⟨x, hx⟩ := hs i (y i)
      exact ⟨x, hx, fun hy => (hi hy).elim⟩
  choose x hx using lift
  have hmem : ∀ᶠ i in cofinite, x i ∈ K i := by
    filter_upwards [h, y.eventually] with i hi hy
    exact (hx i).2 (hi.symm ▸ hy)
  refine ⟨⟨x, hmem⟩, ?_⟩
  ext i
  exact (hx i).1

variable [∀ i, TopologicalSpace (G i)] [∀ i, TopologicalSpace (H i)]

private theorem finite_open (hK : ∀ᶠ i in cofinite, IsOpen (K i : Set (G i)))
    (ho : ∀ i, IsOpenMap (φ i)) : IsOpenMap (finitePlaceMap K L φ h) := by
  classical
  intro W hW
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x, hx, rfl⟩
  let U (i : ι) : Set (G i) :=
    if IsOpen (K i : Set (G i)) ∧ x i ∈ K i then K i else univ
  have hU (i : ι) : IsOpen (U i) := by
    unfold U
    split
    · exact ‹IsOpen _ ∧ _›.1
    · exact isOpen_univ
  have hUx (i : ι) : x i ∈ U i := by
    unfold U
    split
    · exact ‹_ ∧ _›.2
    · exact mem_univ _
  have hUK : ∀ᶠ i in cofinite, U i = (K i : Set (G i)) := by
    filter_upwards [hK, x.eventually] with i hki hxi
    exact ite_eq_left ⟨hki, hxi⟩
  let V (i : ι) : Set (H i) := φ i '' U i
  have hVL : ∀ᶠ i in cofinite, V i = (L i : Set (H i)) := by
    filter_upwards [hUK, h] with i hui hi
    exact (congrArg (fun s => φ i '' s) hui).trans hi
  let eU := coordinateBoxHomeomorph U (hUK.mono fun _ hi => hi.le)
  let eV := coordinateBoxHomeomorph V (hVL.mono fun _ hi => hi.le)
  let f : ∀ i, U i → V i := fun i => (mapsTo_image (φ i) (U i)).restrict
  have hf : IsOpenMap (Pi.map f) := by
    refine IsOpenMap.piMap (fun i => (ho i).mapsToRestrict (hU i) _) (.of_forall ?_)
    rintro i ⟨_, y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  have hV : IsOpen (coordinateBox (A := fun i => (L i : Set (H i))) V) :=
    isOpen_coordinateBox V (fun i => ho i _ (hU i)) (hVL.mono fun _ hi => hi.ge)
  let u := Subtype.val ∘ eU
  have hu : Continuous u := continuous_subtype_val.comp eU.continuous
  have hfu : IsOpenMap (finitePlaceMap K L φ h ∘ u) :=
    hV.isOpenMap_subtype_val.comp (eV.isOpenMap.comp hf)
  refine ⟨(finitePlaceMap K L φ h ∘ u) '' (u ⁻¹' W), ?_, hfu _ (hW.preimage hu), ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨u z, hz, rfl⟩
  · exact ⟨fun i => ⟨x i, hUx i⟩, hx, rfl⟩

end FinitePlaces

private theorem quotient_surjective {G H X Y : Type*} [Group G] [CommGroup H] [Group X]
    [CommGroup Y] [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup H]
    (a : G →* H) (b : X →* Y) (Δ : Subgroup (H × Y)) (ha : IsOpenMap a)
    (hb : Function.Surjective b)
    (hd : DenseRange (fun d : Δ => d.val.1)) :
    Function.Surjective ((QuotientGroup.mk' Δ).comp (a.prodMap b)) := by
  intro z
  induction z using QuotientGroup.induction_on with
  | _ y =>
    have hopen : IsOpen {t : H | y.1 * t ∈ range a} :=
      ha.isOpen_range.preimage (continuous_const.mul continuous_id)
    obtain ⟨d, x, hx⟩ := hd.exists_mem_open hopen ⟨y.1⁻¹, 1, by rw [map_one, mul_inv_cancel]⟩
    obtain ⟨w, hw⟩ := hb (y.2 * d.val.2)
    refine ⟨(x, w), ?_⟩
    have he : a.prodMap b (x, w) = y * d.val := Prod.ext hx hw
    rw [MonoidHom.comp_apply, he, map_mul, QuotientGroup.mk'_apply Δ d.val,
      (QuotientGroup.eq_one_iff _).mpr d.property, mul_one]
    rfl

/-- Continuous open surjections on finite places and on the adelic quotient. -/
theorem adelicDensity : AdelicDensityStatement.{u,v} := by
  intro ι G H _ _ _ _ _ _ K L φ h Garch Harch _ _ _ _ _ _ a Δ hK hc ho hs hac hao hd
  have hL : ∀ᶠ i in cofinite, IsOpen (L i : Set (H i)) := by
    filter_upwards [hK, h] with i hki hi
    rw [← hi]
    exact ho i _ hki
  let _ := RestrictedProduct.isTopologicalGroup_of_eventually_open L hL
  have hfin : IsOpenQuotientMap (finitePlaceMap K L φ h) := by
    refine ⟨finite_surjective K L φ h hs, ?_, finite_open K L φ h hK ho⟩
    unfold finitePlaceMap
    exact RestrictedProduct.mapAlong_continuous G H id tendsto_id (fun i => φ i)
      (h.mono fun i hi _ hx => hi ▸ mem_image_of_mem (φ i) hx) hc
  exact ⟨hfin, quotient_surjective a _ Δ hao hfin.surjective hd,
    QuotientGroup.continuous_mk.comp (hac.prodMap hfin.continuous),
    QuotientGroup.isOpenMap_coe.comp (hao.prodMap hfin.isOpenMap)⟩

end Langlands.Stabilization.Descent
