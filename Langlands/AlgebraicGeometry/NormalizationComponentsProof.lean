import Langlands.AlgebraicGeometry.SimultaneousNormalizationInvariants
import Langlands.AlgebraicGeometry.SectionComponentOpennessProof
import Langlands.AlgebraicGeometry.SmoothGeometricallyReducedProof
import Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof
import Langlands.AlgebraicGeometry.SmoothEtaleSourceDescentProof
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.ConnectedFibres
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Langlands.AlgebraicGeometry
namespace SmoothStein

variable {X Z S : Scheme.{u}}

/-- An integral morphism to a subsingleton affine base has totally disconnected source. -/
private theorem disconnected (e : Z ⟶ S) [IsIntegralHom e] [IsAffine S] [Subsingleton S] :
    TotallyDisconnectedSpace Z := by
  have : IsAffine Z := isAffine_of_isAffineHom e
  have : Subsingleton (PrimeSpectrum Γ(S, ⊤)) :=
    S.isoSpec.inv.homeomorph.injective.subsingleton
  have hm (x : PrimeSpectrum Γ(Z, ⊤)) : x.asIdeal.IsMaximal := by
    have h : e.appTop.hom.IsIntegral := e.isIntegral_app ⊤ (isAffineOpen_top S)
    refine @Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ _ _ _ e.appTop.hom h x.asIdeal x.isPrime ?_
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal
      (PrimeSpectrum.comap e.appTop.hom x)).mp isClosed_singleton
  have hc (r : Γ(Z, ⊤)) : IsClopen (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum Γ(Z, ⊤))) := by
    refine ⟨PrimeSpectrum.isClosed_of_stableUnderSpecialization_of_isConstructible ?_
      PrimeSpectrum.isConstructible_basicOpen, (PrimeSpectrum.basicOpen r).isOpen⟩
    intro x y h hx
    have hxy : x = y := PrimeSpectrum.ext ((hm x).eq_of_le y.isPrime.ne_top
      ((PrimeSpectrum.le_iff_specializes x y).mpr h))
    rwa [← hxy]
  have : TotallyDisconnectedSpace (PrimeSpectrum Γ(Z, ⊤)) := by
    refine ⟨fun s _ hs x hx y hy => ?_⟩
    have aux (x y : PrimeSpectrum Γ(Z, ⊤)) (hx : x ∈ s) (hy : y ∈ s) : x ≤ y := by
      intro r hr
      by_contra h
      exact (hs.subset_isClopen (hc r) ⟨y, hy, h⟩ hx) hr
    exact le_antisymm (aux x y hx hy) (aux y x hy hx)
  have : TotallyDisconnectedSpace (Spec Γ(Z, ⊤)) :=
    inferInstanceAs (TotallyDisconnectedSpace (PrimeSpectrum Γ(Z, ⊤)))
  exact Z.isoSpec.hom.homeomorph.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

private theorem totallyDisconnectedFibres (e : Z ⟶ S) [IsIntegralHom e] (s : S) :
    IsTotallyDisconnected (e ⁻¹' {s}) := by
  rw [← e.range_fiberι, (e.fiberι s).isEmbedding.isTotallyDisconnected_range]
  have h := disconnected (pullback.snd e (S.fromSpecResidueField s))
  exact h

/-- The connected components of a fibre are the fibres of the first factor. -/
private theorem component (p : X ⟶ S) (g : X ⟶ Z) (e : Z ⟶ S) (w : g ≫ e = p)
    [GeometricallyConnected g] [IsIntegralHom e] (s : S) (x : p.fiber s) :
    p.fiberι s '' connectedComponent x = g ⁻¹' {g (p.fiberι s x)} := by
  have hw (a : X) : e (g a) = p a := by rw [← Scheme.Hom.comp_apply, w]
  refine Set.Subset.antisymm ?_ ?_
  · have h := totallyDisconnectedFibres e s ((p.fiberι s ≫ g) '' connectedComponent x)
      (by rintro _ ⟨a, _, rfl⟩; exact (hw _).trans (SectionComponent.structure_fiberι p s a))
      (isPreconnected_connectedComponent.image _ (p.fiberι s ≫ g).continuous.continuousOn)
    rintro _ ⟨a, ha, rfl⟩
    exact h ⟨a, ha, rfl⟩ ⟨x, mem_connectedComponent, rfl⟩
  · let F := g ⁻¹' {g (p.fiberι s x)}
    have hs : F ⊆ Set.range (p.fiberι s) := by
      rw [p.range_fiberι]
      intro a ha
      change g a = _ at ha
      change p a = s
      rw [← hw, ha, hw, SectionComponent.structure_fiberι]
    have hF : _root_.IsPreconnected (p.fiberι s ⁻¹' F) := by
      rw [← (p.fiberι s).isEmbedding.isInducing.isPreconnected_image,
        Set.image_preimage_eq_of_subset hs]
      exact (g.isConnected_preimage_singleton _).isPreconnected
    rw [show g ⁻¹' {g (p.fiberι s x)} = p.fiberι s '' (p.fiberι s ⁻¹' F) from
      (Set.image_preimage_eq_of_subset hs).symm]
    exact Set.image_mono (hF.subset_connectedComponent (x := x) rfl)

/-- The image of a section of the integral part lifted to the smooth family is open. -/
private theorem openSection (p : X ⟶ S) (g : X ⟶ Z) (e : Z ⟶ S) (w : g ≫ e = p)
    [IsProper p] [Smooth p] [IsProper g] [GeometricallyConnected g] [IsIntegralHom e]
    (a : S ⟶ X) (ha : a ≫ p = 𝟙 S) : IsOpen (Set.range (a ≫ g)) := by
  rw [← (g.isClosedMap.isQuotientMap g.continuous g.surjective).isCoinducing.isOpen_preimage]
  have he : g ⁻¹' Set.range (a ≫ g) = SectionComponent.componentSet p a ha := by
    ext x
    constructor
    · rintro ⟨s, hs⟩
      have h := component p g e w s (SectionComponent.fiberPoint p a ha s)
      rw [SectionComponent.fiberι_fiberPoint] at h
      obtain ⟨z, hz, hz'⟩ := h.ge (show x ∈ g ⁻¹' {g (a s)} from hs.symm)
      exact ⟨s, z, hz, hz'⟩
    · rintro ⟨s, z, hz, rfl⟩
      have h := component p g e w s (SectionComponent.fiberPoint p a ha s)
      rw [SectionComponent.fiberι_fiberPoint] at h
      exact ⟨s, (show g (p.fiberι s z) = g (a s) from h.le ⟨z, hz, rfl⟩).symm⟩
  rw [he]
  exact SectionComponent.flatFinitePresentationOpenness X S p a ha inferInstance inferInstance
    inferInstance inferInstance (smoothGeometricallyReduced _ _ p inferInstance)

/-- Pulling back along a surjective section supplies a surjection on every field fibre. -/
private theorem connectedOfSection (g : X ⟶ Z) (e : Z ⟶ S) [GeometricallyConnected g]
    (a : S ⟶ Z) (ha : a ≫ e = 𝟙 S) [Surjective a] : GeometricallyConnected (g ≫ e) := by
  have w : pullback.fst g a ≫ g ≫ e = pullback.snd g a := by
    rw [pullback.condition_assoc, ha, Category.comp_id]
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ s => ?_⟩
  have : ConnectedSpace ↥(pullback (pullback.snd g a) s) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
  let j := pullback.map (pullback.snd g a) s (g ≫ e) s (pullback.fst g a) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, w]) (by simp)
  have : Surjective j := MorphismProperty.pullbackMap (P := @Surjective)
    (inferInstance : Surjective (pullback.fst g a)) (inferInstance : Surjective (𝟙 _))
    w.symm (Category.id_comp s).symm
  exact j.surjective.connectedSpace j.continuous

/-- If the section covers the integral part, global functions identify it with the base. -/
private theorem isoOfSection (g : X ⟶ Z) (e : Z ⟶ S) [IsAffineHom e]
    [GeometricallyConnected g] [IsIso g.c] [Smooth (g ≫ e)] [IsProper (g ≫ e)]
    (a : S ⟶ Z) (ha : a ≫ e = 𝟙 S) [Surjective a] : IsIso e := by
  have hconn := connectedOfSection g e a ha
  change MorphismProperty.isomorphisms Scheme.{u} e
  apply (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme.{u})
    (f := e) _ (iSup_affineOpens_eq_top S)).mpr
  intro V
  apply (isIso_morphismRestrict_iff_isIso_app e V.2).mpr
  have h := smoothProperConnectedGlobalFunctions _ _ (g ≫ e) inferInstance inferInstance hconn V.1
  rw [Scheme.Hom.comp_app] at h
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (e.app V.1) (g.app (e ⁻¹ᵁ V.1)) inferInstance h

/-- A section which lifts through the connected part picks out an open subscheme. -/
private theorem sectionImmersion (p : X ⟶ S) (g : X ⟶ Z) (e : Z ⟶ S) (w : g ≫ e = p)
    [IsProper p] [Smooth p] [IsProper g] [GeometricallyConnected g] [IsIntegralHom e]
    [IsIso g.c] (a : S ⟶ X) (ha : a ≫ p = 𝟙 S) : IsOpenImmersion (a ≫ g) := by
  have hsec : (a ≫ g) ≫ e = 𝟙 S := by rw [Category.assoc, w, ha]
  have : IsClosedImmersion ((a ≫ g) ≫ e) := by rw [hsec]; infer_instance
  have : IsClosedImmersion (a ≫ g) := IsClosedImmersion.of_comp _ e
  let D : Z.Opens := ⟨Set.range (a ≫ g), openSection p g e w a ha⟩
  have hD : IsClosed (D : Set Z) := (a ≫ g).isClosedEmbedding.isClosed_range
  have : IsClosedImmersion D.ι := IsClosedImmersion.of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]; exact hD)
  have : IsClosedImmersion (g ⁻¹ᵁ D).ι := IsClosedImmersion.of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]; exact hD.preimage g.continuous)
  let b := IsOpenImmersion.lift D.ι (a ≫ g) (by rw [Scheme.Opens.range_ι]; exact Set.Subset.rfl)
  have hb : b ≫ D.ι = a ≫ g := IsOpenImmersion.lift_fac _ _ _
  have : Surjective b := by
    constructor
    intro z
    obtain ⟨s, hs⟩ := z.property
    refine ⟨s, D.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hb]
    exact hs
  have hbe : b ≫ D.ι ≫ e = 𝟙 S := by rw [← Category.assoc, hb, hsec]
  have hrest : (g ∣_ D) ≫ D.ι ≫ e = (g ⁻¹ᵁ D).ι ≫ p := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, w]
  have : Smooth ((g ∣_ D) ≫ D.ι ≫ e) := by rw [hrest]; infer_instance
  have : IsProper ((g ∣_ D) ≫ D.ι ≫ e) := by rw [hrest]; infer_instance
  have : IsIso (g ∣_ D).c := Stacks.AlgebraicGeometry.isIso_c_of_isPullback_of_flat
    (isPullback_morphismRestrict g D).flip inferInstance
  have : IsIso (D.ι ≫ e) := isoOfSection (g ∣_ D) (D.ι ≫ e) b hbe
  have : IsIso (b ≫ D.ι ≫ e) := by rw [hbe]; infer_instance
  have : IsIso b := IsIso.of_isIso_comp_right b (D.ι ≫ e)
  rw [← hb]
  infer_instance

/-- The graph of the first factor lifts to the diagonal after base change to the total space. -/
private theorem graphImmersion (g : X ⟶ Z) (e : Z ⟶ S) [IsProper (g ≫ e)] [Smooth (g ≫ e)]
    [IsProper g] [GeometricallyConnected g] [IsIntegralHom e] [IsIso g.c] :
    IsOpenImmersion (pullback.lift (𝟙 X) g (show 𝟙 X ≫ (g ≫ e) = g ≫ e by simp)) := by
  let p := g ≫ e
  let k := pullback.map p p p e (𝟙 X) g (𝟙 S) (by simp) (by simp [p])
  have hfst : k ≫ pullback.fst p e = pullback.fst p p := by simp [k]
  have hsnd : k ≫ pullback.snd p e = pullback.snd p p ≫ g := by simp [k]
  have hk : IsPullback (pullback.snd p p) k g (pullback.snd p e) := by
    have h : IsPullback (pullback.snd p p) (k ≫ pullback.fst p e) (g ≫ e) p := by
      rw [hfst]
      exact (IsPullback.of_hasPullback p p).flip
    exact h.of_bot hsnd.symm (IsPullback.of_hasPullback p e).flip
  have : IsProper p := by unfold p; infer_instance
  have : Smooth p := by unfold p; infer_instance
  have : IsProper k := MorphismProperty.of_isPullback hk ‹IsProper g›
  have : GeometricallyConnected k := MorphismProperty.of_isPullback hk
    ‹GeometricallyConnected g›
  have : IsIso k.c := Stacks.AlgebraicGeometry.isIso_c_of_isPullback_of_flat hk inferInstance
  have heq : pullback.lift (𝟙 X) g (show 𝟙 X ≫ p = g ≫ e by simp [p]) =
      pullback.diagonal p ≫ k := by
    apply pullback.hom_ext <;> simp [hfst, hsnd]
  rw [heq]
  exact sectionImmersion (pullback.fst p p) k (pullback.fst p e) hfst
    (pullback.diagonal p) (by simp)

set_option backward.isDefEq.respectTransparency.types false in
/-- The integral map in a Stein factorization of a proper smooth morphism is finite étale. -/
private theorem finiteEtale (g : X ⟶ Z) (e : Z ⟶ S) [IsProper (g ≫ e)] [Smooth (g ≫ e)]
    [IsProper g] [GeometricallyConnected g] [IsIntegralHom e] [IsIso g.c] :
    IsFinite e ∧ Etale e := by
  let d : X ⟶ pullback (g ≫ e) e := pullback.lift (𝟙 X) g (by simp)
  have hd : IsOpenImmersion d := graphImmersion g e
  have : Smooth g := by
    have h : d ≫ pullback.snd (g ≫ e) e = g := pullback.lift_snd ..
    exact h ▸ (inferInstance : Smooth (d ≫ pullback.snd (g ≫ e) e))
  have : Smooth e := smooth_of_smooth_of_surjective_of_smooth_comp g e
  have : IsOpenImmersion (pullback.diagonal e) := by
    refine MorphismProperty.of_isPullback_of_descendsAlong
      (P := @IsOpenImmersion) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (pullback_lift_diagonal_isPullback g e).flip ?_ hd
    exact MorphismProperty.pullbackMap (P := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ rfl (Category.id_comp e).symm
  exact ⟨(IsFinite.iff_isIntegralHom_and_locallyOfFiniteType e).mpr ⟨‹_›, inferInstance⟩,
    Etale.of_formallyUnramified_of_flat e⟩

/-- The integral factor has totally disconnected fibres, and the first factor has
connected fibres even after base change. -/
private theorem onFibre (p : X ⟶ S) (g : X ⟶ Z) (e : Z ⟶ S) (w : g ≫ e = p)
    [GeometricallyConnected g] [IsIntegralHom e] {Ω : Type u} [Field Ω]
    (s : Spec (CommRingCat.of Ω) ⟶ S) :
    let k := pullback.map p s e s g (𝟙 _) (𝟙 _) (by simp [w]) (by simp)
    Function.Surjective k ∧ ∀ x y : ↥(pullback p s),
      k x = k y ↔ connectedComponent x = connectedComponent y := by
  intro k
  have hk : IsPullback (pullback.fst p s) k g (pullback.fst e s) := by
    have h : IsPullback (pullback.fst p s) (k ≫ pullback.snd e s) (g ≫ e) s := by
      rw [w, show k ≫ pullback.snd e s = pullback.snd p s by simp [k]]
      exact IsPullback.of_hasPullback p s
    exact h.of_bot (by simp [k]) (IsPullback.of_hasPullback e s)
  have : GeometricallyConnected k := MorphismProperty.of_isPullback hk ‹GeometricallyConnected g›
  have := disconnected (pullback.snd e s)
  refine ⟨k.surjective, fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact connectedComponent_eq
      ((k.isConnected_preimage_singleton (k x)).subset_connectedComponent rfl h.symm)
  · have hy : y ∈ connectedComponent x := by rw [h]; exact mem_connectedComponent
    have hi := (isPreconnected_connectedComponent (x := x)).image k k.continuous.continuousOn
    exact hi.subsingleton ⟨x, mem_connectedComponent, rfl⟩ ⟨y, hy, rfl⟩

end SmoothStein

open Stacks.SteinFactorization

/-- For a proper smooth map, the integral part of its Stein factorization is finite étale. -/
theorem finiteEtale_fromNormalization_of_smooth {X S : Scheme.{u}} (p : X ⟶ S)
    [IsProper p] [Smooth p] : IsFinite p.fromNormalization ∧ Etale p.fromNormalization := by
  have := isProper_toNormalization p
  have := geometricallyConnected_toNormalization_of_isProper p
  have := isIso_c_toNormalization_of_isProper p
  have : IsProper (p.toNormalization ≫ p.fromNormalization) := by
    rw [p.toNormalization_fromNormalization]; infer_instance
  have : Smooth (p.toNormalization ≫ p.fromNormalization) := by
    rw [p.toNormalization_fromNormalization]; infer_instance
  exact SmoothStein.finiteEtale p.toNormalization p.fromNormalization

/-- Ngô, Proposition 5.1.2 (2), via the Stein factor of the normalized family. -/
theorem normalizationComponents : NormalizationComponentsStatement.{u} := by
  intro S Y Z y ξ _ h
  let p := ξ ≫ y
  have : IsProper p := h.2.2.1
  have : Smooth p := h.2.2.2.1
  have := geometricallyConnected_toNormalization_of_isProper p
  obtain ⟨hf, he⟩ := finiteEtale_fromNormalization_of_smooth p
  refine ⟨p.normalization, p.fromNormalization, p.toNormalization,
    p.toNormalization_fromNormalization, hf, he, fun Ω _ _ s => ?_⟩
  exact SmoothStein.onFibre p p.toNormalization p.fromNormalization
    p.toNormalization_fromNormalization s

end Langlands.AlgebraicGeometry
