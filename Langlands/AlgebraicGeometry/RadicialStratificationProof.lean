import Langlands.AlgebraicGeometry.RadicialStratification
import Langlands.AlgebraicGeometry.Morphisms.GenericFiniteness
import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_isIntegral_subscheme_vanishingIdeal
import Langlands.Topology.FrontierStratificationProof

/-!
# Stratification of a morphism bijective on geometric points

The geometric point tests apply to the morphism and its diagonal. Injectivity
then gives separatedness, so generic finiteness applies on each reduced
irreducible closed subscheme of the target.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Langlands.AlgebraicGeometry

namespace RadicialStratification

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Test surjectivity at an algebraic closure of each residue field. -/
private lemma surjective_of_geometric_lifts
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K],
      Function.Surjective (fun x : Spec (CommRingCat.of K) ⟶ X => x ≫ f)) :
    Surjective f := by
  constructor
  intro y
  let K := AlgebraicClosure (Y.residueField y)
  let i : Y.residueField y ⟶ CommRingCat.of K :=
    CommRingCat.ofHom (algebraMap (Y.residueField y) K)
  obtain ⟨x, hx⟩ := h K (Spec.map i ≫ Y.fromSpecResidueField y)
  let s : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  refine ⟨x s, ?_⟩
  change x ≫ f = _ at hx
  rw [← Scheme.Hom.comp_apply, hx, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]

/-- Geometric injectivity gives lifts along the diagonal. -/
private lemma radicial_of_geometric_bijection (h : BijectiveOnGeometricPoints f) :
    UniversallyInjective f := by
  apply (UniversallyInjective.iff_diagonal f).mpr
  apply surjective_of_geometric_lifts
  intro K _ _ z
  have e : z ≫ pullback.fst f f = z ≫ pullback.snd f f :=
    (h K).injective (by simp only [Category.assoc, pullback.condition])
  refine ⟨z ≫ pullback.fst f f, ?_⟩
  apply pullback.hom_ext
  · simp
  · simpa using e

set_option backward.isDefEq.respectTransparency.types false in
/-- Identify the iterated restriction with the pullback along the composite. -/
private lemma finite_on_open {T : Scheme.{u}} (i : T ⟶ Y) (W : T.Opens)
    (h : IsFinite ((pullback.snd f i) ∣_ W)) :
    IsFinite (pullback.snd f (W.ι ≫ i)) := by
  have sq := (isPullback_morphismRestrict (pullback.snd f i) W).flip.paste_horiz
    (IsPullback.of_hasPullback f i)
  apply (MorphismProperty.cancel_left_of_respectsIso
    @_root_.AlgebraicGeometry.IsFinite sq.isoPullback.hom _).mp
  rw [sq.isoPullback_hom_snd]
  exact h

variable [LocallyOfFiniteType f] [QuasiCompact f] [UniversallyInjective f]

set_option backward.isDefEq.respectTransparency.types false in
/-- On a nonempty base change, find a nonempty open chart of finiteness. -/
private lemma exists_finite_chart {T : Scheme.{u}} [Nonempty T] (i : T ⟶ Y) :
    ∃ (B : Scheme.{u}) (j : B ⟶ T), IsOpenImmersion j ∧ Nonempty B ∧
      IsFinite (pullback.snd f (j ≫ i)) := by
  obtain ⟨t⟩ := (inferInstance : Nonempty T)
  obtain ⟨R, a, ha, ⟨x, _⟩, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show t ∈ (⊤ : T.Opens) from trivial)
  let g := pullback.snd f (a ≫ i)
  have : UniversallyInjective g :=
    MorphismProperty.pullback_snd _ _ ‹UniversallyInjective f›
  have : IsSeparated g := isSeparated_of_injective g g.injective
  obtain ⟨p, hp, _⟩ := Ideal.exists_minimalPrimes_le (J := x.asIdeal) bot_le
  obtain ⟨r, hr, hfin⟩ :=
    GenericFiniteness.exists_not_mem_isFinite_morphismRestrict_basicOpen_of_mem_minimalPrimes
      g p hp
  let W : (Spec R).Opens := PrimeSpectrum.basicOpen r
  refine ⟨W.toScheme, W.ι ≫ a, inferInstance, ⟨⟨⟨p, hp.1.1⟩, hr⟩⟩, ?_⟩
  rw [Category.assoc]
  exact finite_on_open f (a ≫ i) W hfin

set_option backward.isDefEq.respectTransparency.types false in
/-- The finite chart on each reduced irreducible closed subscheme gives
integral locally closed pieces, including all further nonempty open cuts. -/
private lemma generic_pieces :
    Langlands.Topology.HoldsOnGenericPieces (fun S : Set Y =>
      ∃ (B : Scheme.{u}) (k : B ⟶ Y), IsIntegral B ∧ IsImmersion k ∧
        Set.range k = S ∧ IsFinite (pullback.snd f k)) := by
  intro Z hZ hZir
  let C : TopologicalSpace.Closeds Y := ⟨Z, hZ⟩
  let I := Scheme.IdealSheafData.vanishingIdeal C
  let i := I.subschemeι
  have : IsIntegral I.subscheme := Scheme.isIntegral_subscheme_vanishingIdeal C hZir
  have hi : Set.range i = Z := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact Scheme.IdealSheafData.coe_support_vanishingIdeal C
  obtain ⟨B, j, hj, hB, hfin⟩ := exists_finite_chart f i
  have : IsIntegral B := isIntegral_of_isOpenImmersion j
  obtain ⟨U, hU, hji⟩ := i.isEmbedding.isInducing.image_eq_isOpen_inter_range
    j.isOpenEmbedding.isOpen_range
  let k := j ≫ i
  have hk : Set.range k = Z ∩ U := by
    change Set.range (i ∘ j) = _
    rw [Set.range_comp, hji, hi, Set.inter_comm]
  refine ⟨U, hU, hk ▸ Set.range_nonempty k, ?_⟩
  intro V hV hVU hne
  let W := k ⁻¹ᵁ (⟨V, hV⟩ : Y.Opens)
  have hW : Set.range (W.ι ≫ k) = Z ∩ V := by
    change Set.range (k ∘ W.ι) = _
    rw [Set.range_comp, Scheme.Opens.range_ι]
    change k '' (k ⁻¹' V) = _
    rw [Set.image_preimage_eq_inter_range, hk, Set.inter_left_comm,
      Set.inter_eq_self_of_subset_left hVU]
  have : Nonempty W.toScheme := Set.range_nonempty_iff_nonempty.mp (hW.symm ▸ hne)
  exact ⟨W.toScheme, W.ι ≫ k, isIntegral_of_isOpenImmersion W.ι, inferInstance, hW,
    finite_on_open f k W (IsZariskiLocalAtTarget.restrict hfin W)⟩

end RadicialStratification

set_option backward.isDefEq.respectTransparency.types false in
open RadicialStratification in
/-- A finite type morphism bijective on geometric points is finite radicial
and surjective on the pieces of a finite frontier stratification. -/
theorem radicialStratification : RadicialStratificationStatement.{u} := by
  intro X Y f _ _ _ h
  have hs : Surjective f := surjective_of_geometric_lifts f fun K _ _ => (h K).surjective
  have hu : UniversallyInjective f := radicial_of_geometric_bijection f h
  refine ⟨hs, hu, LocallyQuasiFinite.of_injective f.injective, ?_⟩
  obtain ⟨S, hS⟩ :=
    (Langlands.Topology.frontierStratification.{u, u}).1 Y _ (generic_pieces f)
  choose B k hB hk hr hfin using hS
  exact ⟨{
    strata := S
    piece := B
    inclusion := k
    integral := hB
    immersion := hk
    range_eq := hr
    finite := hfin
    surjective := fun i => MorphismProperty.pullback_snd f (k i) hs
    radicial := fun i => MorphismProperty.pullback_snd f (k i) hu
  }⟩

end Langlands.AlgebraicGeometry
