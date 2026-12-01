import Langlands.AlgebraicGeometry.UnramifiedLocus
import Langlands.AlgebraicGeometry.Morphisms.GenericFiniteness
import Langlands.AlgebraicGeometry.AffinizationFlatBaseChange
import Langlands.AlgebraicGeometry.SmoothDvrPrincipalOpen
import Langlands.AlgebraicGeometry.SmoothDvrFibreDenseAffineOpen
import Langlands.AlgebraicGeometry.Descent.LocallyQuasiFiniteDescent.QuasiAffineChart
import Langlands.GroupScheme.Descent.FpqcInvariantOpenQuotient
import Langlands.AlgebraicGeometry.SmoothDvrCodimensionOneOpen
import Mathlib.RingTheory.Unramified.LocalStructure

/-! # Invariant quasi-affine opens from the unramified locus of the affinization -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.UnramifiedLocus

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme.Descent

/-- The affinization map of a scheme locally of finite type over an affine scheme is locally
of finite type. -/
theorem locallyOfFiniteType_toSpecΓ {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S]
    [LocallyOfFiniteType f] : LocallyOfFiniteType X.toSpecΓ := by
  have : LocallyOfFiniteType (X.toSpecΓ ≫ Spec.map f.appTop) := by
    rw [← Scheme.toSpecΓ_naturality]
    infer_instance
  exact locallyOfFiniteType_of_comp _ (Spec.map f.appTop)

/-- The preimage of an open over which the affinization map is an isomorphism lies in the
unramified locus of the affinization map. -/
theorem le_unramifiedLocus_toSpecΓ {X : Scheme.{u}} {D : (Spec Γ(X, ⊤)).Opens}
    [IsIso (X.toSpecΓ ∣_ D)] : X.toSpecΓ ⁻¹ᵁ D ≤ unramifiedLocus X.toSpecΓ := by
  apply le_unramifiedLocus
  rw [← morphismRestrict_ι, MorphismProperty.cancel_left_of_respectsIso (P := @FormallyUnramified)]
  exact IsZariskiLocalAtSource.of_isOpenImmersion _

section Datum

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
  {G : GroupScheme (Spec (CommRingCat.of R'))} (D : Datum (Spec.algebraMap R R') G)

/-- The source and target restrictions of the relation to an invariant open are base changes
of the open along the two projections of the overlap. -/
theorem Datum.source_restrict_pullback (X' : G.X.left.Opens) :
    IsPullback (D.source ∣_ X') ((D.source ⁻¹ᵁ X').ι ≫ D.relationMap) (X'.ι ≫ G.X.hom)
      (fst (Spec.algebraMap R R')) :=
  (isPullback_morphismRestrict D.source X').paste_vert D.source_pullback

theorem Datum.target_restrict_pullback {X' : G.X.left.Opens}
    (hX' : D.source ⁻¹ᵁ X' = D.target ⁻¹ᵁ X') :
    IsPullback ((D.relationScheme.isoOfEq hX').hom ≫ (D.target ∣_ X'))
      ((D.source ⁻¹ᵁ X').ι ≫ D.relationMap) (X'.ι ≫ G.X.hom)
      (snd (Spec.algebraMap R R')) :=
  (D.targetRestrictPullback hX').paste_vert D.target_pullback

/-- The image in the group of the unramified locus of the affinization of an invariant
quasi-compact open is invariant. -/
theorem Datum.unramifiedLocus_image_invariant [Module.Flat R R'] [LocallyOfFiniteType G.X.hom]
    (X' : G.X.left.Opens) [CompactSpace X'] [QuasiSeparatedSpace X']
    (hX' : D.source ⁻¹ᵁ X' = D.target ⁻¹ᵁ X') :
    D.source ⁻¹ᵁ (X'.ι ''ᵁ unramifiedLocus X'.toScheme.toSpecΓ) =
      D.target ⁻¹ᵁ (X'.ι ''ᵁ unramifiedLocus X'.toScheme.toSpecΓ) := by
  have : Flat (Spec.algebraMap R R') := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact (RingHom.flat_algebraMap_iff).mpr inferInstance
  have : Flat (fst (Spec.algebraMap R R')) := inferInstanceAs (Flat (pullback.fst _ _))
  have : Flat (snd (Spec.algebraMap R R')) := inferInstanceAs (Flat (pullback.snd _ _))
  have : LocallyOfFiniteType X'.toScheme.toSpecΓ := locallyOfFiniteType_toSpecΓ (X'.ι ≫ G.X.hom)
  let src := D.source ∣_ X'
  let tgt := (D.relationScheme.isoOfEq hX').hom ≫ (D.target ∣_ X')
  have hs := (AffinizationFlatBaseChange.isPullback_toSpecΓ (D.source_restrict_pullback X')).flip
  have ht := (AffinizationFlatBaseChange.isPullback_toSpecΓ (D.target_restrict_pullback hX')).flip
  have e : src ⁻¹ᵁ unramifiedLocus X'.toScheme.toSpecΓ =
      tgt ⁻¹ᵁ unramifiedLocus X'.toScheme.toSpecΓ := by
    rw [← unramifiedLocus_of_isPullback hs, ← unramifiedLocus_of_isPullback ht]
  rw [← IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
      (isPullback_morphismRestrict D.source X'),
    ← IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
      (D.targetRestrictPullback hX')]
  change (D.source ⁻¹ᵁ X').ι ''ᵁ (src ⁻¹ᵁ _) = (D.source ⁻¹ᵁ X').ι ''ᵁ (tgt ⁻¹ᵁ _)
  rw [e]

end Datum

section Dvr

variable {R R' : Type u} [CommRing R] [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
  [Algebra R R'] [Module.Flat R R']
  {G : GroupScheme (Spec (CommRingCat.of R'))} (D : Datum (Spec.algebraMap R R') G)
  [Smooth G.X.hom] [IsSeparated G.X.hom] [QuasiCompact G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- One step of the construction of an invariant fibre-dense open with a quotient: an invariant
open with affine generic fibre contains an invariant quasi-affine open that contains its generic
fibre and meets the special fibre whenever the open does. -/
theorem Datum.exists_invariant_quasiAffine_of_genericAffine (X' : G.X.left.Opens)
    (hX' : D.source ⁻¹ᵁ X' = D.target ⁻¹ᵁ X')
    (haff : IsAffineOpen (X' ⊓ G.X.hom ⁻¹ᵁ SmoothDvrCodimensionOneOpen.genericOpen R')) :
    ∃ N : G.X.left.Opens, N ≤ X' ∧ N.toScheme.IsQuasiAffine ∧
      D.source ⁻¹ᵁ N = D.target ⁻¹ᵁ N ∧
      (∀ x ∈ X', G.X.hom x ≠ IsLocalRing.closedPoint R' → x ∈ N) ∧
      ((∃ x ∈ X', G.X.hom x = IsLocalRing.closedPoint R') →
        ∃ x ∈ N, G.X.hom x = IsLocalRing.closedPoint R') := by
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : CompactSpace G.X.left := QuasiCompact.compactSpace_of_compactSpace G.X.hom
  have : IsNoetherian G.X.left := {}
  have : TopologicalSpace.NoetherianSpace X' := X'.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact X'.ι := quasiCompact_of_noetherianSpace_source _
  let Y : Over (Spec (CommRingCat.of R')) := Over.mk (X'.ι ≫ G.X.hom)
  have : Smooth Y.hom := by change Smooth (X'.ι ≫ G.X.hom); infer_instance
  have : QuasiCompact Y.hom := by change QuasiCompact (X'.ι ≫ G.X.hom); infer_instance
  have : IsSeparated Y.hom := by change IsSeparated (X'.ι ≫ G.X.hom); infer_instance
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R'
  have hD : IsAffineOpen (X'.toScheme.basicOpen (SmoothDvrGlobalSections.scalar Y π)) := by
    rw [← X'.ι.isAffineOpen_iff_of_isOpenImmersion]
    convert haff using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, (SmoothDvrGlobalSections.mem_basicOpen_scalar_iff Y hπ y).mp hy⟩
    · rintro ⟨hx, hgen⟩
      exact ⟨⟨x, hx⟩, (SmoothDvrGlobalSections.mem_basicOpen_scalar_iff Y hπ ⟨x, hx⟩).mpr hgen,
        rfl⟩
  let u := X'.toScheme.toSpecΓ
  let N₀ := unramifiedLocus u
  refine ⟨X'.ι ''ᵁ N₀, ?_, ?_, D.unramifiedLocus_image_invariant X' hX', ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact y.2
  · have : LocallyOfFiniteType u := locallyOfFiniteType_toSpecΓ Y.hom
    have : IsSeparated (N₀.ι ≫ u) := by
      have : IsSeparated ((N₀.ι ≫ u) ≫ Spec.map Y.hom.appTop) := by
        rw [Category.assoc, ← Scheme.toSpecΓ_naturality]
        infer_instance
      exact IsSeparated.of_comp _ (Spec.map Y.hom.appTop)
    have : TopologicalSpace.NoetherianSpace N₀ := N₀.ι.isOpenEmbedding.isInducing.noetherianSpace
    have : LocallyQuasiFinite (N₀.ι ≫ u) :=
      Langlands.AlgebraicGeometry.GenericFiniteness.locallyQuasiFinite_of_formallyUnramified _
    have : N₀.toScheme.IsQuasiAffine :=
      LocallyQuasiFiniteDescent.isQuasiAffine_of_locallyQuasiFinite (N₀.ι ≫ u)
    have : TopologicalSpace.NoetherianSpace (X'.ι ''ᵁ N₀) :=
      (X'.ι ''ᵁ N₀).ι.isOpenEmbedding.isInducing.noetherianSpace
    exact Scheme.IsQuasiAffine.of_isImmersion (X'.ι.isoImage N₀).inv
  · intro x hx hgen
    have := isIso_toSpecΓ_restrict_basicOpen X'.toScheme _ hD
    have hle := le_unramifiedLocus_toSpecΓ (X := X'.toScheme)
      (D := PrimeSpectrum.basicOpen (SmoothDvrGlobalSections.scalar Y π))
    rw [Scheme.toSpecΓ_preimage_basicOpen] at hle
    refine ⟨⟨x, hx⟩, hle ?_, rfl⟩
    exact (SmoothDvrGlobalSections.mem_basicOpen_scalar_iff Y hπ ⟨x, hx⟩).mpr hgen
  · rintro ⟨x, hx, hxs⟩
    obtain ⟨W, hW, hWd⟩ := exists_smoothDvrFibreDenseAffineOpen R' X'.toScheme Y.hom
    have hdense : ∀ z : Y.left, Y.hom z = IsLocalRing.closedPoint R' →
        ∃ y ∈ W, Y.hom y = IsLocalRing.closedPoint R' ∧ y ⤳ z := by
      intro z hz
      obtain ⟨y, hyW, hyz, hsp⟩ := hWd z
      exact ⟨y, hyW, hyz.trans hz, hsp⟩
    obtain ⟨f, hfa, z, hz, hzs⟩ :=
      SmoothDvrPrincipalOpen.exists_affine_basicOpen_meeting_closedFibre Y hπ hD hW hdense
        ⟨⟨x, hx⟩, hxs⟩
    have := isIso_toSpecΓ_restrict_basicOpen X'.toScheme f hfa
    have hle := le_unramifiedLocus_toSpecΓ (X := X'.toScheme) (D := PrimeSpectrum.basicOpen f)
    rw [Scheme.toSpecΓ_preimage_basicOpen] at hle
    exact ⟨X'.ι z, ⟨z, hle hz, rfl⟩, hzs⟩

end Dvr

end Langlands.GroupScheme.Descent
