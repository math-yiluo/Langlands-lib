import Langlands.GroupScheme.Descent.DvrGenericOpenQuotient
import Langlands.GroupScheme.Descent.DvrInvariantQuasiAffineCover
import Langlands.AlgebraicGeometry.SmoothDvrFibreDenseAffineOpen

/-! # An invariant open with affine generic fibre containing all fibre generic points -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology
open Langlands.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme.Descent

/-- In a noetherian sober space, a point in the closure of a set that is closed in an open
containing it is a specialization of a point of the set. -/
theorem exists_mem_specializes_of_mem_closure {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X] [QuasiSober X] {U T : Set X} (hU : IsOpen U) (hTU : T ⊆ U)
    (hT : closure T ∩ U ⊆ T) {η : X} (hη : η ∈ closure T) : ∃ g ∈ T, g ⤳ η := by
  obtain ⟨S, hSf, hSc, hSi, hS⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (isClosed_closure (s := T))
  let S' := {t ∈ S | (t ∩ T).Nonempty}
  have hTS' : T ⊆ ⋃₀ S' := by
    intro x hx
    have hx' : x ∈ ⋃₀ S := hS ▸ subset_closure hx
    obtain ⟨t, ht, hxt⟩ := hx'
    exact ⟨t, ⟨ht, x, hxt, hx⟩, hxt⟩
  have hS'c : IsClosed (⋃₀ S') :=
    (hSf.subset (fun t ht ↦ ht.1)).isClosed_sUnion (fun t ht ↦ hSc t ht.1)
  obtain ⟨t, ⟨ht, x, hxt, hxT⟩, hηt⟩ := closure_minimal hTS' hS'c hη
  let g := (hSi t ht).genericPoint
  have hg : IsGenericPoint g t := (hSi t ht).isGenericPoint_genericPoint (hSc t ht)
  have hgU : g ∈ U := (hg.specializes hxt).mem_open hU (hTU hxT)
  have hgT : g ∈ closure T := hS ▸ ⟨t, ht, hg.mem⟩
  exact ⟨g, hT ⟨hgT, hgU⟩, hg.specializes hηt⟩

/-- If the stalk at a point is a discrete valuation ring, a proper generization of the point
has no proper generization. -/
theorem eq_of_specializes_of_isDiscreteValuationRing_stalk {X : Scheme.{u}} {η g y : X}
    [IsDomain (X.presheaf.stalk η)] [IsDiscreteValuationRing (X.presheaf.stalk η)]
    (hg : g ⤳ η) (hgη : g ≠ η) (hy : y ⤳ g) : y = g := by
  let φ := X.fromSpecStalk η
  have hemb : IsEmbedding φ := φ.isEmbedding
  have hrange : ∀ z : X, z ⤳ η → ∃ q, φ q = z := fun z hz ↦ by
    have : z ∈ Set.range φ := by
      rw [Scheme.range_fromSpecStalk]
      exact hz
    exact this
  obtain ⟨qg, rfl⟩ := hrange g hg
  obtain ⟨qy, rfl⟩ := hrange y (hy.trans hg)
  have hle : qy ⤳ qg := hemb.specializes_iff.mp hy
  have hqg : qg.asIdeal = ⊥ := by
    by_contra h
    have hmax : qg.asIdeal.IsMaximal := qg.isPrime.isMaximal h
    have hc : qg = IsLocalRing.closedPoint _ :=
      PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hmax)
    exact hgη (by rw [hc, Scheme.fromSpecStalk_closedPoint])
  have hqy : qy.asIdeal = ⊥ :=
    le_bot_iff.mp (hqg ▸ (PrimeSpectrum.le_iff_specializes _ _).mpr hle)
  exact congrArg φ (PrimeSpectrum.ext (hqy.trans hqg.symm))

section Dvr

variable {R R' : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing R']
  [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'] [Module.FaithfullyFlat R R']
  {G : GroupScheme (Spec (CommRingCat.of R'))} {D : Datum (Spec.algebraMap R R') G}
  [Smooth G.X.hom] [IsSeparated G.X.hom] [QuasiCompact G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [IsSeparated G.X.hom] in
/-- A cartesian quotient of the generic open yields an invariant open whose generic fibre is
affine and which contains every fibre generic point. -/
theorem InvariantOpenQuotient.exists_genericAffine_invariantOpen
    (Q : InvariantOpenQuotient D (genericPart G)) [Smooth Q.obj.hom] [QuasiCompact Q.obj.hom]
    [IsSeparated Q.obj.hom] :
    ∃ X₁ : G.X.left.Opens, D.source ⁻¹ᵁ X₁ = D.target ⁻¹ᵁ X₁ ∧
      IsAffineOpen (X₁ ⊓ G.X.hom ⁻¹ᵁ SmoothDvrCodimensionOneOpen.genericOpen R') ∧
      fibreGenericPoints G.X.hom ⊆ X₁ := by
  let p := Spec.algebraMap R R'
  have hp : Flat p ∧ Surjective p :=
    (flat_and_surjective_SpecMap_iff _).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have : Flat p := hp.1
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : CompactSpace G.X.left := QuasiCompact.compactSpace_of_compactSpace G.X.hom
  have : IsNoetherian G.X.left := {}
  let U := genericPart G
  have : NoetherianSpace U := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact U.ι := quasiCompact_of_noetherianSpace_source _
  obtain ⟨UK, hUK, hUKd⟩ := exists_smoothDvrFibreDenseAffineOpen R Q.obj.left Q.obj.hom
  let C : Closeds Q.obj.left := ⟨(UK : Set Q.obj.left)ᶜ, UK.isOpen.isClosed_compl⟩
  let J := Scheme.IdealSheafData.vanishingIdeal C
  have hinv := Q.closureIdeal_invariant J
  let Z := (Q.closureIdeal J).support
  let F : Set U := Q.proj ⁻¹' (UK : Set Q.obj.left)ᶜ
  let T : Set G.X.left := U.ι '' F
  have hZT : (Z : Set G.X.left) = closure T := by
    simp only [Z, InvariantOpenQuotient.closureIdeal, Scheme.IdealSheafData.support_map,
      Scheme.IdealSheafData.support_comap, Closeds.coe_closure, Closeds.coe_preimage]
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hFc : IsClosed F := UK.isOpen.isClosed_compl.preimage Q.proj.continuous
  have hmemZ : ∀ y : U, U.ι y ∈ (Z : Set G.X.left) ↔ y ∈ F := by
    intro y
    rw [hZT, ← Set.mem_preimage,
      ← U.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image F, hFc.closure_eq]
  have hA : ∀ y : U, (∀ z : G.X.left, z ⤳ U.ι y → G.X.hom z = G.X.hom (U.ι y) → z = U.ι y) →
      Q.proj y ∈ UK := by
    intro y hy
    obtain ⟨w, hwUK, -, hw⟩ := hUKd (Q.proj y)
    obtain ⟨y', hy', rfl⟩ := Flat.generalizingMap Q.proj hw
    have h1 : U.ι y' ⤳ U.ι y := hy'.map U.ι.continuous
    have hgen : ∀ z : U, G.X.hom (U.ι z) = (⟨⊥, inferInstance⟩ : PrimeSpectrum R') := fun z ↦
      (SmoothDvrAffineOpenGeometry.point_eq_generic_or_closed R' _).resolve_right z.2
    have h2 : G.X.hom (U.ι y') = G.X.hom (U.ι y) := (hgen y').trans (hgen y).symm
    have : y' = y := U.ι.isOpenEmbedding.injective (hy _ h1 h2)
    rw [← this]
    exact hwUK
  refine ⟨⟨(Z : Set G.X.left)ᶜ, Z.isClosed.isOpen_compl⟩, ?_, ?_, ?_⟩
  · have hZinv : Z.preimage D.source.continuous = Z.preimage D.target.continuous := by
      rw [← Scheme.IdealSheafData.support_comap, ← Scheme.IdealSheafData.support_comap, hinv]
    refine SetLike.ext fun x ↦ ?_
    change D.source x ∉ (Z : Set G.X.left) ↔ D.target x ∉ (Z : Set G.X.left)
    change x ∉ (Z.preimage D.source.continuous : Set _) ↔
      x ∉ (Z.preimage D.target.continuous : Set _)
    rw [hZinv]
  · have : IsAffineHom Q.proj :=
      MorphismProperty.of_isPullback (P := @IsAffineHom) Q.square inferInstance
    have hpre : IsAffineOpen (Q.proj ⁻¹ᵁ UK) := hUK.preimage Q.proj
    convert hpre.image_of_isOpenImmersion U.ι using 1
    refine SetLike.ext fun x ↦ ?_
    simp only [Opens.mem_inf]
    constructor
    · rintro ⟨hxZ, hxU⟩
      refine ⟨⟨x, hxU⟩, ?_, rfl⟩
      by_contra h
      exact hxZ ((hmemZ ⟨x, hxU⟩).mpr h)
    · rintro ⟨y, hy, rfl⟩
      exact ⟨fun h ↦ (hmemZ y).mp h hy, y.2⟩
  · intro η hη hηZ
    by_cases hηU : η ∈ U
    · exact (hmemZ ⟨η, hηU⟩).mp hηZ (hA ⟨η, hηU⟩ (fun z hz hpz ↦
        eq_of_specializes_of_mem_fibreGenericPoints _ hη hz hpz))
    · have hηs : G.X.hom η = IsLocalRing.closedPoint R' := by
        by_contra h
        exact hηU h
      obtain ⟨hdom, hdvr⟩ := Smooth.isDiscreteValuationRing_stalk_of_forall_specializes R'
        G.X.hom η hηs (fun y hy hpy ↦
          eq_of_specializes_of_mem_fibreGenericPoints _ hη hy (hpy.trans hηs.symm))
      let := hdom
      let := hdvr
      have hTU : T ⊆ U := by
        rintro _ ⟨y, -, rfl⟩
        exact y.2
      have hTcl : closure T ∩ U ⊆ T := fun x ⟨hx, hxU⟩ ↦
        ⟨⟨x, hxU⟩, (hmemZ ⟨x, hxU⟩).mp (hZT ▸ hx), rfl⟩
      obtain ⟨_, ⟨y, hyF, rfl⟩, hgη⟩ :=
        exists_mem_specializes_of_mem_closure U.isOpen hTU hTcl (hZT ▸ hηZ)
      have hne : U.ι y ≠ η := fun h ↦ hηU (h ▸ y.2)
      exact hyF (hA y (fun z hz _ ↦ eq_of_specializes_of_isDiscreteValuationRing_stalk hgη hne hz))

end Dvr

end Langlands.GroupScheme.Descent
