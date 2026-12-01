import Langlands.GroupScheme.Descent.DvrAffinizationUnramifiedLocus
import Langlands.GroupScheme.Descent.FpqcInvariantOpenGluing
import Langlands.GroupScheme.Descent.InvariantSchematicClosure
import Langlands.GroupScheme.Descent.DvrGenericOpenBaseChange
import Langlands.AlgebraicGeometry.SmoothDvrFibreGenericPoints

/-! # A fibre-dense invariant open covered by invariant quasi-affine opens -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme.Descent

/-- A fibre generic point has no proper generization in its fibre. -/
theorem eq_of_specializes_of_mem_fibreGenericPoints {X S : Scheme.{u}} (p : X ⟶ S) {η y : X}
    (hη : η ∈ fibreGenericPoints p) (hy : y ⤳ η) (hpy : p y = p η) : y = η := by
  obtain ⟨s, z, hz, rfl⟩ := Set.mem_iUnion.mp hη
  have hps : p (p.fiberι s z) = s := (p.fiberHomeo s z).2
  exact SmoothDvrFibreGenericPoints.noProperGenerization_in_fibre p s z hz y hy (hpy.trans hps)

/-- In a noetherian scheme, a fibre generic point outside an open is not in the closure of any
subset of that open whose closure stays in the fibre. -/
theorem not_mem_closure_of_mem_fibreGenericPoints {X S : Scheme.{u}} [NoetherianSpace X]
    (p : X ⟶ S) {η : X} (hη : η ∈ fibreGenericPoints p) {W : Set X} (hW : IsOpen W)
    (hηW : η ∉ W) {T : Set X} (hTW : T ⊆ W) (hTc : closure T ⊆ p ⁻¹' {p η}) :
    η ∉ closure T := by
  intro hη'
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
  obtain ⟨t, ⟨ht, x, hxt, hxT⟩, hηt⟩ := closure_minimal hTS' hS'c hη'
  let g := (hSi t ht).genericPoint
  have hg : IsGenericPoint g t := (hSi t ht).isGenericPoint_genericPoint (hSc t ht)
  have hgW : g ∈ W := (hg.specializes hxt).mem_open hW (hTW hxT)
  have hgT : g ∈ closure T := hS ▸ ⟨t, ht, hg.mem⟩
  have hgη : g = η := eq_of_specializes_of_mem_fibreGenericPoints p hη (hg.specializes hηt)
    (hTc hgT)
  exact hηW (hgη ▸ hgW)

/-- The map of spectra of a faithfully flat extension of discrete valuation rings sends exactly
the closed point to the closed point. -/
theorem specAlgebraMap_eq_closedPoint_iff {R R' : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [Algebra R R'] [Module.FaithfullyFlat R R'] (x : Spec (CommRingCat.of R')) :
    Spec.algebraMap R R' x = IsLocalRing.closedPoint R ↔ x = IsLocalRing.closedPoint R' := by
  have hp : Flat (Spec.algebraMap R R') ∧ Surjective (Spec.algebraMap R R') :=
    (flat_and_surjective_SpecMap_iff _).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have : Surjective (Spec.algebraMap R R') := hp.2
  have hc : Spec.algebraMap R R' (IsLocalRing.closedPoint R') = IsLocalRing.closedPoint R :=
    IsLocalRing.comap_closedPoint (algebraMap R R')
  rw [← hc]
  exact (injective_of_surjective_dvrSpec (Spec.algebraMap R R')).eq_iff

section Dvr

variable {R R' : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing R']
  [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'] [Module.FaithfullyFlat R R']
  {G : GroupScheme (Spec (CommRingCat.of R'))} (D : Datum (Spec.algebraMap R R') G)
  [Smooth G.X.hom] [IsSeparated G.X.hom] [QuasiCompact G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- Starting from an invariant open with affine generic fibre that contains all fibre generic
points, the union of all invariant quasi-affine opens is fibre-dense and has a cartesian
quotient. -/
theorem Datum.exists_fibreDense_invariantOpenQuotient (X₁ : G.X.left.Opens)
    (hX₁ : D.source ⁻¹ᵁ X₁ = D.target ⁻¹ᵁ X₁)
    (haff : IsAffineOpen (X₁ ⊓ G.X.hom ⁻¹ᵁ SmoothDvrCodimensionOneOpen.genericOpen R'))
    (hgen : fibreGenericPoints G.X.hom ⊆ X₁) :
    ∃ W : G.X.left.Opens, FibreGenerizationDense G.X.hom W ∧
      Nonempty (InvariantOpenQuotient D W) := by
  let p := Spec.algebraMap R R'
  have hp : Flat p ∧ Surjective p :=
    (flat_and_surjective_SpecMap_iff _).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have : Flat p := hp.1
  have : Surjective p := hp.2
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : CompactSpace G.X.left := QuasiCompact.compactSpace_of_compactSpace G.X.hom
  have : IsNoetherian G.X.left := {}
  let 𝒮 : Set G.X.left.Opens :=
    {N | N.toScheme.IsQuasiAffine ∧ D.source ⁻¹ᵁ N = D.target ⁻¹ᵁ N}
  let W := sSup 𝒮
  have hmemW : ∀ N ∈ 𝒮, N ≤ W := fun N hN ↦ le_sSup hN
  have hW : D.source ⁻¹ᵁ W = D.target ⁻¹ᵁ W := by
    refine SetLike.ext fun x ↦ ?_
    change D.source x ∈ W ↔ D.target x ∈ W
    simp only [W, Opens.mem_sSup]
    refine exists_congr fun N ↦ and_congr_right fun hN ↦ ?_
    change x ∈ D.source ⁻¹ᵁ N ↔ x ∈ D.target ⁻¹ᵁ N
    rw [hN.2]
  have hcover : ∀ x ∈ W, ∃ i : D.InvariantQuasiAffineOpens, i.1 ≤ W ∧ x ∈ i.1 := by
    intro x hx
    obtain ⟨N, hN, hxN⟩ := Opens.mem_sSup.mp hx
    exact ⟨⟨N, hN.1, hN.2⟩, hmemW N hN, hxN⟩
  refine ⟨W, (fibreGenericPoints_subset_iff _ _).mp ?_,
    ⟨Datum.InvariantQuasiAffineOpens.invariantOpenQuotient D W hW hcover⟩⟩
  intro η hη
  by_cases hs : G.X.hom η = IsLocalRing.closedPoint R'
  · by_contra hηW
    have : NoetherianSpace W := W.ι.isOpenEmbedding.isInducing.noetherianSpace
    have : QuasiCompact W.ι := quasiCompact_of_noetherianSpace_source _
    let Zs : Closeds (Spec (CommRingCat.of R)) :=
      ⟨{(IsLocalRing.closedPoint R : Spec (CommRingCat.of R))},
        IsLocalRing.isClosed_singleton_closedPoint R⟩
    let Zc : (Spec (CommRingCat.of R)).IdealSheafData :=
      Scheme.IdealSheafData.vanishingIdeal Zs
    let I := Zc.comap (W.ι ≫ G.X.hom ≫ p)
    have hs' : (D.source ∣_ W) ≫ W.ι = (D.source ⁻¹ᵁ W).ι ≫ D.source := morphismRestrict_ι _ _
    have ht' : ((D.relationScheme.isoOfEq hW).hom ≫ (D.target ∣_ W)) ≫ W.ι =
        (D.source ⁻¹ᵁ W).ι ≫ D.target := (D.targetRestrictPullback hW).w
    have hI : I.comap (D.source ∣_ W) =
        I.comap ((D.relationScheme.isoOfEq hW).hom ≫ (D.target ∣_ W)) := by
      have key : (D.source ∣_ W) ≫ W.ι ≫ G.X.hom ≫ p =
          ((D.relationScheme.isoOfEq hW).hom ≫ (D.target ∣_ W)) ≫ W.ι ≫ G.X.hom ≫ p := by
        simp only [← Category.assoc]
        rw [hs', ht']
        simp only [Category.assoc]
        rw [D.relation_base]
      simp only [I, ← Scheme.IdealSheafData.comap_comp]
      rw [key]
    have hinv := D.ideal_map_open_invariant hW I hI
    let Z := (I.map W.ι).support
    have hZinv : Z.preimage D.source.continuous = Z.preimage D.target.continuous := by
      rw [← Scheme.IdealSheafData.support_comap, ← Scheme.IdealSheafData.support_comap, hinv]
    -- The closed set `Z` is the closure of the special fibre of `W`.
    let T : Set G.X.left := W.ι '' (I.support : Set W.toScheme)
    have hZT : (Z : Set G.X.left) = closure T := by
      simp only [Z, Scheme.IdealSheafData.support_map]
      rfl
    have hTsp : ∀ x ∈ T, G.X.hom x = IsLocalRing.closedPoint R' := by
      rintro _ ⟨y, hy, rfl⟩
      simp only [I, Scheme.IdealSheafData.support_comap] at hy
      change (W.ι ≫ G.X.hom ≫ p) y ∈ ((Zc.support : Closeds _) : Set (Spec (CommRingCat.of R)))
        at hy
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hy
      exact (specAlgebraMap_eq_closedPoint_iff _).mp hy
    have hspc : IsClosed {x : G.X.left | G.X.hom x = IsLocalRing.closedPoint R'} :=
      (IsLocalRing.isClosed_singleton_closedPoint R').preimage G.X.hom.continuous
    have hZsp : ∀ x ∈ (Z : Set G.X.left), G.X.hom x = IsLocalRing.closedPoint R' := by
      rw [hZT]
      exact closure_minimal hTsp hspc
    have hTW : T ⊆ W := by
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    have hηZ : η ∉ (Z : Set G.X.left) := by
      rw [hZT]
      refine not_mem_closure_of_mem_fibreGenericPoints G.X.hom hη W.isOpen hηW hTW ?_
      intro x hx
      change G.X.hom x = G.X.hom η
      rw [hs]
      exact hZsp x (hZT ▸ hx)
    let O : G.X.left.Opens := ⟨(Z : Set G.X.left)ᶜ, Z.isClosed.isOpen_compl⟩
    let X'' := X₁ ⊓ O
    have hX'' : D.source ⁻¹ᵁ X'' = D.target ⁻¹ᵁ X'' := by
      refine SetLike.ext fun x ↦ ?_
      have h1 : D.source x ∈ X₁ ↔ D.target x ∈ X₁ := by
        change x ∈ D.source ⁻¹ᵁ X₁ ↔ x ∈ D.target ⁻¹ᵁ X₁
        rw [hX₁]
      have h2 : D.source x ∈ (Z : Set G.X.left) ↔ D.target x ∈ (Z : Set G.X.left) := by
        change x ∈ (Z.preimage D.source.continuous : Set _) ↔
          x ∈ (Z.preimage D.target.continuous : Set _)
        rw [hZinv]
      change (D.source x ∈ X₁ ∧ D.source x ∉ (Z : Set G.X.left)) ↔
        (D.target x ∈ X₁ ∧ D.target x ∉ (Z : Set G.X.left))
      rw [h1, h2]
    have haff'' : IsAffineOpen (X'' ⊓ G.X.hom ⁻¹ᵁ SmoothDvrCodimensionOneOpen.genericOpen R') := by
      convert haff using 1
      refine SetLike.ext fun x ↦ ?_
      simp only [X'', Opens.mem_inf]
      refine ⟨fun hx ↦ ⟨hx.1.1, hx.2⟩, fun hx ↦ ⟨⟨hx.1, fun hxZ ↦ ?_⟩, hx.2⟩⟩
      exact hx.2 (hZsp x hxZ)
    obtain ⟨N, hNX, hNq, hNi, -, hNsp⟩ :=
      D.exists_invariant_quasiAffine_of_genericAffine X'' hX'' haff''
    obtain ⟨z, hzN, hzs⟩ := hNsp ⟨η, ⟨hgen hη, hηZ⟩, hs⟩
    have hzW : z ∈ W := hmemW N ⟨hNq, hNi⟩ hzN
    have hzT : z ∈ T := by
      refine ⟨⟨z, hzW⟩, ?_, rfl⟩
      simp only [I, Scheme.IdealSheafData.support_comap]
      change (W.ι ≫ G.X.hom ≫ p) ⟨z, hzW⟩ ∈
        ((Zc.support : Closeds _) : Set (Spec (CommRingCat.of R)))
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact (specAlgebraMap_eq_closedPoint_iff _).mpr hzs
    exact (hNX hzN).2 (hZT ▸ subset_closure hzT)
  · obtain ⟨N, -, hNq, hNi, hNgen, -⟩ :=
      D.exists_invariant_quasiAffine_of_genericAffine X₁ hX₁ haff
    exact hmemW N ⟨hNq, hNi⟩ (hNgen η (hgen hη) hs)

end Dvr

end Langlands.GroupScheme.Descent
