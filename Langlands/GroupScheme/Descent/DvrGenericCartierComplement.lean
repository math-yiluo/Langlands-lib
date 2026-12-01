import Langlands.GroupScheme.Descent.DvrGenericOpenQuotient
import Langlands.GroupScheme.Descent.DvrInvariantQuasiAffineCover
import Langlands.GroupScheme.Descent.InvariantSchematicClosure
import Langlands.AlgebraicGeometry.FaithfullyFlatAffineDescent
import Langlands.AlgebraicGeometry.Picard.DenseAffineCartierComplement
import Langlands.AlgebraicGeometry.Picard.EffectiveCartierSchematicClosure
import Langlands.AlgebraicGeometry.Picard.RelativeEffectiveCartierLocusProof
import Langlands.AlgebraicGeometry.SmoothDvrCodimensionOneOpen
import Langlands.AlgebraicGeometry.SmoothDvrPrincipalOpen

/-! # Invariant Cartier complements from the quotient of the generic fibre -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme.Descent

variable {R R' : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing R']
  [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'] [Module.FaithfullyFlat R R']
  {G : GroupScheme (Spec (CommRingCat.of R'))} {D : Datum (Spec.algebraMap R R') G}
  [Smooth G.X.hom] [IsSeparated G.X.hom] [QuasiCompact G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- An effective invariant fibre-dense affine open has an invariant effective Cartier
complement: the schematic closure of the pullback of the reduced complement of its image in
the quotient of the generic fibre. -/
theorem InvariantOpenQuotient.exists_invariantCartierComplement
    (QU : InvariantOpenQuotient D (genericPart G)) [Smooth QU.obj.hom] [QuasiCompact QU.obj.hom]
    [IsSeparated QU.obj.hom] {V : G.X.left.Opens} (QV : InvariantOpenQuotient D V)
    (hVa : IsAffineOpen V) (hVd : FibreGenerizationDense G.X.hom (V : Set G.X.left)) :
    ∃ Z : EffectiveCartierDivisor G.X.left,
      (Z.ideal.support : Set G.X.left) = (V : Set G.X.left)ᶜ ∧
        Z.ideal.comap D.source = Z.ideal.comap D.target := by
  let p := Spec.algebraMap R R'
  have hp : Flat p ∧ Surjective p :=
    (flat_and_surjective_SpecMap_iff _).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have : Flat p := hp.1
  have : Surjective p := hp.2
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : CompactSpace G.X.left := QuasiCompact.compactSpace_of_compactSpace G.X.hom
  have : IsNoetherian G.X.left := {}
  let U := genericPart G
  have : NoetherianSpace U := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact U.ι := quasiCompact_of_noetherianSpace_source _
  -- The generic part of the quotient of `V`.
  have : IsAffine V.toScheme := hVa
  have : IsAffine QV.obj.left :=
    FaithfullyFlatAffineDescent.isAffine_of_isPullback QV.square.flip
  let E : QV.obj.left.Opens := QV.obj.hom ⁻¹ᵁ SmoothDvrCodimensionOneOpen.genericOpen R
  have hgenR : IsAffineOpen (SmoothDvrCodimensionOneOpen.genericOpen R) := by
    have := dvrFractionSpec_isOpenImmersion R
    rw [← dvrFractionSpec_opensRange]
    exact isAffineOpen_opensRange _
  have hEa : IsAffineOpen E := hgenR.preimage QV.obj.hom
  have hpt : ∀ x : V.toScheme, QV.proj x ∈ E ↔ V.ι x ∈ U := by
    intro x
    have hw : QV.obj.hom (QV.proj x) = p (G.X.hom (V.ι x)) := by
      rw [← Scheme.Hom.comp_apply, ← QV.square.w]
      rfl
    change QV.obj.hom (QV.proj x) ≠ IsLocalRing.closedPoint R ↔
      G.X.hom (V.ι x) ≠ IsLocalRing.closedPoint R'
    rw [hw, Ne, specAlgebraMap_eq_closedPoint_iff]
  let P := QV.restrictOpen E
  have hle : V.ι ''ᵁ QV.proj ⁻¹ᵁ E ≤ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hpt x).mp hx
  let m := P.map QU hle
  have : IsAffine P.obj.left := hEa
  let VK : QU.obj.left.Opens := m.opensRange
  have hVKa : IsAffineOpen VK := isAffineOpen_opensRange m
  have hb : ∀ y : U.toScheme, QU.proj y ∈ VK ↔ U.ι y ∈ V := by
    intro y
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨x, -, hx⟩ := P.mem_of_proj_eq QU hle y w hw.symm
      rw [← hx]
      exact x.2
    · intro hyV
      have hyP : U.ι y ∈ V.ι ''ᵁ QV.proj ⁻¹ᵁ E :=
        ⟨⟨U.ι y, hyV⟩, (hpt ⟨U.ι y, hyV⟩).mpr y.2, rfl⟩
      let y' : (V.ι ''ᵁ QV.proj ⁻¹ᵁ E).toScheme := ⟨U.ι y, hyP⟩
      have hy' : G.X.left.homOfLE hle y' = y := by
        apply U.ι.isOpenEmbedding.injective
        rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
        rfl
      refine ⟨P.proj y', ?_⟩
      rw [← hy', ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, InvariantOpenQuotient.proj_map]
  -- The image open is dense in the quotient.
  have hgen : ∀ z : U.toScheme, G.X.hom (U.ι z) = (⟨⊥, inferInstance⟩ : PrimeSpectrum R') :=
    fun z ↦ (SmoothDvrAffineOpenGeometry.point_eq_generic_or_closed R' _).resolve_right z.2
  have hVKd : Dense (VK : Set QU.obj.left) := by
    intro w
    obtain ⟨y, rfl⟩ := QU.proj.surjective w
    obtain ⟨v, hvV, hvy, hv⟩ := hVd (U.ι y)
    have hvU : v ∈ U := by
      change G.X.hom v ≠ IsLocalRing.closedPoint R'
      rw [hvy]
      exact y.2
    have hvy' : (⟨v, hvU⟩ : U.toScheme) ⤳ y :=
      U.ι.isOpenEmbedding.isInducing.specializes_iff.mp hv
    have hmem : QU.proj ⟨v, hvU⟩ ∈ VK := (hb _).mpr hvV
    exact closure_mono (Set.singleton_subset_iff.mpr hmem)
      (hvy'.map QU.proj.continuous).mem_closure
  -- The reduced complement in the quotient is Cartier.
  have : IsLocallyNoetherian QU.obj.left := LocallyOfFiniteType.isLocallyNoetherian QU.obj.hom
  have : CompactSpace QU.obj.left := QuasiCompact.compactSpace_of_compactSpace QU.obj.hom
  have : IsNoetherian QU.obj.left := {}
  have : QU.obj.left.IsSeparated := ⟨by rw [← terminal.comp_from QU.obj.hom]; infer_instance⟩
  have hCartK := denseAffineComplement_isEffectiveCartierIdeal
    (SmoothDvrCodimensionOneOpen.isDomain_stalk R QU.obj.hom)
    (SmoothDvrCodimensionOneOpen.factorial_stalk R QU.obj.hom) hVKa hVKd
  let C : Closeds QU.obj.left := ⟨(VK : Set QU.obj.left)ᶜ, VK.isOpen.isClosed_compl⟩
  let ZK := Scheme.IdealSheafData.vanishingIdeal C
  have hJ : IsEffectiveCartierIdeal (ZK.comap QU.proj) :=
    LocalEquationCartier.isEffectiveCartierIdeal_of_local _ fun y ↦
      RelativeEffectiveCartierLocus.hasLocalEquation_comap QU.proj
        (RelativeEffectiveCartierLocus.hasLocalEquation_of_isEffectiveCartierIdeal hCartK
          (QU.proj y))
  have hI : IsEffectiveCartierIdeal ((ZK.comap QU.proj).map U.ι) :=
    IsEffectiveCartierIdeal.map_openImmersion
      (fun x _ ↦ SmoothDvrCodimensionOneOpen.factorial_stalk R' G.X.hom x) hJ
  refine ⟨⟨(ZK.comap QU.proj).map U.ι, hI⟩, ?_, QU.closureIdeal_invariant ZK⟩
  -- The support is the complement of `V`.
  let Y : Set G.X.left := U.ι '' (QU.proj ⁻¹' (VK : Set QU.obj.left)ᶜ)
  have hsupp : (((ZK.comap QU.proj).map U.ι).support : Set G.X.left) = closure Y := by
    simp only [Scheme.IdealSheafData.support_map, Scheme.IdealSheafData.support_comap,
      Closeds.coe_closure, Closeds.coe_preimage]
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  change (((ZK.comap QU.proj).map U.ι).support : Set G.X.left) = _
  rw [hsupp]
  apply Set.Subset.antisymm
  · apply closure_minimal _ V.isOpen.isClosed_compl
    rintro _ ⟨y, hy, rfl⟩ hyV
    exact hy ((hb y).mpr hyV)
  · intro x hx
    obtain ⟨g, hgx, hgV, hgs⟩ := SmoothDvrPrincipalOpen.exists_generic_generization_not_mem
      G.X hVa (fun z hz ↦ by
        obtain ⟨y, hy, hyz, hsp⟩ := hVd z
        exact ⟨y, hy, hyz.trans hz, hsp⟩) hx
    have hgY : g ∈ Y := ⟨⟨g, hgs⟩, fun h ↦ hgV ((hb ⟨g, hgs⟩).mp h), rfl⟩
    exact closure_mono (Set.singleton_subset_iff.mpr hgY) hgx.mem_closure

end Langlands.GroupScheme.Descent
