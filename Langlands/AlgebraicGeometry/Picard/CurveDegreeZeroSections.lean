import Langlands.AlgebraicGeometry.Modules.CoherentEulerPolynomialZeroDimensional
import Langlands.AlgebraicGeometry.Modules.IntegralSupportDimensionProof
import Langlands.AlgebraicGeometry.Picard.TranslationInvariantH0VanishingProof
import Langlands.AlgebraicGeometry.Modules.PullbackSectionOpenProof
import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_isIntegral_subscheme_vanishingIdeal

/-! # Sections of degree-zero line bundles on proper curves -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace Langlands.AlgebraicGeometry.Picard

open Langlands.SchemeModule Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.Modules Langlands.AlgebraicGeometry.Modules.DerivedSections

local instance lineBundle_quasicoherent {X : Scheme.{u}} (L : LineBundle X) :
    L.obj.IsQuasicoherent := L.property.isQuasicoherent

local instance structureModule_quasicoherent (X : Scheme.{u}) :
    (structureModule X).IsQuasicoherent := (LineBundle.trivial X).property.isQuasicoherent

/-- The coherent Euler characteristic of an actual line bundle on a proper field scheme. -/
abbrev lineBundleEuler {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [IsProper f] (L : LineBundle X) : ℤ :=
  coherentEulerCharacteristic f L.obj (hasFiniteAffineSections_lineBundle L)

/-- A section of a degree-zero line bundle on an integral proper curve
generates everywhere as soon as it generates at one point. -/
theorem trivializationOpen_eq_top_of_lineBundleEuler_eq {K : Type u} [Field K] {X : Scheme.{u}}
    [IsIntegral X] (f : X ⟶ Spec (.of K)) [IsProper f] (hd : topologicalKrullDim X ≤ 1)
    (L : LineBundle X) (hL : lineBundleEuler f L = lineBundleEuler f (LineBundle.trivial X))
    (s : GlobalSections L.obj) (hs : (trivializationOpen L.obj s : Set X).Nonempty) :
    trivializationOpen L.obj s = ⊤ := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  let g := sectionHom L.obj s
  let C := cokernel g
  have hC : C.IsQuasicoherent := QuasicoherentLocal.isQuasicoherent_cokernel g
  let hO := hasFiniteAffineSections_lineBundle (LineBundle.trivial X)
  let hM := hasFiniteAffineSections_lineBundle L
  have hF : HasFiniteAffineSections C := hM.cokernel g
  let U := trivializationOpen L.obj s
  have hZ : (U : Set X)ᶜ ≠ Set.univ := by
    obtain ⟨x, hx⟩ := hs
    intro h
    have hmem : x ∈ (U : Set X)ᶜ := by rw [h]; exact Set.mem_univ x
    exact hmem hx
  have hSupp : HasSupportDimensionLT C 1 := by
    rw [hasSupportDimensionLT_iff_supportDimension, supportDimension_sectionHom_cokernel L s hs]
    exact ENat.WithBot.add_one_le_natCast_iff.mp
      ((topologicalKrullDim_add_one_le_of_isClosed (U : Set X)ᶜ U.isOpen.isClosed_compl hZ).trans hd)
  let D := ShortComplex.cokernelSequence g
  have : D.X₁.IsQuasicoherent := structureModule_quasicoherent X
  have : D.X₂.IsQuasicoherent := lineBundle_quasicoherent L
  have : D.X₃.IsQuasicoherent := hC
  have hE := coherentEulerCharacteristic_add f D
    (shortExact_sectionHom_cokernel L.obj s hs) hO hM hF
  change lineBundleEuler f L =
    lineBundleEuler f (LineBundle.trivial X) + coherentEulerCharacteristic f C hF at hE
  by_contra hn
  have hne : ¬ IsZero C := fun h => hn ((isZero_sectionHom_cokernel_iff L.obj s hs).mp h)
  have hPos := (coherentEulerCharacteristic_pos_iff_of_supportDimensionLT_one f C hF hSupp).mpr hne
  omega

/-- Componentwise Euler degree zero, tested on integral closed subschemes. -/
def HasZeroEulerRestriction {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [IsProper f] (L : LineBundle X) : Prop :=
  ∀ (Z : Scheme.{u}) (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z],
    lineBundleEuler (i ≫ f) ((LineBundle.pullback i).obj L) =
      lineBundleEuler (i ≫ f) (LineBundle.trivial Z)

/-- On a proper reduced connected curve, a nonzero section of a bundle of
componentwise degree zero generates everywhere. -/
theorem trivializationOpen_eq_top_of_hasZeroEulerRestriction {K : Type u} [Field K]
    {X : Scheme.{u}} [IsReduced X] [ConnectedSpace X] (f : X ⟶ Spec (.of K)) [IsProper f]
    (hd : topologicalKrullDim X ≤ 1) (L : LineBundle X) (hL : HasZeroEulerRestriction f L)
    (s : GlobalSections L.obj) (hs : s ≠ 0) : trivializationOpen L.obj s = ⊤ := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  let U := trivializationOpen L.obj s
  have hne : (U : Set X).Nonempty := by
    by_contra hn
    have hbot : U = ⊥ := SetLike.coe_injective (Set.not_nonempty_iff_eq_empty.mp hn)
    exact hs (L.eq_zero_of_trivializationOpen_eq_bot s hbot)
  have hComponent (D : Set X) (hD : D ∈ irreducibleComponents X)
      (hx : (D ∩ (U : Set X)).Nonempty) : D ⊆ U := by
    let C : Closeds X := ⟨D, isClosed_of_mem_irreducibleComponents D hD⟩
    let I := Scheme.IdealSheafData.vanishingIdeal C
    let i := I.subschemeι
    have : IsIntegral I.subscheme := Scheme.isIntegral_subscheme_vanishingIdeal C hD.1
    have hRange : Set.range i = D := Scheme.IdealSheafData.range_subschemeι I
    let L' := (LineBundle.pullback i).obj L
    let s' := pullbackSection i L.obj s
    have hOpen : trivializationOpen L'.obj s' = i ⁻¹ᵁ U :=
      lineBundlePullbackSectionOpen X I.subscheme i L s
    obtain ⟨x, hxD, hxU⟩ := hx
    obtain ⟨y, hy⟩ := hRange.symm ▸ hxD
    have hy' : y ∈ trivializationOpen L'.obj s' := by
      rw [hOpen]
      change i y ∈ U
      rwa [hy]
    have hdim : topologicalKrullDim I.subscheme ≤ 1 :=
      i.isEmbedding.isInducing.topologicalKrullDim_le.trans hd
    have htop := trivializationOpen_eq_top_of_lineBundleEuler_eq (i ≫ f) hdim L'
      (hL I.subscheme i) s' ⟨y, hy'⟩
    intro z hz
    obtain ⟨w, hw⟩ := hRange.symm ▸ hz
    have hmem : w ∈ i ⁻¹ᵁ U := by rw [← hOpen, htop]; trivial
    exact hw ▸ hmem
  let 𝒟 := {D ∈ irreducibleComponents X | D ⊆ (U : Set X)}
  have hEq : ⋃₀ 𝒟 = (U : Set X) := by
    apply Set.Subset.antisymm
    · rintro x ⟨D, hD, hx⟩
      exact hD.2 hx
    · intro x hx
      exact ⟨irreducibleComponent x, ⟨irreducibleComponent_mem_irreducibleComponents _,
        hComponent _ (irreducibleComponent_mem_irreducibleComponents _) ⟨x, mem_irreducibleComponent, hx⟩⟩,
        mem_irreducibleComponent⟩
  have hClosed : IsClosed (U : Set X) := hEq ▸
    (NoetherianSpace.finite_irreducibleComponents.subset fun _ hD => hD.1).isClosed_sUnion
      fun D hD => isClosed_of_mem_irreducibleComponents D hD.1
  exact SetLike.coe_injective ((show IsClopen (U : Set X) from ⟨hClosed, U.isOpen⟩).eq_univ hne)

end Langlands.AlgebraicGeometry.Picard
