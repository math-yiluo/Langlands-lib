import Langlands.AlgebraicGeometry.AffineCechDeRhamScalarH1
import Langlands.AlgebraicGeometry.AffineCechDeRhamSchemePullback

/-! # Successive scalar pullback on affine Čech de Rham cohomology -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof (appLE_congr_hom)
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open RelativeForms

private theorem mapOneAcross_comp_through
    {R S T A B C D : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra R S] [Algebra R T] [Algebra S T]
    [Algebra R A] [Algebra S B] [Algebra T C] [Algebra T D]
    (a : A →+* C) (ha : ∀ r : R, a (algebraMap R A r) = algebraMap T C (algebraMap R T r))
    (b : A →+* B) (hb : ∀ r : R, b (algebraMap R A r) = algebraMap S B (algebraMap R S r))
    (c : B →+* D) (hc : ∀ s : S, c (algebraMap S B s) = algebraMap T D (algebraMap S T s))
    (d : C →ₐ[T] D) (h : ∀ x, d (a x) = c (b x)) (ω : Ω[A⁄R]) :
    mapOne d (mapOneAcross a ha ω) = mapOneAcross c hc (mapOneAcross b hb ω) := by
  obtain ⟨z, rfl⟩ := KaehlerDifferential.tensorProductTo_surjective R A ω
  induction z using TensorProduct.inductionOn with
  | tmul r s =>
    rw [Derivation.tensorProductTo_tmul, (mapOneAcross a ha).map_smulₛₗ,
      (mapOneAcross b hb).map_smulₛₗ, (mapOne d).map_smulₛₗ, (mapOneAcross c hc).map_smulₛₗ,
      mapOneAcross_d, mapOneAcross_d, mapOne_d, mapOneAcross_d]
    change d (a r) • KaehlerDifferential.D T D (d (a s)) =
      c (b r) • KaehlerDifferential.D T D (c (b s))
    rw [h, h]
  | add z w hz hw => simp only [map_add, hz, hw]

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  (S T : Type u) [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] [Algebra S T]
  (U : Scheme.AffineOpenCover.{u} X)

local notation "fS" => scalarStructure f S
local notation "fT" => scalarStructure f T
local notation "fST" => scalarStructure (scalarStructure f S) T
local notation "US" => scalarAffineCover f S U
local notation "UT" => scalarAffineCover f T U
local notation "UST" => scalarAffineCover (scalarStructure f S) T (scalarAffineCover f S U)

variable (c : scalarScheme (scalarStructure f S) T ⟶ scalarScheme f T)
  (hc : c ≫ scalarStructure f T = scalarStructure (scalarStructure f S) T)
  (hp : c ≫ scalarProjection f T = scalarProjection (scalarStructure f S) T ≫ scalarProjection f S)

include hp in
/-- The chart assignments for the two scalar covers agree under the
comparison preserving their projection to the original scheme. -/
theorem scalarAffineCover_comp_le (i : U.I₀) :
    coverOpens UST i ≤ c ⁻¹ᵁ coverOpens UT i := by
  rw [coverOpens_scalarAffineCover, coverOpens_scalarAffineCover, coverOpens_scalarAffineCover,
    ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hp]

set_option quotPrecheck false in
local notation "L" => LocalPullbacks.ofMorphism (U := UST) (V := UT)
  (⊥ : Ideal T) c hc id (scalarAffineCover_comp_le f S T U c hp)

private theorem scalar_section_comp {p : ℕ} (σ : Fin (p + 1) → U.I₀)
    (i : Fin (p + 1)) (x : tupleSections f U σ) :
    (L).sections σ i (scalarTupleMap f T U σ x) =
      scalarTupleMap fS T US σ (scalarTupleMap f S U σ x) := by
  let W := Langlands.Cohomology.Cech.inter (coverOpens U) σ
  let WS := Langlands.Cohomology.Cech.inter (coverOpens US) σ
  let WT := Langlands.Cohomology.Cech.inter (coverOpens UT) σ
  let WST := Langlands.Cohomology.Cech.inter (coverOpens UST) σ
  have hWT := (inter_scalarAffineCover f T U σ).le
  have hWS := (inter_scalarAffineCover f S U σ).le
  have hWST := (inter_scalarAffineCover fS T US σ).le
  have hd : WST ≤ c ⁻¹ᵁ WT :=
    Langlands.Cohomology.Cech.inter_le_preimage c (scalarAffineCover_comp_le f S T U c hp) σ
  change (((scalarProjection f T).appLE W WT hWT ≫ c.appLE WT WST hd).hom x) =
    (((scalarProjection f S).appLE W WS hWS ≫ (scalarProjection fS T).appLE WS WST hWST).hom x)
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE, appLE_congr_hom hp]

private theorem cochainOne_scalar_comp (z : C1 f U) :
    (L).cochainOne (Ideal.bot_mul ⊥) (scalarTotalOne f T U z) =
      scalarTotalOne fS T US (scalarTotalOne f S U z) := by
  apply Prod.ext
  · funext σ
    rw [LocalPullbacks.cochainOne_fst]
    have hcont : (L).contraction (Ideal.bot_mul ⊥) σ 1 0 = 0 := by
      ext ω
      change contractDifferenceOne ((L).sections σ 1) ((L).sections σ 0) _ _ ω = 0
      exact contractDifferenceOne_self _ _ _ _
    rw [hcont, LinearMap.zero_apply, add_zero]
    exact scalar_section_comp f S T U c hc hp σ 0 (z.1 σ)
  · funext σ
    rw [LocalPullbacks.cochainOne_snd]
    exact mapOneAcross_comp_through
      (scalarTupleMap f T U σ) (scalarTupleMap_commutes f T U σ)
      (scalarTupleMap f S U σ) (scalarTupleMap_commutes f S U σ)
      (scalarTupleMap fS T US σ) (scalarTupleMap_commutes fS T US σ)
      ((L).sections σ 0) (scalar_section_comp f S T U c hc hp σ 0) (z.2 σ)

variable [Smooth f] [IsSeparated f] [Finite U.I₀]

/-- The ordinary comparison with the successive scalar scheme makes the
direct and successive scalar pullbacks on degree-one de Rham cohomology agree. -/
theorem schemePullbackH1_scalar_comp (z : H1 f U) :
    schemePullbackH1 (U := UST) (V := UT) c hc id (scalarAffineCover_comp_le f S T U c hp)
        (scalarPullbackH1 f T U z) =
      scalarPullbackH1 fS T US (scalarPullbackH1 f S U z) := by
  obtain ⟨z, rfl⟩ := (boundaries f U).mkQ_surjective z
  rw [scalarPullbackH1_class, scalarPullbackH1_class, scalarPullbackH1_class, schemePullbackH1,
    LocalPullbacks.pullbackH1_mk]
  apply congrArg ((boundaries fST UST).mkQ)
  apply Subtype.ext
  exact cochainOne_scalar_comp f S T U c hc hp z.val

end Langlands.AlgebraicGeometry.AffineCechDeRham
