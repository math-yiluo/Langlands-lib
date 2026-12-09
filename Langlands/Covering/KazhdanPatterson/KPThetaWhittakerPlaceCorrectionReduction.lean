import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceRelationsStatement
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceCorrectionStatement
import Langlands.Covering.KazhdanPatterson.KPPlaceSetTorusCosets

/-!
# The Corrections identity from the local identity and the relations `(*)`

This module proves that the local identity `KPLocalExceptionalSphericalWhittakerStatement`
(Theorem I.4.2 of Kazhdan and Patterson at `h = 1` with Proposition I.2.4) and the relations
`KPThetaWhittakerPlaceRelationsStatement` (the relations `(*)` of p. 119 at an added place) together
imply the identity `KPThetaWhittakerPlaceCorrectionStatement` of the *Corrections*, p. 419.

* `kpThetaWhittakerPlaceCorrectionProperties_of_relations` and
  `kpThetaWhittakerPlaceCorrectionStatement_of_relations`: the reduction.

Take `S₀` the union of the sets `S₀` of the two statements and of the finitely many places `v` at
which the lifted level meets `H̃_v` outside `H v` (the last condition of
`IsKPLocalMaximalAbelianFamily`). For `S ⊇ S₀`, `v ∉ S`, a coefficient function `c'` at `S ∪ {v}`
and `η ∈ H̃_𝔸(S)`, put `c_v(u) = c'(η ι_v(u))`. The relations give the kernel condition
`IsKPLocalLongKernelCoefficient` for `c_v`. For `m ∈ H v` and `u ∈ H̃_v`, `η` commutes with `ι_v(m)`
(`commute_localEmbedding_of_mem_kpPlaceSetTorus`), so
`c_v(m u) = c'(ι_v(m) η ι_v(u)) = (ω'(ι_v m) δ^{1/2}(ι_v m))⁻¹ c'(η ι_v(u)) = χ_v(m)⁻¹ c_v(u)` by the
transformation law of the coefficient function at `S ∪ {v}`, applied to `ι_v(m)` and
`η ι_v(u) ∈ H̃_𝔸(S ∪ {v})` (`localEmbedding_mem_kpPlaceSetTorus`, `kpPlaceSetCover_mono`), with
`χ_v = kpLocalSphericalCharacter D H hB ω' v` (`coe_kpLocalSphericalCharacter`). The local identity
then gives `∑_u c_v(u) J_v(u) = T_v c_v(1) = T_v c'(η)`.
-/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v w

section PlaceCorrection

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {r : ℕ} {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- The local identity and the relations `(*)` at an added place imply the Corrections identity,
on the cover given by `D`. -/
theorem kpThetaWhittakerPlaceCorrectionProperties_of_relations
    (hloc : KPLocalExceptionalSphericalWhittakerProperties D c hA σ ε)
    (hrel : KPThetaWhittakerPlaceRelationsProperties D c hOpen hπ hA σ hσ ε μ) :
    KPThetaWhittakerPlaceCorrectionProperties D c hOpen hπ hA σ hσ ε μ := by
  classical
  intro ω l hω hl hex χ hχ Λ hΛ Eis U hEis hmero θ hθ H hH hc hB ω' hω' ψ hψc hψK hψ1
  obtain ⟨S₁, hS₁⟩ := hloc ω l hω hl hex H hH hc hB ω' hω' ψ hψc hψK hψ1
  obtain ⟨S₂, hS₂⟩ :=
    hrel ω l hω hl hex χ hχ Λ hΛ Eis U hEis hmero θ hθ H hH hc hB ω' hω' ψ hψc hψK hψ1
  have hfin := eventually_cofinite.mp hH.2.2.2
  refine ⟨S₁ ∪ S₂ ∪ hfin.toFinset, fun S hS v hv cS' hcS' μv hμv η hη => ?_⟩
  have hv₁ : v ∉ S₁ := fun h => hv (hS (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have hlev : D.liftedLevel v ⊓ kpLocalTorusPreimage D v ≤ H v := by
    by_contra h
    exact hv (hS (Finset.mem_union_right _ (hfin.mem_toFinset.mpr h)))
  have hrelv := hS₂ S ((Finset.subset_union_right.trans Finset.subset_union_left).trans hS) v hv
    cS' hcS' μv hμv η hη
  have hη' : η ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D (insert v S) :=
    ⟨hη.1, kpPlaceSetCover_mono D (fun x hx => Finset.mem_insert_of_mem hx) hη.2⟩
  have hlaw : ∀ (m : H v) (u : (D.localCocycle v).Extension), u ∈ kpLocalTorusPreimage D v →
      cS' (η * D.localEmbedding v ((m : (D.localCocycle v).Extension) * u)) =
        ((kpLocalSphericalCharacter D H hB ω' v m : ℂˣ) : ℂ)⁻¹ *
          cS' (η * D.localEmbedding v u) := by
    intro m u hu
    have hm := localEmbedding_mem_kpPlaceSetTorus D (Finset.mem_insert_self v S) (hH.1 v m.2)
    have hy : η * D.localEmbedding v u ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D (insert v S) :=
      mul_mem hη' (localEmbedding_mem_kpPlaceSetTorus D (Finset.mem_insert_self v S) hu)
    have hcomm := commute_localEmbedding_of_mem_kpPlaceSetTorus D hH hv hlev hη m.2
    have h₂ := hcS'.2.1 (kpLocalSubgroupEmbedding D H v m) (η * D.localEmbedding v u) hm.2 hy
    calc cS' (η * D.localEmbedding v ((m : (D.localCocycle v).Extension) * u))
        = cS' ((kpLocalSubgroupEmbedding D H v m : D.cocycle.Extension) *
            (η * D.localEmbedding v u)) := by
          rw [map_mul, ← mul_assoc, hcomm, mul_assoc]
          rfl
      _ = _ := h₂
      _ = _ := by rw [coe_kpLocalSphericalCharacter]
  have key := hS₁ v hv₁ μv hμv (fun u => cS' (η * D.localEmbedding v u)) hlaw hrelv
  simpa only [map_one, mul_one] using key

end PlaceCorrection

/-- The local identity `KPLocalExceptionalSphericalWhittakerStatement` and the relations
`KPThetaWhittakerPlaceRelationsStatement` imply the Corrections identity
`KPThetaWhittakerPlaceCorrectionStatement`. -/
theorem kpThetaWhittakerPlaceCorrectionStatement_of_relations
    (hloc : KPLocalExceptionalSphericalWhittakerStatement.{u})
    (hrel : KPThetaWhittakerPlaceRelationsStatement.{u}) :
    KPThetaWhittakerPlaceCorrectionStatement.{u} := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε μ hε hμ
  exact kpThetaWhittakerPlaceCorrectionProperties_of_relations _ _ _ _ _ _ _ _ _
    (hloc K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hrel K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε μ hε hμ)

end Langlands.KazhdanPatterson
