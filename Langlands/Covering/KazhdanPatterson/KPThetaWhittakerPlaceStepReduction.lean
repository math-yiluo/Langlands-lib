import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceStepStatement
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceFibreStatement
import Langlands.Covering.KazhdanPatterson.KPPlaceSetTorusCosets

/-!
# The one-place step from the fibre identity

This module proves that the fibre identity `KPThetaWhittakerPlaceFibreStatement` implies the
one-place step `KPThetaWhittakerPlaceStepStatement` of the coefficient functions of Kazhdan and
Patterson (*Metaplectic forms*, p. 119, with the factor `T_v` of p. 419 of their *Corrections*).

* `kpPlaceSetWhittakerIntegral_mul_left`: for `f` satisfying the left transformation law
  `IsBorelInducedLaw` of `𝓕_*(ω')`, left translation of the argument of the Jacquet integral
  `Λ_S(·, f)` by `h ∈ H̃_{*,𝔸}` multiplies it by `ω'(h) δ_B^{1/2}(h)`;
* `kpThetaWhittakerPlaceStepProperties_of_fibre` and `kpThetaWhittakerPlaceStepStatement_of_fibre`:
  the reduction.

For a coefficient function `c_{S ∪ {v}}` at `S ∪ {v}`, the function `T_v c_{S ∪ {v}}` restricted to
`H̃_𝔸(S)` vanishes off `H̃_𝔸(S)` and inherits the transformation law of `c_{S ∪ {v}}` under
`H̃_{*,𝔸}(S) ⊆ H̃_{*,𝔸}(S ∪ {v})`. A pure tensor spherical outside `S` is one spherical outside
`S ∪ {v}`, so the Whittaker coefficient of `θ(f₀)` is the sum of `c_{S ∪ {v}}(y) Λ_{S ∪ {v}}(y, f)`
over `H̃_{*,𝔸}(S ∪ {v}) \ H̃_𝔸(S ∪ {v})`. This summand is constant on the cosets
`H̃_{*,𝔸}(S ∪ {v}) y`: the factor `(ω'(h) δ_B^{1/2}(h))⁻¹` of `c_{S ∪ {v}}` cancels the factor
`ω'(h) δ_B^{1/2}(h)` of `Λ_{S ∪ {v}}`. When `S` contains the finitely many places where the lifted
level meets `H̃_w` outside `H w`, `finsum_kpPlaceSetTorusCosets_insert` splits the sum into the sum
over `η ∈ H̃_{*,𝔸}(S) \ H̃_𝔸(S)` of the sums over the fibres `H v \ H̃_v`, and the fibre identity
turns the sum over the fibre above `η` into `T_v c_{S ∪ {v}}(η) Λ_S(η, f)`.
-/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v w

section Jacquet

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  [TopologicalSpace E] {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

/-- For `f` satisfying the left transformation law `IsBorelInducedLaw` for the character `χ` of
`M`, left translation of the argument of the Jacquet integral by `m ∈ M` multiplies it by
`χ(m) δ_B^{1/2}(m)`. -/
theorem kpPlaceSetWhittakerIntegral_mul_left (U : UnipotentLiftFamily p s)
    (μ : @Measure (Adeles K) (borel (Adeles K))) (ψ : AddChar (Adeles K) Circle) (G : Set E)
    {M : Subgroup E} {hM : M ≤ borelPreimage p} {χ : M →* ℂˣ} {f : E → ℂ}
    (hf : IsBorelInducedLaw p U M hM χ f) (m : M) (η : E) :
    kpPlaceSetWhittakerIntegral U μ ψ G f ((m : E) * η) =
      ((χ m : ℂ) * (borelHalfModulus p ⟨m, hM m.2⟩ : ℂ)) *
        kpPlaceSetWhittakerIntegral U μ ψ G f η := by
  let _ : MeasurableSpace (Adeles K) := borel _
  unfold kpPlaceSetWhittakerIntegral
  rw [← integral_const_mul]
  congr 1
  funext Y
  simp only [mul_assoc]
  rw [hf.1 m]
  ring

end Jacquet

section PlaceStep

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

open Classical in
/-- The fibre identity `KPThetaWhittakerPlaceFibreProperties` implies the one-place step
`KPThetaWhittakerPlaceStepProperties`. -/
theorem kpThetaWhittakerPlaceStepProperties_of_fibre
    (hfib : KPThetaWhittakerPlaceFibreProperties D c hOpen hπ hA σ hσ ε μ) :
    KPThetaWhittakerPlaceStepProperties D c hOpen hπ hA σ hσ ε μ := by
  intro ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmero θ hθ H hH hc hB ω' hω' ψ hψc hψK hψ
  obtain ⟨S₀, hS₀⟩ :=
    hfib ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmero θ hθ H hH hc hB ω' hω' ψ hψc hψK hψ
  have hfin : {w | ¬ (D.liftedLevel w ⊓ kpLocalTorusPreimage D w ≤ H w)}.Finite :=
    Filter.eventually_cofinite.mp hH.2.2.2
  refine ⟨S₀ ∪ hfin.toFinset, fun S hS v hv cS' hcS' => ?_⟩
  have hS₀S : S₀ ⊆ S := fun w hw => hS (Finset.mem_union_left _ hw)
  have hlevS : ∀ w ∉ S, D.liftedLevel w ⊓ kpLocalTorusPreimage D w ≤ H w := fun w hw => by
    by_contra hne
    exact hw (hS (Finset.mem_union_right _ (hfin.mem_toFinset.mpr hne)))
  have hsub : kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S ≤
      kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D (insert v S) :=
    inf_le_inf_left _ (kpPlaceSetCover_mono D (Finset.subset_insert v S))
  obtain ⟨hc1, hc2, hc3⟩ := hcS'
  refine ⟨fun η hη => Set.indicator_of_notMem hη _, fun h η hh hη => ?_, ?_⟩
  · have hhη : (h : D.cocycle.Extension) * η ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S :=
      Subgroup.mul_mem _ ⟨kpAdelicLocalProduct_le_kpAdelicTorusPreimage D H hH.1 h.2, hh⟩ hη
    rw [Set.indicator_of_mem hhη, Set.indicator_of_mem hη,
      hc2 h η (kpPlaceSetCover_mono D (Finset.subset_insert v S) hh) (hsub hη)]
    ring
  · intro f₀ hf₀ f hf hsum hpure hinv
    have hpure' : ∃ F : ∀ v, (D.localCocycle v).Extension → ℂ,
        (∀ w ∉ insert v S, ∀ k ∈ D.liftedLevel w, F w k = 1) ∧
          ∀ x : D.RestrictedLocalCovers, f (D.coverMap x) = ∏ᶠ w, F w (x w) := by
      obtain ⟨F, hF1, hF2⟩ := hpure
      exact ⟨F, fun w hw => hF1 w fun h => hw (Finset.mem_insert_of_mem h), hF2⟩
    have hinv' : ∀ y ∈ D.liftedLevelAway ((insert v S : Finset _) : Set (NumberFieldPlace K)),
        ∀ g : D.cocycle.Extension, f (g * y) = f g := by
      intro y hy g
      obtain ⟨x, hx1, hx2, rfl⟩ := D.mem_liftedLevelAway_iff.mp hy
      exact hinv _ (D.mem_liftedLevelAway_iff.mpr
        ⟨x, hx1, fun i hi => hx2 i (by simp [Finset.mem_coe.mp hi]), rfl⟩) g
    have hlaw := hf.2.2.2
    rw [hc3 f₀ hf₀ f hf hsum hpure' hinv']
    let _ := D.adelicTopology
    refine (finsum_kpPlaceSetTorusCosets_insert D hH hA hv hlevS
      (fun y => cS' y * kpPlaceSetWhittakerIntegral
        (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
        (kpPlaceSetCover D (insert v S) : Set D.cocycle.Extension) f y) ?_).trans ?_
    · intro y hy y' hy' hyy
      let h : kpAdelicLocalProduct D H := ⟨y' * y⁻¹, hyy⟩
      have hy'eq : y' = (h : D.cocycle.Extension) * y := by
        change y' = y' * y⁻¹ * y
        rw [inv_mul_cancel_right]
      have hhS : (h : D.cocycle.Extension) ∈ kpPlaceSetCover D (insert v S) :=
        (kpPlaceSetCover D _).mul_mem hy'.2 ((kpPlaceSetCover D _).inv_mem hy.2)
      have hne : (ω' h : ℂ) * (borelHalfModulus (kpNumberFieldAdelicProjection D)
          ⟨h, hB h.2⟩ : ℂ) ≠ 0 := mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
      rw [hy'eq, hc2 h y hhS hy, kpPlaceSetWhittakerIntegral_mul_left _ _ _ _ hlaw h y]
      field_simp
    · refine finsum_congr fun q => ?_
      rw [hS₀ S hS₀S v hv cS' ⟨hc1, hc2, hc3⟩ f hf ⟨hpure, hinv⟩ (Quotient.out q).1
        (Quotient.out q).2, Set.indicator_of_mem (Quotient.out q).2]

end PlaceStep

/-- The fibre identity `KPThetaWhittakerPlaceFibreStatement` implies the one-place step
`KPThetaWhittakerPlaceStepStatement`. -/
theorem kpThetaWhittakerPlaceStepStatement_of_fibre
    (hfib : KPThetaWhittakerPlaceFibreStatement.{u}) : KPThetaWhittakerPlaceStepStatement.{u} := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε μ hε hμ
  exact kpThetaWhittakerPlaceStepProperties_of_fibre _ _ _ _ _ _ _ _ _
    (hfib K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε μ hε hμ)

end Langlands.KazhdanPatterson
