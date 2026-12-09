import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerPlaceSetExpansionStatement
import Langlands.Covering.KazhdanPatterson.KPPlaceSetExpansionRegrouping
import Langlands.Covering.KazhdanPatterson.KPPlaceSetReferenceIntegral
import Langlands.Covering.KazhdanPatterson.KPStarSectionExchange
import Langlands.Covering.KazhdanPatterson.KPMaximalAbelianSphericalFactors
import Langlands.Covering.KazhdanPatterson.KPSectionAverageTorus

/-!
# Proof of the finite expansion of the Whittaker coefficient of the Eisenstein series

On the number field cover of `GL_r(𝔸_K)` built from the Hilbert symbol, the Whittaker coefficient
at `1` of the Eisenstein series of a flat family `f₀_ν` is the sum over the rational torus of the
Jacquet integrals of `f_ν` (`kpBorelWhittakerCoefficient_kpEisensteinSeries_eq_tsum_kpJacquetIntegral`).
For a finite set `S` of places containing the archimedean places, the places that are not tame or
where `H v` does not contain the integral torus, the places where `ψ` is ramified and the places
where the chosen lift of `σ(P_{w₀})⁻¹` leaves the lifted level, each Jacquet integral is a
coefficient independent of `f` times `Λ_S` at a representative of a coset of
`H̃_{*,𝔸}(S) \ H̃_𝔸(S)` (`kpJacquetIntegral_eq_mul_kpPlaceSetWhittakerIntegral_out`, with the
nonzero reference integral of `exists_kpPlaceSetSplitIntegral_ne_zero`), and the summable series
regroups into a finite sum over these cosets (`tsum_eq_finsum_tsum_ite_mul`).
-/

noncomputable section

set_option autoImplicit false

universe u

open Filter _root_.MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.GenuineAutomorphic

namespace Langlands.KazhdanPatterson

open Langlands.Global.PrimitiveAdelicHeight KTheory
open Langlands.Global.AdelicBlockDeterminantCharacter (parabolicHalfCharacter)
open NormalizedTwoCocycle.Extension (inl projection)
open scoped NNReal ENNReal

attribute [local instance] trivialCoefficientAction

namespace WeilHilbertSymbol

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

include hcoeff in
/-- **The finite expansion on the number field cover, for any rational lift.** On the number field
cover built from the Hilbert symbol, for every homomorphism `σ` lifting the rational embedding of
`GL_r(K)`, every injective `ε` and every additive Haar measure `μ` of covolume one on `𝔸_K`, the
expansion `KPEisensteinWhittakerPlaceSetExpansionProperties` holds. -/
theorem kpEisensteinWhittakerPlaceSetExpansionProperties_numberField
    [CompactSpace (AdeleQuotient K)]
    [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
    [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    (σ : RationalGL K r →* (D₀).cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K r γ)
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (μ : @Measure (Adeles K) (borel (Adeles K))) (hμ : IsCovolumeOneAdeleHaar μ) :
    KPEisensteinWhittakerPlaceSetExpansionProperties D₀ c hOpen hπ hA σ hσ ε μ := by
  classical
  intro ω l hω hl H hH hcH hB ω' hω' ψ hψ hψK hψ1
  let := (D₀).adelicTopology
  let p := kpNumberFieldAdelicProjection D₀
  let U := kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ
  have hT : kpAdelicLocalProduct D₀ H ≤ borelTorusPreimage (kpNumberFieldAdelicProjection D₀) :=
    fun _ h => kpAdelicLocalProduct_le_kpAdelicTorusPreimage D₀ H hH.1 h
  -- the finite set `S₀`
  obtain ⟨xb, hxb⟩ := (D₀).coverMap_surjective
    (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹
  obtain ⟨Tψ, hTψ⟩ := exists_finset_addChar_eq_one_of_mem_kpAwayIntegralZeroAdeles ψ hψ
  have hEfin := kpStarExceptionalPlaces_finite D₀ hH
  have hxbfin : {v | ¬ xb v ∈ (D₀).liftedLevel v}.Finite :=
    Filter.eventually_cofinite.mp xb.eventually
  let Sinf : Finset (NumberFieldPlace K) :=
    Finset.univ.image fun w : NumberField.InfinitePlace K => (Sum.inr w : NumberFieldPlace K)
  refine ⟨Sinf ∪ hEfin.toFinset ∪ Tψ ∪ hxbfin.toFinset, fun S hS => ?_⟩
  have hSinf : ∀ w : NumberField.InfinitePlace K, (Sum.inr w : NumberFieldPlace K) ∈ S :=
    fun w => hS (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ w)))))
  have hSE (v : NumberFieldPlace K) (hv : v ∉ S) : v ∉ kpStarExceptionalPlaces D₀ H :=
    fun h => hv (hS (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      ((Set.Finite.mem_toFinset _).mpr h)))))
  have hSt (v : NumberFieldPlace K) (hv : v ∉ S) : v ∈ kpNumberFieldTamePlaces (K := K) n := by
    by_contra h
    exact hSE v hv (Or.inl h)
  have hLH (v : NumberFieldPlace K) (hv : v ∉ S) :
      (D₀).liftedLevel v ⊓ kpLocalTorusPreimage D₀ v ≤ H v := by
    by_contra h
    exact hSE v hv (Or.inr h)
  have hψS : ∀ x ∈ kpAwayIntegralZeroAdeles (S : Set (NumberFieldPlace K)), ψ x = 1 :=
    fun x hx => hTψ x (kpAwayIntegralZeroAdeles_anti
      (fun v (hv : v ∈ (Tψ : Set (NumberFieldPlace K))) =>
        Finset.mem_coe.mpr (hS (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_coe.mp hv))))) hx)
  have hxbS (v : NumberFieldPlace K) (hv : v ∉ S) : xb v ∈ (D₀).liftedLevel v := by
    by_contra h
    exact hv (hS (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr h)))
  have hQfin : Finite (KPPlaceSetTorusCosets D₀ H S) := finite_kpPlaceSetTorusCosets D₀ hH hA S hLH
  refine ⟨hQfin, fun ν hν => ?_⟩
  -- local factors outside `S`, independent of the section
  let Φs : ∀ v, ((D₀).localCocycle v).Extension → ℂ := fun v =>
    kpLocalSphericalVector D₀ hA v (H v) (kpLocalSphericalCharacter D₀ H hB ω' v)
  let Φ : ∀ v, ((D₀).localCocycle v).Extension → ℂ := fun v =>
    if ∀ k ∈ (D₀).liftedLevel v, Φs v k = 1 then Φs v else fun _ => 1
  have hΦ1 : ∀ v ∉ S, ∀ k ∈ (D₀).liftedLevel v, Φ v k = 1 := by
    intro v _ k hk
    simp only [Φ]
    split_ifs with h
    · exact h k hk
    · rfl
  -- the reference integral
  obtain ⟨a', ha'⟩ := exists_kpPlaceSetSplitIntegral_ne_zero D₀ hA Φ μ hμ.1 hSt hSinf hΦ1 ν ψ
    hψS xb hxbS
  -- representatives of the rational torus classes
  have hxτ (τ : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D₀ c σ) :
      ∃ x : (D₀).RestrictedLocalCovers, (D₀).coverMap x =
        σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out τ)) :=
    (D₀).coverMap_surjective _
  choose x hx using hxτ
  have hxT (τ : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D₀ c σ) (v : NumberFieldPlace K) :
      x τ v ∈ kpLocalTorusPreimage D₀ v :=
    (coverMap_mem_kpAdelicTorusPreimage_iff D₀ (x τ)).mp
      (by rw [hx τ]; exact rational_mem_kpAdelicTorusPreimage D₀ σ hσ _) v
  let γ : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D₀ c σ → ℂ := fun τ =>
    kpPlaceSetSplitIntegral μ (S : Set (NumberFieldPlace K)) a'
        (kpAwayWhittakerFactor D₀ hA Φ (S : Set (NumberFieldPlace K)) ν ψ (x τ * xb)) /
      kpPlaceSetSplitIntegral μ (S : Set (NumberFieldPlace K)) a'
        (Set.indicator {Z | (D₀).coverMap (kpWeylUnipotentFamily D₀ hA Z) ∈ kpPlaceSetCover D₀ S}
          (kpAwayWhittakerFactor D₀ hA Φ (S : Set (NumberFieldPlace K)) ν ψ xb)) *
      kpStarTranslationFactor D₀ hB hT ω' ν S
        ((D₀).coverMap ((D₀).restrictIn (S : Set (NumberFieldPlace K)) (x τ)))
  let q : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D₀ c σ → KPPlaceSetTorusCosets D₀ H S :=
    fun τ => kpPlaceSetCosetOf D₀ H S
      ((D₀).coverMap ((D₀).restrictIn (S : Set (NumberFieldPlace K)) (x τ)))
  refine ⟨fun q' => ∑' τ, if q τ = q' then γ τ else 0, ?_⟩
  intro f₀ hf₀ f hf hsum hpureEx hlevel
  obtain ⟨F, hF1, hpure⟩ := hpureEx
  obtain ⟨-, hW⟩ := kpBorelWhittakerCoefficient_kpEisensteinSeries_eq_tsum_kpJacquetIntegral hζ c
    hc ρ hJ s hs hcoeff hOpen hπ hA hσ μ hμ hε hω hl hH (hcH := hcH) hω'.2.1 hf₀ hf hsum S F hF1 hpure hlevel hν
    ψ hψ hψK hψ1
  -- summability of the Jacquet integrals
  have := numberField_countable K
  have : Countable Kˣ := Function.Injective.countable fun _ _ h => Units.ext h
  have : Countable ((Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D₀ c σ) :=
    (QuotientGroup.mk_surjective (s := kpRationalPowerCenterTorus D₀ c σ)).countable
  obtain ⟨M, hM, hbound⟩ := exists_tsum_enorm_flatBorelFamily_le_of_pureTensor hζ c hc ρ hJ s hs
    hcoeff hOpen hπ hA hσ hε hω.2.1 hl hH (hcH := hcH) hω'.2.1 hf S F hF1 hpure hlevel
  have hp : Continuous (kpNumberFieldAdelicProjection D₀) :=
    kpNumberFieldAdelicProjection_continuous D₀ hOpen hπ
  have hFc : Continuous (flatBorelFamily (kpNumberFieldAdelicProjection D₀) f ν) := by
    have h := (continuous_flatBorelFamily hp hf.1).comp'
      (Continuous.prodMk_right (Y := (D₀).cocycle.Extension) ν)
    exact h
  have hJsum := summable_kpJacquetIntegral D₀ hOpen hπ hA σ hσ μ hμ hν ψ hψ hFc
    (fun τ : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D₀ c σ =>
      σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out τ)))
    ⟨M, hM, fun x => hbound ν x⟩
  rw [hW]
  refine tsum_eq_finsum_tsum_ite_mul hJsum fun τ => ?_
  -- each Jacquet integral is a coefficient times `Λ_S` at a coset representative
  by_cases hne : ∃ x₀ : (D₀).RestrictedLocalCovers, f ((D₀).coverMap x₀) ≠ 0
  · obtain ⟨_, _, _, htor, hunip⟩ := (mem_borelInducedFunctions p U _ _ ω' f).mp hf
    have hgen (a : rootsOfUnity n K) (e : (D₀).cocycle.Extension) :
        f (inl (D₀).cocycle a * e) = (ε a : ℂ) * f e := by
      let m : kpPowerCenterPreimage D₀ c :=
        ⟨inl (D₀).cocycle a, inl_mem_kpPowerCenterPreimage D₀ c a⟩
      let mB : borelPreimage p := ⟨m, hB (hcH m.2)⟩
      have hm : p.subgroupComap _ mB = 1 := Subtype.ext (kpNumberFieldAdelicProjection_inl D₀ a)
      have hmod : borelHalfModulus p mB = 1 := by
        change (parabolicHalfCharacter K (BlockShape.singletons r)).toMonoidHom
          (p.subgroupComap _ mB) = 1
        rw [hm, map_one]
      change f ((m : (D₀).cocycle.Extension) * e) = _
      rw [htor ⟨m, hcH m.2⟩ e, hω'.2.1 m, hω.2.1 a,
        show borelHalfModulus p ⟨m, hB (hcH m.2)⟩ = 1 from hmod]
      simp
    have hFΦ (v : NumberFieldPlace K) (hv : v ∉ S) : F v = Φ v := by
      have hsph : F v = Φs v :=
        kpNumberField_eq_kpLocalSphericalVector_of_pureTensor hζ c hc ρ hJ s hs hcoeff hA H hH hB
          ω' ε hε (fun hab => U.lift hab) (fun hab => U.isUnipotentLift hab) f F
          (S : Set (NumberFieldPlace K)) S.finite_toSet hF1 hpure hne htor
          (fun hab X e => hunip hab X e) hgen hlevel v (hSt v hv) hv (hLH v hv)
      have hcond : ∀ k ∈ (D₀).liftedLevel v, Φs v k = 1 := fun k hk => hsph ▸ hF1 v hv k hk
      have hΦv : Φ v = Φs v := ite_eq_left_iff.mpr fun h => absurd hcond h
      rw [hΦv]
      exact hsph
    rw [← hx τ]
    exact kpJacquetIntegral_eq_mul_kpPlaceSetWhittakerIntegral_out D₀ hOpen hπ hA σ hσ μ Φ hμ.1
      hB hT ω' hSt hSinf f F hF1 hpure hFΦ hf.2.2.2 ν ψ (x τ) xb (hxT τ) hxb a' ha'
  · push Not at hne
    have h0 : flatBorelFamily (kpNumberFieldAdelicProjection D₀) f ν = fun _ => 0 := by
      funext e
      obtain ⟨x₀, rfl⟩ := (D₀).coverMap_surjective e
      simp [flatBorelFamily, hne x₀]
    rw [h0]
    simp [kpJacquetIntegral, kpJacquetIntegrand, kpPlaceSetWhittakerIntegral]

end WeilHilbertSymbol

/-- **The finite expansion of the Whittaker coefficient of the Eisenstein series** in its range of
absolute convergence, on the number field cover built from the Hilbert symbol
(`KPEisensteinWhittakerPlaceSetExpansionStatement`). -/
theorem kpEisensteinWhittakerPlaceSetExpansion :
    KPEisensteinWhittakerPlaceSetExpansionStatement.{u} := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε μ hε hμ
  exact WeilHilbertSymbol.kpEisensteinWhittakerPlaceSetExpansionProperties_numberField hζ c hc ρ hJ
    s hs hcoeff hOpen hπ _ _
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
    ε hε μ hμ

end Langlands.KazhdanPatterson
