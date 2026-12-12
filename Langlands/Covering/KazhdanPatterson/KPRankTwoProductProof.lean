import Langlands.Covering.KazhdanPatterson.KPRankTwoProductCoordinates
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerUniformReduction

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.RankTwoProduct

open Filter _root_.MeasureTheory Langlands.Global Langlands.GeneralLinear KTheory
open Langlands.Covering.GenuineAutomorphic Langlands.Automorphic
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
variable (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) 2) (rootsOfUnity n K))

local notation "P" => kpNumberFieldAdelicProjection D
local notation "E" => D.cocycle.Extension

theorem family_eq [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1) {s : RationalGL K 2 →* E}
    (U₁ U₂ : letI := D.adelicTopology; UnipotentLiftFamily P s) : U₁ = U₂ := by
  let := D.adelicTopology
  have he : @U₁.lift = @U₂.lift := by
    funext a b hab
    exact UnipotentLiftFamily.lift_eq (kpNumberFieldAdelicProjection_ker_commute D)
      (Nat.pos_of_neZero n) (kpNumberFieldAdelicProjection_ker_pow D hA) U₁ U₂ hab
  cases U₁
  cases U₂
  dsimp only at he
  cases he
  rfl

set_option maxHeartbeats 1200000 in
theorem productAt [CompactSpace (AdeleQuotient K)]
    (σ : {lift : RationalGL K 2 →* E // ∀ γ, P (lift γ) = AdelicGL.rational K 2 γ})
    (ε : rootsOfUnity n K →* ℂˣ) (hd : TameCenter D)
    (hle : torusScalarPowerSubgroup (U := Kˣ) 0 n 2 ≤ kpRationalPowerCenterTorus D 0 σ.val)
    (hε : Function.Injective ε) : KPRankTwoEisensteinWhittakerProductAt D σ ε := by
  intro _ _ hOpen hπ hA U ψ hψ hψK hψ1 u hu w₀ hw hwlev μ hμ hμ1 y hy
  let := D.adelicTopology
  have := D.adelic_isTopologicalGroup hOpen
  have hU := family_eq D hA U (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ.val hA σ.property)
  subst U
  let : MeasurableSpace (Adeles K) := borel _
  obtain ⟨m, hm⟩ := exists_isCovolumeOneAdeleHaar K
  have : m.IsAddHaarMeasure := hm.1
  obtain ⟨d,hd0,hl⟩ := exists_tendsto m μ hμ1
  let w : D.RestrictedLocalCovers := ⟨w₀,hwlev⟩
  obtain ⟨a,ha⟩ := weyl_scalar D σ.property w hw
  refine ⟨(ε a : ℂ) * d, mul_ne_zero (ε a).ne_zero hd0, ?_⟩
  intro S ω l hω hexp hc hB ωStar hωStar f₀ hf₀ f hf hsum T hlevel ν hν φ hn hF1 hpure x
  obtain ⟨hb,hfgen⟩ := bound_flat D hOpen hπ hA σ.val σ.property hd hle hε hω hexp S
    (hc := hc) hωStar.2.1 hf T hlevel ν
  have hG : Continuous (flatBorelFamily P f ν) := by
    have h := (continuous_flatBorelFamily (kpNumberFieldAdelicProjection_continuous D hOpen hπ)
      hf.1).comp' (Continuous.prodMk_right (Y := E) ν)
    exact h
  have hgen (g : E) : flatBorelFamily P f ν (inl D.cocycle a * g) =
      (ε a : ℂ) * flatBorelFamily P f ν g := by
    rw [flatBorelFamily_eq_borelIwasawaHeightCharacter,
      flatBorelFamily_eq_borelIwasawaHeightCharacter, map_mul, kpNumberFieldAdelicProjection_inl,
      one_mul, hfgen]
    ring
  have hφ : Normalized D φ := by
    have ht : ∀ᶠ v in cofinite, v ∉ T := by simp [eventually_cofinite]
    exact ht.mono (fun v hv => hF1 v hv)
  have hprod (γ : Fin 2 → Kˣ) := combine D hA
    (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ.val hA σ.property) u ψ φ (y γ) w x m μ
    hOpen hu hψ hφ hn hpure a ha (ε a : ℂ) (ε a).ne_zero hgen hd0 hl hG (fun z => by
      rw [hy]
      exact integrable_jacquet D hOpen hπ hA σ.val σ.property m hm hν ψ hψ hG hb (D.coverMap z) γ)
  refine ⟨fun γ => (hprod γ).1, ?_⟩
  rw [exchange D hOpen hπ hA σ.val σ.property m hm hω hexp hf₀ hsum hν hG hb ψ hψ hψK hψ1
    (D.coverMap x), ← tsum_mul_left]
  refine tsum_congr fun q => ?_
  have ht := (hprod (Quotient.out q)).2
  rw [hy] at ht
  exact ht

end Langlands.KazhdanPatterson.RankTwoProduct

namespace Langlands.KazhdanPatterson

universe u

theorem kpRankTwoEisensteinWhittakerProductStatement :
    KPRankTwoEisensteinWhittakerProductStatement.{u} := by
  intro K _ _ _ n _ hζ hc ρ J hJ s hs hcoeff hTor ε hε
  apply RankTwoProduct.productAt
  · exact fun v hv x hx hcomm => WeilHilbertSymbol.kpLocalTameTorus_decomposition_of_commutes
      hζ 0 hc ρ hJ s hs hcoeff v hv hx hcomm
  · exact WeilHilbertSymbol.torusScalarPowerSubgroup_le_kpRationalPowerCenterTorus hζ 0 hc ρ hJ s hs
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 hc ρ hJ s hs hcoeff hTor)
  · exact hε

end Langlands.KazhdanPatterson
