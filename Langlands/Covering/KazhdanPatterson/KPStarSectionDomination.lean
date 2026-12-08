import Langlands.Covering.KazhdanPatterson.KPStarSectionMajorant
import Langlands.Covering.KazhdanPatterson.KPFlatWhittakerUnfolding
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatBorelExpansion

/-!
# Domination of the sum over the rational torus for spherical pure tensors

On the number field cover of Kazhdan and Patterson, let `f` be induced from a quasicharacter `ω'`
of `H̃_{*,𝔸} = kpAdelicLocalProduct D₀ H` extending `ω`, a pure tensor whose local factors are `1`
on the lifted levels outside a finite set `S` of places, and right invariant under the lifted
levels away from `S`. Then `∑_t ‖f(σ(diag t) x)‖`, over the rational torus modulo
`kpRationalPowerCenterTorus`, is bounded by a finite constant times the spherical weight with
exponents `l + ρ`; for the flat deformation `f_ν` the exponents are `l + Re ν + ρ`.
-/

noncomputable section

set_option autoImplicit false

universe u w

namespace Langlands.KazhdanPatterson

open Filter _root_.Topology Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight
open Langlands.Global.AdelicBlockDeterminantCharacter (parabolicHalfCharacter)
open NumberField KTheory
open NormalizedTwoCocycle.Extension (inl projection)
open scoped NNReal ENNReal Pointwise

attribute [local instance] trivialCoefficientAction

section General

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

/-- The places at which the local spherical identification for the family `H` is not available:
the places that are not tame, and the places `v` with `K̃_v ∩ H̃_v ⊄ H v`. -/
def kpStarExceptionalPlaces (H : ∀ v, Subgroup (D.localCocycle v).Extension) :
    Set (NumberFieldPlace K) :=
  {v | v ∉ kpNumberFieldTamePlaces (K := K) n ∨
    ¬ D.liftedLevel v ⊓ kpLocalTorusPreimage D v ≤ H v}

/-- For a family of local maximal commutative subgroups, `kpStarExceptionalPlaces` is finite. -/
theorem kpStarExceptionalPlaces_finite {H : ∀ v, Subgroup (D.localCocycle v).Extension}
    (hH : IsKPLocalMaximalAbelianFamily D H) : (kpStarExceptionalPlaces D H).Finite :=
  ((eventually_cofinite.mp (eventually_kpNumberFieldTamePlaces (K := K) n)).union
    (eventually_cofinite.mp hH.2.2.2)).subset fun _ hv => hv

/-- Left translation by `σ(diag t)` multiplies the flat deformation `f_ν` by the height of the
argument: the sum of the norms of `f_ν(σ(diag t) x)` is the weight `|·|^{Re ν}` of the projection of
`x` times `kpRationalTorusNormSum`. -/
theorem tsum_enorm_flatBorelFamily_eq (c : ℤ) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (f : D.cocycle.Extension → ℂ) (ν : Fin r → ℂ) (x : D.cocycle.Extension) :
    ∑' τ : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D c σ,
        ‖flatBorelFamily (kpNumberFieldAdelicProjection D) f ν
          (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out τ)) * x)‖ₑ =
      ENNReal.ofReal (iwasawaWeight K r (fun i => (ν i).re) (kpNumberFieldAdelicProjection D x)) *
        kpRationalTorusNormSum D c σ f x := by
  rw [kpRationalTorusNormSum, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun τ => ?_
  rw [flatBorelFamily_eq_borelIwasawaHeightCharacter, map_mul, hσ,
    borelIwasawaHeightCharacter_rational_mul _ _ (diagonalMatrixUnits_mem_singletons_parabolic _),
    enorm_mul, ← ofReal_norm, norm_borelIwasawaHeightCharacter]

end General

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
/-- **Domination of the sum over the rational torus.** Let `ω` be equal to `ε` on the coefficients,
with real exponent `l`, let `ω'` be a quasicharacter of `H̃_{*,𝔸}` restricting to `ω`, and let `f`
be induced from `ω'`, a pure tensor `∏ᶠ_v F_v` with `F_v = 1` on the lifted level for `v ∉ S`,
right invariant under the lifted levels away from `S`. Then `∑_t ‖f(σ(diag t) x)‖` over the
rational torus modulo `kpRationalPowerCenterTorus` is at most a finite constant times the
spherical weight with exponents `l + ρ`. -/
theorem exists_kpRationalTorusNormSum_le_of_pureTensor
    [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
    [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    {σ : RationalGL K r →* (D₀).cocycle.Extension}
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K r γ)
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} {l : Fin r → ℝ}
    {ε : rootsOfUnity n K →* ℂˣ} (hε : Function.Injective ε)
    (hωε : ∀ a, ω ⟨inl (D₀).cocycle a, inl_mem_kpPowerCenterPreimage D₀ c a⟩ = ε a)
    (hl : IsKPEisensteinExponent D₀ c ω l)
    {H : ∀ v, Subgroup ((D₀).localCocycle v).Extension} (hH : IsKPLocalMaximalAbelianFamily D₀ H)
    {hcH : kpPowerCenterPreimage D₀ c ≤ kpAdelicLocalProduct D₀ H}
    {hB : kpAdelicLocalProduct D₀ H ≤ borelPreimage (kpNumberFieldAdelicProjection D₀)}
    {ω' : kpAdelicLocalProduct D₀ H →* ℂˣ}
    (hω' : ∀ m : kpPowerCenterPreimage D₀ c, ω' ⟨m, hcH m.2⟩ = ω m)
    {f : (D₀).cocycle.Extension → ℂ}
    (hf : f ∈ (letI := (D₀).adelicTopology;
      borelInducedFunctions (kpNumberFieldAdelicProjection D₀)
        (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) (kpAdelicLocalProduct D₀ H) hB ω'))
    (S : Finset (NumberFieldPlace K)) (F : ∀ v, ((D₀).localCocycle v).Extension → ℂ)
    (hF1 : ∀ v ∉ S, ∀ k ∈ (D₀).liftedLevel v, F v k = 1)
    (hpure : ∀ x : (D₀).RestrictedLocalCovers, f ((D₀).coverMap x) = ∏ᶠ v, F v (x v))
    (hlevel : ∀ y ∈ (D₀).liftedLevelAway (S : Set (NumberFieldPlace K)),
      ∀ g, f (g * y) = f g) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ x : (D₀).cocycle.Extension,
      kpRationalTorusNormSum D₀ c σ f x ≤
        M * ENNReal.ofReal (iwasawaWeight K r (fun i => l i + borelRho r i)
          (kpNumberFieldAdelicProjection D₀ x)) := by
  classical
  let := (D₀).adelicTopology
  let p := kpNumberFieldAdelicProjection D₀
  let U := kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ
  by_cases hne : ∃ x₀ : (D₀).RestrictedLocalCovers, f ((D₀).coverMap x₀) ≠ 0
  swap
  · push Not at hne
    refine ⟨0, ENNReal.zero_ne_top, fun x => ?_⟩
    have h0 (e : (D₀).cocycle.Extension) : f e = 0 := by
      obtain ⟨x₀, rfl⟩ := (D₀).coverMap_surjective e
      exact hne x₀
    simp [kpRationalTorusNormSum, h0]
  obtain ⟨_, _, _, htor, hunip⟩ := (mem_borelInducedFunctions p U _ _ ω' f).mp hf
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
    rw [htor ⟨m, hcH m.2⟩ e, hω' m, hωε a,
      show borelHalfModulus p ⟨m, hB (hcH m.2)⟩ = 1 from hmod]
    simp
  have hEfin := kpStarExceptionalPlaces_finite D₀ hH
  let S' : Finset (NumberFieldPlace K) := S ∪ hEfin.toFinset
  have hS'S (v : NumberFieldPlace K) (hv : v ∉ S') : v ∉ S :=
    fun h => hv (Finset.mem_union_left _ h)
  have hS'E (v : NumberFieldPlace K) (hv : v ∉ S') : v ∉ kpStarExceptionalPlaces D₀ H :=
    fun h => hv (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr h))
  have htame (v : NumberFieldPlace K) (hv : v ∉ S') : v ∈ kpNumberFieldTamePlaces (K := K) n := by
    by_contra h
    exact hS'E v hv (Or.inl h)
  have hLH (v : NumberFieldPlace K) (hv : v ∉ S') :
      (D₀).liftedLevel v ⊓ kpLocalTorusPreimage D₀ v ≤ H v := by
    by_contra h
    exact hS'E v hv (Or.inr h)
  have hF (v : NumberFieldPlace K) (hv : v ∉ S') :
      F v = kpLocalSphericalVector D₀ hA v (H v) (kpLocalSphericalCharacter D₀ H hB ω' v) :=
    kpNumberField_eq_kpLocalSphericalVector_of_pureTensor hζ c hc ρ hJ s hs hcoeff hA H hH hB ω'
      ε hε (fun hab => U.lift hab) (fun hab => U.isUnipotentLift hab) f F
      (S : Set (NumberFieldPlace K)) S.finite_toSet hF1 hpure hne htor
      (fun hab X e => hunip hab X e) hgen hlevel v (htame v hv) (hS'S v hv) (hLH v hv)
  have hfin (C : Set (Ideles K)) (hC : IsCompact C) :
      (QuotientGroup.mk' (kpRationalPowerCenterTorus D₀ c σ) ''
        kpContributingRationalTuples D₀ σ f C).Finite :=
    finite_image_mk_kpRationalPowerCenterTorus_of_pureTensor hζ c hc ρ hJ s hs hcoeff hA hH
      (kpLocalSphericalCharacter D₀ H hB ω') S' htame hLH F
      (fun v hv => hF1 v (hS'S v hv)) hF hpure hσ hC
  exact exists_kpRationalTorusNormSum_le_iwasawaWeight D₀ c hcH hB hA hOpen hπ σ hσ hω' hl hf hfin

include hcoeff in
/-- **Domination for the flat deformation.** Under the hypotheses of
`exists_kpRationalTorusNormSum_le_of_pureTensor`, there is a finite constant `M` such that for
every `ν ∈ ℂʳ` the sum of `‖f_ν(σ(diag t) x)‖` over the rational torus modulo
`kpRationalPowerCenterTorus` is at most `M` times the spherical weight with exponents
`l + Re ν + ρ`, where `f_ν = flatBorelFamily p f ν`. -/
theorem exists_tsum_enorm_flatBorelFamily_le_of_pureTensor
    [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
    [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    {σ : RationalGL K r →* (D₀).cocycle.Extension}
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K r γ)
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} {l : Fin r → ℝ}
    {ε : rootsOfUnity n K →* ℂˣ} (hε : Function.Injective ε)
    (hωε : ∀ a, ω ⟨inl (D₀).cocycle a, inl_mem_kpPowerCenterPreimage D₀ c a⟩ = ε a)
    (hl : IsKPEisensteinExponent D₀ c ω l)
    {H : ∀ v, Subgroup ((D₀).localCocycle v).Extension} (hH : IsKPLocalMaximalAbelianFamily D₀ H)
    {hcH : kpPowerCenterPreimage D₀ c ≤ kpAdelicLocalProduct D₀ H}
    {hB : kpAdelicLocalProduct D₀ H ≤ borelPreimage (kpNumberFieldAdelicProjection D₀)}
    {ω' : kpAdelicLocalProduct D₀ H →* ℂˣ}
    (hω' : ∀ m : kpPowerCenterPreimage D₀ c, ω' ⟨m, hcH m.2⟩ = ω m)
    {f : (D₀).cocycle.Extension → ℂ}
    (hf : f ∈ (letI := (D₀).adelicTopology;
      borelInducedFunctions (kpNumberFieldAdelicProjection D₀)
        (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) (kpAdelicLocalProduct D₀ H) hB ω'))
    (S : Finset (NumberFieldPlace K)) (F : ∀ v, ((D₀).localCocycle v).Extension → ℂ)
    (hF1 : ∀ v ∉ S, ∀ k ∈ (D₀).liftedLevel v, F v k = 1)
    (hpure : ∀ x : (D₀).RestrictedLocalCovers, f ((D₀).coverMap x) = ∏ᶠ v, F v (x v))
    (hlevel : ∀ y ∈ (D₀).liftedLevelAway (S : Set (NumberFieldPlace K)),
      ∀ g, f (g * y) = f g) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ (ν : Fin r → ℂ) (x : (D₀).cocycle.Extension),
      ∑' τ : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D₀ c σ,
          ‖flatBorelFamily (kpNumberFieldAdelicProjection D₀) f ν
            (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out τ)) * x)‖ₑ ≤
        M * ENNReal.ofReal (iwasawaWeight K r (fun i => l i + (ν i).re + borelRho r i)
          (kpNumberFieldAdelicProjection D₀ x)) := by
  obtain ⟨M, hM, hbound⟩ := exists_kpRationalTorusNormSum_le_of_pureTensor hζ c hc ρ hJ s hs
    hcoeff hOpen hπ hA hσ hε hωε hl hH hω' hf S F hF1 hpure hlevel
  refine ⟨M, hM, fun ν x => ?_⟩
  rw [tsum_enorm_flatBorelFamily_eq D₀ c σ hσ f ν x]
  calc
    _ ≤ ENNReal.ofReal (iwasawaWeight K r (fun i => (ν i).re) (kpNumberFieldAdelicProjection D₀ x)) *
        (M * ENNReal.ofReal (iwasawaWeight K r (fun i => l i + borelRho r i)
          (kpNumberFieldAdelicProjection D₀ x))) := by
      gcongr
      exact hbound x
    _ = _ := by
      rw [mul_left_comm, ← ENNReal.ofReal_mul (iwasawaWeight_pos K r _ _).le,
        ← Langlands.Covering.GenuineAutomorphic.iwasawaWeight_add]
      congr 3
      funext i
      simp only [Pi.add_apply]
      ring

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
