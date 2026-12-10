import Langlands.Covering.KazhdanPatterson.KPPlaceHeightFactorization
import Langlands.Covering.KazhdanPatterson.KPAdelicSphericalIntertwiningFactors
import Langlands.Covering.KazhdanPatterson.KPMaximalAbelianSphericalFactors
import Langlands.Covering.GenuineBorelCompactIntertwining

/-! # Tame long intertwining factors of a flat pure tensor -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter NumberField Langlands.Global Langlands.GeneralLinear
open GlobalClassFieldTheory.Reciprocity Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u w

section LocalFactor

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

/-- The factor at one place of the flat deformation of an adelic pure tensor. -/
def kpFlatLocalTensorFactor (F : ∀ v, (D.localCocycle v).Extension → ℂ) (ν : Fin r → ℂ)
    (v : KTheory.NumberFieldPlace K) (z : (D.localCocycle v).Extension) : ℂ :=
  kpLocalEmbeddedIwasawaHeight D v ν z * F v z

end LocalFactor

section Tame

open _root_.MeasureTheory

set_option hygiene false in
local notation "V" => KTheory.NumberFieldPlace K

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : V, (typeASteinbergProjection (m + 1) (KTheory.placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup (m + 1) (KTheory.placeCompletion K v)))
  (ρ : ∀ v : V, (typeASteinbergProjection (m + 1) (KTheory.placeCompletion K v)).ker →*
    rootsOfUnity n K)
  {J : ∀ v : V, Subgroup (Matrix.SpecialLinearGroup (Fin (m + 1 + 1))
    (KTheory.placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (m + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : V, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : V) (α : TypeARoot (m + 1 + 1)) (a b : (KTheory.placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "p" => kpNumberFieldAdelicProjection D₀

set_option hygiene false in
local notation "hA" => (fun a : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K (m + 1) →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K (m + 1) γ)

set_option hygiene false in
local notation "U" => kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ

local notation "places(" S ")" => Finset.disjSum S (Finset.univ : Finset (NumberField.InfinitePlace K))

set_option maxHeartbeats 1500000 in
include hcoeff in
/-- For a nonzero genuine star-induced pure tensor in rank at least two, the twisted local
integral at the identity equals the product of positive-root Hecke quotients at tame places
outside the exceptional set. The local inducing subgroup contains the lifted integral diagonal
torus, and the additive Haar measure gives the ring of integers volume one. -/
theorem kpFlatLocalTensorFactor_spherical_comparison
    (hr : 2 ≤ m + 1) (H : ∀ v, Subgroup ((D₀).localCocycle v).Extension)
    (hH : IsKPLocalMaximalAbelianFamily D₀ H)
    (hC : kpPowerCenterPreimage D₀ c ≤ kpAdelicLocalProduct D₀ H)
    (hT : kpAdelicLocalProduct D₀ H ≤ kpAdelicTorusPreimage D₀)
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (hω : IsKPEisensteinCharacter D₀ c σ ε ω)
    (ω' : kpAdelicLocalProduct D₀ H →* ℂˣ)
    (hω' : IsKPStarCharacter D₀ c σ (kpAdelicLocalProduct D₀ H) hC ω ω')
    {l : Fin (m + 1) → ℝ} (hl : IsKPEisensteinExponent D₀ c ω l)
    (χ : Fin (m + 1) → Fin (m + 1) → HeckeCharacter K)
    (hχ : ∀ i j, i < j → IsKPRootPowerHeckeCharacter D₀ c ω i j (χ i j))
    (S : Finset (Global.FinitePlace K))
    (hS : ∀ q ∉ S, (Sum.inl q : V) ∈ kpNumberFieldTamePlaces n)
    (hLH : ∀ q ∉ S, (D₀).liftedLevel (.inl q) ⊓ kpLocalTorusPreimage D₀ (.inl q) ≤ H (.inl q))
    (f : (D₀).cocycle.Extension → ℂ) (F : ∀ v, ((D₀).localCocycle v).Extension → ℂ)
    (hf : f ∈ (letI := (D₀).adelicTopology; borelInducedFunctions p U (kpAdelicLocalProduct D₀ H)
      (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D₀)) ω'))
    (hf₀ : ∃ x : (D₀).RestrictedLocalCovers, f ((D₀).coverMap x) ≠ 0)
    (hF : ∀ v ∉ places(S), ∀ z ∈ (D₀).liftedLevel v, F v z = 1)
    (hprod : ∀ x : (D₀).RestrictedLocalCovers, f ((D₀).coverMap x) = ∏ᶠ v, F v (x v))
    (hlevel : ∀ y ∈ (D₀).liftedLevelAway (↑places(S) : Set V), ∀ g, f (g * y) = f g)
    (ν : Fin (m + 1) → ℂ) (hν : StrictAnti fun i => l i + (ν i).re)
    (μv : ∀ q : Global.FinitePlace K,
      @Measure (KTheory.placeCompletion K (.inl q)) (borel (KTheory.placeCompletion K (.inl q))))
    (hμv : ∀ q, IsKPPlaceHaar (.inl q) (μv q)) :
    (∀ v ∉ places(S), ∀ z ∈ (D₀).liftedLevel v, kpFlatLocalTensorFactor D₀ F ν v z = 1) ∧
    (∀ q ∉ S, ∀ z ∈ (D₀).liftedLevel (.inl q), ∀ y,
      kpFlatLocalTensorFactor D₀ F ν (.inl q) (y * z) = kpFlatLocalTensorFactor D₀ F ν (.inl q) y) ∧
    (∀ x : (D₀).RestrictedLocalCovers,
      flatBorelFamily p f ν ((D₀).coverMap x) = ∏ᶠ v, kpFlatLocalTensorFactor D₀ F ν v (x v)) ∧
    ∀ q ∉ S, kpLocalLongIntertwiningAtOne D₀ hA (.inl q) (μv q)
      (kpFlatLocalTensorFactor D₀ F ν (.inl q)) = kpFinitePlaceLongSphericalFactor (n := n) q χ ν := by
  let := (D₀).adelicTopology
  let hB := hT.trans (kpAdelicTorusPreimage_le_borelPreimage D₀)
  let τ := ω' * borelTorusTwist hT ν
  let g := flatBorelFamily p f ν
  let G := kpFlatLocalTensorFactor D₀ F ν
  have hG : ∀ v ∉ places(S), ∀ z ∈ (D₀).liftedLevel v, G v z = 1 := by
    intro v hv z hz
    simp only [G, kpFlatLocalTensorFactor,
      kpLocalEmbeddedIwasawaHeight_eq_one_of_mem_liftedLevel D₀ v ν hz, hF v hv z hz, mul_one]
  have hprod' : ∀ x : (D₀).RestrictedLocalCovers, g ((D₀).coverMap x) = ∏ᶠ v, G v (x v) :=
    flatBorelFamily_coverMap_eq_finprod D₀ ν F (Finset.finite_toSet _) hF hprod
  have hg₀ : ∃ x : (D₀).RestrictedLocalCovers, g ((D₀).coverMap x) ≠ 0 := by
    obtain ⟨x, hx⟩ := hf₀
    refine ⟨x, ?_⟩
    rw [show g = flatBorelFamily p f ν from rfl, flatBorelFamily_eq_borelIwasawaHeightCharacter]
    exact mul_ne_zero (Complex.exp_ne_zero _) hx
  have hlevel' (y) (hy : y ∈ (D₀).liftedLevelAway (↑places(S) : Set V)) :
      ∀ e, g (e * y) = g e := by
    obtain ⟨x, hx, _, rfl⟩ := (D₀).mem_liftedLevelAway_iff.mp hy
    have hk := kpNumberFieldAdelicProjection_coverMap_mem_standardCompact D₀ x hx
    intro e
    calc
      g (e * (D₀).coverMap x) = flatBorelFamily p (fun y => f (y * (D₀).coverMap x)) ν e :=
        (congrFun (flatBorelFamily_comp_right_of_mem_standardCompact p ν f hk) e).symm
      _ = g e := congrArg (fun F => flatBorelFamily p F ν e) (funext (hlevel _ hy))
  have hglaw : IsBorelInducedLaw p U (kpAdelicLocalProduct D₀ H) hB τ g :=
    isBorelInducedLaw_of_isFlatBorelFamily U hB hT hf.2.2.2 (isFlatBorelFamily_flatBorelFamily p f) ν
  have hcenter (a : kpPowerCenterPreimage D₀ c) (b : kpAdelicLocalProduct D₀ H)
      (hb : b.val = a.val) : τ b = kpEisensteinTwist D₀ c ν ω a := by
    have hpb : p b = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)
        (kpPowerCenterCoordinates D₀ c a) := by
      rw [hb]
      exact (kpPowerCenterCoordinates_spec D₀ c a).symm
    have hb' : b = ⟨a, hC a.property⟩ := Subtype.ext hb
    apply Units.ext
    rw [show τ b = ω' b * borelTorusTwist hT ν b from rfl, Units.val_mul,
      borelTorusTwist_apply hT ν hpb, kpEisensteinTwist_apply]
    rw [hb', hω'.2.1 a]
  have hgen (a : rootsOfUnity n K) (b : kpAdelicLocalProduct D₀ H)
      (hb : b.val = inl (D₀).cocycle a) : τ b = ε a := by
    let a₀ : kpPowerCenterPreimage D₀ c := ⟨_, inl_mem_kpPowerCenterPreimage D₀ c a⟩
    have hp₁ : p a₀ = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) 1 := by
      rw [map_one]
      exact kpNumberFieldAdelicProjection_inl D₀ a
    have hcoords : kpPowerCenterCoordinates D₀ c a₀ = 1 :=
      diagonalMatrixUnits_injective ((kpPowerCenterCoordinates_spec D₀ c a₀).trans hp₁)
    apply Units.ext
    rw [hcenter a₀ b hb, kpEisensteinTwist_apply, hω.2.1 a, hcoords,
      borelHeightCharacter_one, mul_one]
  have hggen (a : rootsOfUnity n K) (e : (D₀).cocycle.Extension) :
      g (inl (D₀).cocycle a * e) = (ε a : ℂ) * g e := by
    let b : kpAdelicLocalProduct D₀ H := ⟨_, hC (inl_mem_kpPowerCenterPreimage D₀ c a)⟩
    have hp₁ : p b = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) 1 := by
      rw [map_one]
      exact kpNumberFieldAdelicProjection_inl D₀ a
    rw [show inl (D₀).cocycle a = b.val from rfl, hglaw.1 b e, hgen a b rfl,
      borelHalfModulus_of_map_eq_diagonal (hB b.property) hp₁]
    simp
  have htriv (q : Global.FinitePlace K) (hq : q ∉ S)
      (z : H (.inl q)) (hz : z.val ∈ (D₀).liftedLevel (.inl q)) :
      τ (kpLocalSubgroupEmbedding D₀ H (.inl q) z) = 1 := by
    let v : V := .inl q
    have hv : v ∉ places(S) := fun h => hq (Finset.inl_mem_disjSum.mp h)
    let b := kpLocalSubgroupEmbedding D₀ H v z
    have he := (D₀).local_left_law G (Finset.finite_toSet (places(S))) hG g hprod' hg₀ v z.val
      ((τ b : ℂ) * (borelHalfModulus p ⟨b, hB b.property⟩ : ℂ)) (hglaw.1 b) 1
    have hmod := borelHalfModulus_localEmbedding_eq_one D₀ v (hS q hq) z.val hz (hT b.property)
    change (borelHalfModulus p ⟨b, hB b.property⟩ : ℂ) = 1 at hmod
    rw [mul_one, hG v hv _ hz, hG v hv 1 (one_mem _), hmod, mul_one, mul_one] at he
    exact Units.ext he.symm
  have hlocal (q : Global.FinitePlace K) (hq : q ∉ S) :
      G (.inl q) = kpLocalSphericalVector D₀ hA (.inl q) (H (.inl q))
        (kpLocalSphericalCharacter D₀ H hB τ (.inl q)) :=
    WeilHilbertSymbol.kpNumberField_eq_kpLocalSphericalVector_of_pureTensor hζ c hc ρ hJ s hs hcoeff
      hA H hH hB τ ε hε (fun h => (U).lift h) (fun h => (U).isUnipotentLift h)
      g G _ (Finset.finite_toSet _) hG hprod' hg₀ hglaw.1 (fun h x e => hglaw.2 h x e) hggen hlevel'
      (.inl q) (hS q hq) (fun h => hq (Finset.inl_mem_disjSum.mp h)) (hLH q hq)
  refine ⟨hG, ?_, hprod', fun q hq => ?_⟩
  · intro q hq z hz y
    have hτ := kpLocalSphericalCharacter_eq_one D₀ H hB τ hT (.inl q) (hS q hq) (by
      intro x hx b hb
      rw [show b = kpLocalSubgroupEmbedding D₀ H (.inl q) ⟨x, hx.2⟩ from Subtype.ext hb]
      exact htriv q hq _ hx.1)
    change G (.inl q) (y * z) = G (.inl q) y
    rw [hlocal q hq]
    simpa only [Subgroup.coe_one, one_mul, map_one, Units.val_one] using
      kpLocalSphericalVector_mul D₀ hA (.inl q) (kpLocalSphericalCharacter D₀ H hB τ (.inl q))
        (hS q hq) (hH.1 _) hτ 1 1 ⟨z, hz⟩ y
  · change kpLocalLongIntertwiningAtOne D₀ hA (.inl q) (μv q) (G (.inl q)) = _
    rw [hlocal q hq]
    exact kpLocalLongIntertwiningAtOne_eq_kpFinitePlaceLongSphericalFactor hζ c hc ρ hJ s hs hcoeff
      q (hS q hq) hr H hH (hLH q hq) hT τ ε hε hgen (htriv q hq) ω hl ν hν hcenter χ hχ
      (μv q) (hμv q)

end Tame

end Langlands.KazhdanPatterson
