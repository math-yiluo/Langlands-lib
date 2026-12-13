import Langlands.Covering.KazhdanPatterson.KPThetaSphericalWhittakerRankOneStatement
import Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerTransformation
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerCriteriaPartB
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelSmallRank
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerUniformReduction
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceRelationsReduction
import Langlands.Covering.KazhdanPatterson.BorelWhittakerSpan
import Langlands.Covering.KazhdanPatterson.KPMetaplecticForms
import Langlands.Covering.KazhdanPatterson.AdelicLevelNeighborhoods
import Langlands.Covering.KazhdanPatterson.AdelicPlaceVanishing
import Langlands.Representation.FiniteTensorSlotInsertion

/-!
# The rank-one property of the semilocal Whittaker coefficient from its spherical case
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory HarmonicAnalysis GlobalClassFieldTheory.Reciprocity
open Langlands.Global.HeckeFunctionalEquation
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold TensorProduct RestrictedProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

/-- **A common linear form for a directed family of rank-one conditions.** Let `coef t` be linear
forms on `Y` indexed by `t : τ`, and let `adm t A` be conditions on finite sets `A`, monotone in
`A`, such that every `t` satisfies `adm t A` for some `A`. If for every `A` there is a linear form
`L_A` such that `coef t` is a multiple of `L_A` whenever `adm t A`, then there is one linear form
`L` such that every `coef t` is a multiple of `L`. -/
theorem exists_dual_forall_eq_mul_of_monotone {α : Type*} [DecidableEq α] {Y : Type*}
    [AddCommGroup Y] [Module ℂ Y] {τ : Type*} (adm : τ → Finset α → Prop)
    (hmono : ∀ t A A', A ⊆ A' → adm t A → adm t A') (hex : ∀ t, ∃ A, adm t A)
    (coef : τ → Y → ℂ)
    (hrank : ∀ A, ∃ L : Module.Dual ℂ Y, ∀ t, adm t A → ∃ c : ℂ, ∀ y, coef t y = c * L y) :
    ∃ L : Module.Dual ℂ Y, ∀ t, ∃ c : ℂ, ∀ y, coef t y = c * L y := by
  by_cases hdeg : ∃ t y, coef t y ≠ 0
  · obtain ⟨t₀, y₀, hy₀⟩ := hdeg
    obtain ⟨A₀, hA₀⟩ := hex t₀
    obtain ⟨L, hL⟩ := hrank A₀
    refine ⟨L, fun t => ?_⟩
    obtain ⟨A, hA⟩ := hex t
    obtain ⟨L', hL'⟩ := hrank (A₀ ∪ A)
    obtain ⟨c₀, hc₀⟩ := hL t₀ hA₀
    obtain ⟨c₀', hc₀'⟩ := hL' t₀ (hmono t₀ A₀ _ Finset.subset_union_left hA₀)
    obtain ⟨c, hc⟩ := hL' t (hmono t A _ Finset.subset_union_right hA)
    have hne : c₀' ≠ 0 := by
      rintro rfl
      exact hy₀ (by rw [hc₀' y₀, zero_mul])
    refine ⟨c * c₀'⁻¹ * c₀, fun y => ?_⟩
    have h1 : c₀' * L' y = c₀ * L y := (hc₀' y).symm.trans (hc₀ y)
    rw [hc y, mul_assoc (c * c₀'⁻¹), ← h1, mul_assoc c, inv_mul_cancel_left₀ hne]
  · push Not at hdeg
    exact ⟨0, fun t => ⟨0, fun y => by rw [hdeg t y, zero_mul]⟩⟩

section Cover

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "jᵥ" => WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs

/-- An element of the lifted level away from `X` has trivial coordinate at the places of `X`. -/
theorem placeCoordinate_eq_one_of_mem_liftedLevelAway {X : Set (KTheory.NumberFieldPlace K)}
    {k : (D₀).cocycle.Extension} (hk : k ∈ (D₀).liftedLevelAway X)
    {i : KTheory.NumberFieldPlace K} (hi : i ∈ X) : (D₀).placeCoordinate i k = 1 := by
  obtain ⟨x, -, hx1, rfl⟩ := (D₀).mem_liftedLevelAway_iff.mp hk
  rw [RestrictedProductCocycleData.placeCoordinate_apply,
    RestrictedProductCocycleData.coverMap_right_apply, hx1 i hi]
  rfl

/-- The lifted level away from `X` shrinks as `X` grows. -/
theorem liftedLevelAway_anti {X X' : Set (KTheory.NumberFieldPlace K)} (h : X ⊆ X') :
    (D₀).liftedLevelAway X' ≤ (D₀).liftedLevelAway X := by
  intro k hk
  obtain ⟨x, hx, hx1, rfl⟩ := (D₀).mem_liftedLevelAway_iff.mp hk
  exact (D₀).mem_liftedLevelAway_iff.mpr ⟨x, hx, fun i hi => hx1 i (h hi), rfl⟩

/-- Since the lifted levels at the infinite places are trivial, the lifted level away from the
finite places of a set `X` lies in the lifted level away from every set `B` of places whose
finite places lie in `X`. -/
theorem liftedLevelAway_inl_le {X : Set (HeightOneSpectrum (𝓞 K))}
    {B : Set (KTheory.NumberFieldPlace K)} (hB : ∀ v, (Sum.inl v : KTheory.NumberFieldPlace K) ∈ B → v ∈ X) :
    (D₀).liftedLevelAway (Sum.inl '' X) ≤ (D₀).liftedLevelAway B := by
  intro k hk
  obtain ⟨x, hx, hx1, rfl⟩ := (D₀).mem_liftedLevelAway_iff.mp hk
  refine (D₀).mem_liftedLevelAway_iff.mpr ⟨x, hx, fun i hi => ?_, rfl⟩
  cases i with
  | inl v => exact hx1 _ ⟨v, hB v hi, rfl⟩
  | inr w =>
    obtain ⟨g, hg⟩ := MonoidHom.mem_range.mp (hx (.inr w))
    have h1 : g = 1 := Subtype.ext (by
      have hg2 := g.2
      simpa [adelicTameLinearLevel, kpNumberFieldTamePlaces] using hg2)
    rw [← hg, h1, map_one]

/-- Right translation by an element with trivial coordinate at a finite place `v` commutes with
right translation through the inclusion `j_v` of the local cover at `v`. -/
theorem rightTranslation_comm_kpFinitePlaceAdelicEmbedding {v : HeightOneSpectrum (𝓞 K)}
    {k : (D₀).cocycle.Extension} (hk : (D₀).placeCoordinate (.inl v) k = 1)
    (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
    (f : (D₀).cocycle.Extension → ℂ) :
    Whittaker.rightTranslation ℂ (D₀).cocycle.Extension k
        (Whittaker.rightTranslation ℂ (D₀).cocycle.Extension (jᵥ g) f) =
      Whittaker.rightTranslation ℂ (D₀).cocycle.Extension (jᵥ g)
        (Whittaker.rightTranslation ℂ (D₀).cocycle.Extension k f) := by
  classical
  have hcomm : k * jᵥ g = jᵥ g * k :=
    RestrictedProductCocycleData.mul_localEmbedding_comm_of_placeCoordinate_eq_one D₀ hk
      ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).symm g)
  funext x
  show f (x * k * jᵥ g) = f (x * jᵥ g * k)
  rw [mul_assoc, mul_assoc, hcomm]

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K (r + 1) →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K (r + 1) γ)

set_option hygiene false in
local notation "hA" => (fun a : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))

set_option hygiene false in
local notation "𝒰" => kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ

omit [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension] in
set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
/-- **Factorization of a Whittaker form along a new place.** Let `w ∉ S`, let `Rp` be realizations at
the places of `insert w S`, and suppose that the Whittaker functionals of the realization at `w`
form a space of dimension `1`. If a linear form `Lp` on `⊗_{v ∈ insert w S} V(Rp v)` transforms
under the Whittaker subgroup at `w`, acting on the factor at `w`, by the Whittaker character, then
there are linear forms `ℓ` on `V(Rp w)` and `L` on `⊗_{v ∈ S} V(Rp v)` with
`Lp(y ⊗ u) = ℓ u · L y`. -/
theorem exists_insertTensor_eq_mul_of_whittaker [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {ε : rootsOfUnity n K →* ℂˣ} {hε : Function.Injective ε}
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ}
    (Ψ : UnitaryAdditiveCharacter (Adeles K)) (hdiag : ∀ k : K, Ψ (diagonal K k) = 1)
    {S : Finset (HeightOneSpectrum (𝓞 K))} {w : HeightOneSpectrum (𝓞 K)} (hwS : w ∉ S)
    (Rp : ∀ v : ↥(insert w S), KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v)
    (hb : Module.rank ℂ (kpWhittakerFunctionals
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ (TensorIsotypy.insertNew S w).1 c hc ρ)
      (Rp (TensorIsotypy.insertNew S w)).Dv (kpFinitePlace_natCast_ne_zero (TensorIsotypy.insertNew S w).1)
      (kpFiniteLocalAdditiveCharacter Ψ hdiag (TensorIsotypy.insertNew S w).1) (Rp (TensorIsotypy.insertNew S w)).rep) = 1)
    (Lp : Module.Dual ℂ (⨂[ℂ] j : ↥(insert w S), (Rp j).space.obj))
    (hLpW : ∀ (x : kpWhittakerSubgroup
        (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ (TensorIsotypy.insertNew S w).1 c hc ρ)
        (Rp (TensorIsotypy.insertNew S w)).Dv (kpFinitePlace_natCast_ne_zero (TensorIsotypy.insertNew S w).1))
        (z : ⨂[ℂ] j : ↥(insert w S), (Rp j).space.obj),
        Lp (TensorIsotypy.slotRep (fun j => (Rp j).rep) (TensorIsotypy.insertNew S w) x.val z) =
          (kpWhittakerCharacter (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ (TensorIsotypy.insertNew S w).1 c hc ρ)
            (Rp (TensorIsotypy.insertNew S w)).Dv (kpFinitePlace_natCast_ne_zero (TensorIsotypy.insertNew S w).1)
            (kpFiniteLocalAdditiveCharacter Ψ hdiag (TensorIsotypy.insertNew S w).1) x : ℂ) * Lp z) :
    ∃ (ℓ : Module.Dual ℂ (Rp (TensorIsotypy.insertNew S w)).space.obj)
      (L : Module.Dual ℂ (⨂[ℂ] i : S, (Rp (TensorIsotypy.insertIncl w i)).space.obj)),
      ∀ u y, Lp (TensorIsotypy.insertTensor (V := fun j => (Rp j).space.obj) u y) =
        ℓ u * L y := by
  have key : ∀ (x : kpWhittakerSubgroup
        (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ (TensorIsotypy.insertNew S w).1 c hc ρ)
        (Rp (TensorIsotypy.insertNew S w)).Dv (kpFinitePlace_natCast_ne_zero (TensorIsotypy.insertNew S w).1))
      (u : (Rp (TensorIsotypy.insertNew S w)).space.obj)
      (y : ⨂[ℂ] i : S, (Rp (TensorIsotypy.insertIncl w i)).space.obj),
      Lp (TensorIsotypy.insertTensor (V := fun j => (Rp j).space.obj)
        ((Rp (TensorIsotypy.insertNew S w)).rep x.val u) y) =
      (kpWhittakerCharacter (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ (TensorIsotypy.insertNew S w).1 c hc ρ)
            (Rp (TensorIsotypy.insertNew S w)).Dv (kpFinitePlace_natCast_ne_zero (TensorIsotypy.insertNew S w).1)
            (kpFiniteLocalAdditiveCharacter Ψ hdiag (TensorIsotypy.insertNew S w).1) x : ℂ) *
        Lp (TensorIsotypy.insertTensor (V := fun j => (Rp j).space.obj) u y) :=
    fun x u y => (congrArg Lp (TensorIsotypy.slotRep_new_insertTensor hwS (fun j => (Rp j).rep)
      u x.val y)).symm.trans (hLpW x _)
  exact TensorIsotypy.exists_eq_mul_of_flip_mem hb
    ((TensorIsotypy.insertBilinear (V := fun j => (Rp j).space.obj) hwS).compr₂ Lp)
    (fun y => (mem_kpWhittakerFunctionals _ _ _ _ _ _).2 fun x u => key x u y)


/-- The rank-one property for one finite set `S` of finite places, realizations `R v` at the
places of `S`, and vectors spherical away from `S ∪ A`: there is a linear form `L` on
`⊗_{v ∈ S} V(R v)` such that for every linear map `T` into `W` intertwining the local covers at
the places of `S`, acting on one factor of the tensor product, with right translation, with every
`T y` right invariant under the lifted levels away from `S ∪ A`, and every `e` trivial at the
places of `S` and integral at the finite places outside `S ∪ A`, the Whittaker coefficient
`y ↦ W(T y)(e)` is a multiple of `L`.

The place of the factor indexed by `v : S` is given by a map `pl`; the rank-one property proper
is the case `pl = Subtype.val` (see `KPWhittakerRankOneAway`). Other expressions for the same
map, such as `i ↦ ↑(TensorIsotypy.insertIncl w i)`, are allowed so that the realizations
`i ↦ Rp (TensorIsotypy.insertIncl w i)` restricted from `insert w S` can be used directly, and
`kpWhittakerRankOneAt_congr` changes `pl` along an equality. -/
def KPWhittakerRankOneAt [CompactSpace (AdeleQuotient K)] (ε : rootsOfUnity n K →* ℂˣ)
    (hε : Function.Injective ε) (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)
    (W : Submodule ℂ ((D₀).cocycle.Extension → ℂ)) (ψ : AddChar (Adeles K) Circle)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (pl : S → HeightOneSpectrum (𝓞 K))
    (R : ∀ v : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω (pl v))
    (A : Set (HeightOneSpectrum (𝓞 K))) : Prop :=
  ∃ L : Module.Dual ℂ (⨂[ℂ] v : S, (R v).space.obj),
    ∀ T : (⨂[ℂ] v : S, (R v).space.obj) →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ),
      (∀ y, T y ∈ W) →
      (∀ (v : S) (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ (pl v) c hc ρ).Extension)
          (y : ⨂[ℂ] v : S, (R v).space.obj),
        T (TensorIsotypy.slotRep (fun v => (R v).rep) v g y) =
          Whittaker.rightTranslation ℂ (D₀).cocycle.Extension
            (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ (pl v) c hc ρ hJ s hs g) (T y)) →
      (∀ y, ∀ k ∈ (D₀).liftedLevelAway
          (Sum.inl '' ((S : Set (HeightOneSpectrum (𝓞 K))) ∪ A)), ∀ x, T y (x * k) = T y x) →
      ∀ e : (D₀).cocycle.Extension,
        (∀ v ∈ S, (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e = 1) →
        (∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → v ∉ A →
          (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e ∈
            adelicTameLinearLevel kpNumberFieldIntegralRings (kpNumberFieldTamePlaces (K := K) n)
              (r + 1) (.inl v)) →
        ∃ c' : ℂ, ∀ y : ⨂[ℂ] v : S, (R v).space.obj,
          (letI := (D₀).adelicTopology
           borelWhittakerCoefficient 𝒰 ψ (T y) e) = c' * L y

/-- `KPWhittakerRankOneAt` for every finite set `S` of finite places containing the places
dividing `n` and all realizations at the places of `S`. -/
def KPWhittakerRankOneAway [CompactSpace (AdeleQuotient K)] (ε : rootsOfUnity n K →* ℂˣ)
    (hε : Function.Injective ε) (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)
    (W : Submodule ℂ ((D₀).cocycle.Extension → ℂ)) (ψ : AddChar (Adeles K) Circle)
    (A : Set (HeightOneSpectrum (𝓞 K))) : Prop :=
  ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
    (∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) ≠ 1 → v ∈ S) →
    ∀ R : ∀ v : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v,
      KPWhittakerRankOneAt hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W ψ S Subtype.val R A

/-- The rank-one property only depends on the place map `pl` and the realizations `R` up to
equality. -/
theorem kpWhittakerRankOneAt_congr [CompactSpace (AdeleQuotient K)]
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (W : Submodule ℂ ((D₀).cocycle.Extension → ℂ))
    (ψ : AddChar (Adeles K) Circle) {S : Finset (HeightOneSpectrum (𝓞 K))}
    {pl pl' : S → HeightOneSpectrum (𝓞 K)}
    {R : ∀ v : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω (pl v)}
    {R' : ∀ v : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω (pl' v)}
    {A : Set (HeightOneSpectrum (𝓞 K))} (hpl : pl = pl') (hR : HEq R R')
    (hRA : KPWhittakerRankOneAt hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W ψ S pl R A) :
    KPWhittakerRankOneAt hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W ψ S pl' R' A := by
  subst hpl
  cases hR
  exact hRA

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Changing the set `A` without changing `S ∪ A` does not change the rank-one property. -/
theorem kpWhittakerRankOneAt_of_union_eq [CompactSpace (AdeleQuotient K)]
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (W : Submodule ℂ ((D₀).cocycle.Extension → ℂ))
    (ψ : AddChar (Adeles K) Circle) {S : Finset (HeightOneSpectrum (𝓞 K))}
    {pl : S → HeightOneSpectrum (𝓞 K)}
    {R : ∀ v : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω (pl v)}
    {A A' : Set (HeightOneSpectrum (𝓞 K))}
    (h : (S : Set (HeightOneSpectrum (𝓞 K))) ∪ A = (S : Set (HeightOneSpectrum (𝓞 K))) ∪ A')
    (hRA : KPWhittakerRankOneAt hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W ψ S pl R A) :
    KPWhittakerRankOneAt hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W ψ S pl R A' := by
  obtain ⟨L, hL⟩ := hRA
  refine ⟨L, fun T hTW hTint hTinv e he htame => hL T hTW hTint ?_ e he ?_⟩
  · rw [h]
    exact hTinv
  · intro v hvS hvA
    refine htame v hvS fun hvA' => ?_
    have hv : v ∈ (S : Set (HeightOneSpectrum (𝓞 K))) ∪ A := by
      rw [h]
      exact Or.inr hvA'
    rcases hv with hv | hv
    · exact hvS hv
    · exact hvA hv

set_option maxHeartbeats 400000 in
/-- **Whittaker forms from Whittaker coefficients.** Let `T` be a linear map from
`⊗_{v ∈ S} V(R v)` into continuous rationally invariant functions intertwining the local covers,
acting on one factor, with right translation, and let `e` have trivial coordinate at `v ∈ S`. If
`y ↦ W(T y)(e)` is a nonzero multiple of a linear form `L`, then `L` transforms under the
Whittaker subgroup at `v`, acting on the factor at `v`, by the Whittaker character. -/
theorem apply_slotRep_eq_kpWhittakerCharacter_mul [CompactSpace (AdeleQuotient K)]
    {ε : rootsOfUnity n K →* ℂˣ} {hε : Function.Injective ε}
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} {S : Finset (HeightOneSpectrum (𝓞 K))}
    (R : ∀ v : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v)
    (Ψ : UnitaryAdditiveCharacter (Adeles K)) (hdiag : ∀ k : K, Ψ (diagonal K k) = 1)
    (T : (⨂[ℂ] v : S, (R v).space.obj) →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ))
    (hTC : letI := (D₀).adelicTopology
      ∀ y, T y ∈ continuousRationalInvariantFunctions σ)
    (hTint : ∀ (v : S) (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
      (y : ⨂[ℂ] v : S, (R v).space.obj),
      T (TensorIsotypy.slotRep (fun v => (R v).rep) v g y) =
        Whittaker.rightTranslation ℂ (D₀).cocycle.Extension
          (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs g) (T y))
    (e : (D₀).cocycle.Extension) (v : S)
    (he : (D₀).placeCoordinate (.inl v.1 : KTheory.NumberFieldPlace K) e = 1)
    (L : Module.Dual ℂ (⨂[ℂ] v : S, (R v).space.obj)) {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (hL : ∀ y, (letI := (D₀).adelicTopology
      borelWhittakerCoefficient 𝒰 Ψ.toAddChar (T y) e) = c₀ * L y)
    (x : kpWhittakerSubgroup (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
      (R v).Dv (kpFinitePlace_natCast_ne_zero v.1))
    (y : ⨂[ℂ] v : S, (R v).space.obj) :
    L (TensorIsotypy.slotRep (fun v => (R v).rep) v x.val y) =
      (kpWhittakerCharacter (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
        (R v).Dv (kpFinitePlace_natCast_ne_zero v.1)
          (kpFiniteLocalAdditiveCharacter Ψ hdiag v) x : ℂ) * L y := by
  obtain ⟨v, hv⟩ := v
  have hTint' : ∀ (v : S)
      (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
      (y : KPRealizationTensorSpace R),
      T (kpRealizationTensorRep R v g y) = Whittaker.rightTranslation ℂ (D₀).cocycle.Extension
        (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs g) (T y) :=
    fun v g y => (congrArg (fun q => T (q g y)) (kpRealizationTensorRep_eq_slotRep R v)).trans
      (hTint v g y)
  have h1 := borelWhittakerCoefficient_kpRealizationTensorRep hζ c hc ρ hJ s hs hOpen hπ σ hσ R
    Ψ hdiag T hTC hTint' e v hv he x y
  have h2 : T (kpRealizationTensorRep R ⟨v, hv⟩ x.val y) =
      T (TensorIsotypy.slotRep (fun v => (R v).rep) ⟨v, hv⟩ x.val y) :=
    congrArg (fun q => T (q x.val y)) (kpRealizationTensorRep_eq_slotRep R ⟨v, hv⟩)
  have h2' := congrArg (fun f => (letI := (D₀).adelicTopology
      borelWhittakerCoefficient 𝒰 Ψ.toAddChar f e)) h2
  have h3 := h2'.symm.trans h1
  have h4 := ((hL (TensorIsotypy.slotRep (fun v => (R v).rep) ⟨v, hv⟩ x.val y)).symm.trans h3).trans
    (congrArg (fun t => (kpWhittakerCharacter (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
        (R ⟨v, hv⟩).Dv (kpFinitePlace_natCast_ne_zero v)
          (kpFiniteLocalAdditiveCharacter Ψ hdiag v) x : ℂ) * t) (hL y))
  exact mul_left_cancel₀ hc₀ (h4.trans (mul_left_comm _ _ _))

/-- The Whittaker coefficient is additive on continuous rationally invariant functions. -/
theorem kpBorelWhittakerCoefficient_add [CompactSpace (AdeleQuotient K)]
    (Ψ : UnitaryAdditiveCharacter (Adeles K)) (hdiag : ∀ k : K, Ψ (diagonal K k) = 1)
    {φ₁ φ₂ : (D₀).cocycle.Extension → ℂ}
    (h₁ : letI := (D₀).adelicTopology; φ₁ ∈ continuousRationalInvariantFunctions σ)
    (h₂ : letI := (D₀).adelicTopology; φ₂ ∈ continuousRationalInvariantFunctions σ)
    (e : (D₀).cocycle.Extension) :
    (letI := (D₀).adelicTopology
     borelWhittakerCoefficient 𝒰 Ψ.toAddChar (φ₁ + φ₂) e) =
      (letI := (D₀).adelicTopology; borelWhittakerCoefficient 𝒰 Ψ.toAddChar φ₁ e) +
        (letI := (D₀).adelicTopology; borelWhittakerCoefficient 𝒰 Ψ.toAddChar φ₂ e) := by
  let := (D₀).adelicTopology
  have := (D₀).adelic_isTopologicalGroup hOpen
  obtain ⟨Lft, hLc, hLft, hLrat⟩ := exists_continuous_compatibleBorelLift D₀ hOpen hπ hA σ hσ
  exact congrFun (borelWhittakerCoefficient_add 𝒰 Lft hLc hLft hLrat Ψ.toAddChar
    Ψ.continuous_toFun hdiag h₁ h₂) e

/-- The Whittaker coefficient is homogeneous on continuous rationally invariant functions. -/
theorem kpBorelWhittakerCoefficient_smul [CompactSpace (AdeleQuotient K)]
    (Ψ : UnitaryAdditiveCharacter (Adeles K)) (hdiag : ∀ k : K, Ψ (diagonal K k) = 1)
    {φ : (D₀).cocycle.Extension → ℂ}
    (hφ : letI := (D₀).adelicTopology; φ ∈ continuousRationalInvariantFunctions σ) (a : ℂ)
    (e : (D₀).cocycle.Extension) :
    (letI := (D₀).adelicTopology
     borelWhittakerCoefficient 𝒰 Ψ.toAddChar (a • φ) e) =
      a * (letI := (D₀).adelicTopology; borelWhittakerCoefficient 𝒰 Ψ.toAddChar φ e) := by
  let := (D₀).adelicTopology
  have := (D₀).adelic_isTopologicalGroup hOpen
  obtain ⟨Lft, hLc, hLft, hLrat⟩ := exists_continuous_compatibleBorelLift D₀ hOpen hπ hA σ hσ
  exact congrFun (borelWhittakerCoefficient_smul 𝒰 Lft hLc hLft hLrat Ψ.toAddChar
    Ψ.continuous_toFun hdiag hφ a) e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- **Whittaker coefficients on the span of insertions.** Let `w ∉ S`. Suppose that for every
joint intertwiner `m` into `W` for the places of `insert w S`, the coefficient
`(u, y) ↦ W(m(y ⊗ u))(e')` is a multiple of `(u, y) ↦ ℓ u · L y`. Then for every `T` in the span
of the maps `y ↦ m(y ⊗ u)` and every `p` in the local cover at `w`, the values `T y` lie in `W` and
the coefficient `y ↦ W(T y)(e' · j_w(p))` is a multiple of `L`. -/
theorem exists_borelWhittakerCoefficient_eq_mul_of_mem_span [CompactSpace (AdeleQuotient K)]
    [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {ε : rootsOfUnity n K →* ℂˣ} {hε : Function.Injective ε}
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} (W : Submodule ℂ ((D₀).cocycle.Extension → ℂ))
    (Ψ : UnitaryAdditiveCharacter (Adeles K)) (hdiag : ∀ k : K, Ψ (diagonal K k) = 1)
    (hWC : letI := (D₀).adelicTopology; W ≤ continuousRationalInvariantFunctions σ)
    {S : Finset (HeightOneSpectrum (𝓞 K))} {w : HeightOneSpectrum (𝓞 K)} (hwS : w ∉ S)
    (Rp : ∀ v : ↥(insert w S), KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v)
    (ℓ : Module.Dual ℂ (Rp (TensorIsotypy.insertNew S w)).space.obj)
    (L : Module.Dual ℂ (⨂[ℂ] i : S, (Rp (TensorIsotypy.insertIncl w i)).space.obj))
    (e' : (D₀).cocycle.Extension)
    (hℓL : ∀ m ∈ TensorIsotypy.jointIntertwiners (fun j : ↥(insert w S) => (Rp j).rep)
        (fun j : ↥(insert w S) =>
          kpFinitePlaceRightTranslation (hζ := hζ) (c := c) (hJ := hJ) (hs := hs) j.1) W,
      ∃ c' : ℂ, ∀ (u : (Rp (TensorIsotypy.insertNew S w)).space.obj)
        (y : ⨂[ℂ] i : S, (Rp (TensorIsotypy.insertIncl w i)).space.obj),
        (letI := (D₀).adelicTopology
         borelWhittakerCoefficient 𝒰 Ψ.toAddChar
          (m (TensorIsotypy.insertTensor (V := fun j => (Rp j).space.obj) u y)) e') =
          c' * (ℓ u * L y))
    (p : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ).Extension)
    {T : (⨂[ℂ] i : S, (Rp (TensorIsotypy.insertIncl w i)).space.obj) →ₗ[ℂ]
      ((D₀).cocycle.Extension → ℂ)}
    (hT : T ∈ Submodule.span ℂ {T' | ∃ m ∈ TensorIsotypy.jointIntertwiners
        (fun j : ↥(insert w S) => (Rp j).rep)
        (fun j : ↥(insert w S) =>
          kpFinitePlaceRightTranslation (hζ := hζ) (c := c) (hJ := hJ) (hs := hs) j.1) W,
        ∃ u : (Rp (TensorIsotypy.insertNew S w)).space.obj,
          T' = m ∘ₗ TensorIsotypy.insertTensor (V := fun j => (Rp j).space.obj) u}) :
    (∀ y, T y ∈ W) ∧ ∃ c' : ℂ, ∀ y,
      (letI := (D₀).adelicTopology
       borelWhittakerCoefficient 𝒰 Ψ.toAddChar (T y)
        (e' * WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ w c hc ρ hJ s hs p)) =
        c' * L y := by
  classical
  let := (D₀).adelicTopology
  have := (D₀).adelic_isTopologicalGroup hOpen
  induction hT using Submodule.span_induction with
  | mem T' hT' =>
    obtain ⟨m, hm, u, rfl⟩ := hT'
    have hr0 := hℓL m
    have hr1 := hr0 hm
    obtain ⟨c', hc'⟩ := hr1
    refine ⟨fun y => hm.1 _, c' * ℓ ((Rp (TensorIsotypy.insertNew S w)).rep p u), fun y => ?_⟩
    have hslot : m (TensorIsotypy.insertTensor (V := fun j => (Rp j).space.obj)
        ((Rp (TensorIsotypy.insertNew S w)).rep p u) y) =
        Whittaker.rightTranslation ℂ (D₀).cocycle.Extension
          (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ w c hc ρ hJ s hs p)
          (m (TensorIsotypy.insertTensor (V := fun j => (Rp j).space.obj) u y)) :=
      (congrArg m (TensorIsotypy.slotRep_new_insertTensor hwS (fun j => (Rp j).rep) u p
        y)).symm.trans (hm.2 (TensorIsotypy.insertNew S w) p _)
    have h2 := hc' ((Rp (TensorIsotypy.insertNew S w)).rep p u) y
    have h3 := borelWhittakerCoefficient_mul_right 𝒰 Ψ.toAddChar
      (m (TensorIsotypy.insertTensor (V := fun j => (Rp j).space.obj) u y))
      (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ w c hc ρ hJ s hs p) e'
    exact h3.symm.trans ((congrArg (fun f => borelWhittakerCoefficient 𝒰 Ψ.toAddChar f e')
      hslot.symm).trans (h2.trans (mul_assoc _ _ _).symm))
  | zero =>
    refine ⟨fun y => zero_mem _, 0, fun y => ?_⟩
    exact (congrFun (borelWhittakerCoefficient_zero_fun 𝒰 Ψ.toAddChar) _).trans
      (zero_mul _).symm
  | add T₁ T₂ _ _ h₁ h₂ =>
    obtain ⟨h₁W, c₁, hc₁⟩ := h₁
    obtain ⟨h₂W, c₂, hc₂⟩ := h₂
    refine ⟨fun y => add_mem (h₁W y) (h₂W y), c₁ + c₂, fun y => ?_⟩
    exact (kpBorelWhittakerCoefficient_add hζ c hc ρ hJ s hs hOpen hπ σ hσ Ψ hdiag
      (hWC (h₁W y)) (hWC (h₂W y)) _).trans
      ((congrArg₂ (· + ·) (hc₁ y) (hc₂ y)).trans (add_mul _ _ _).symm)
  | smul a T₁ _ h₁ =>
    obtain ⟨h₁W, c₁, hc₁⟩ := h₁
    refine ⟨fun y => Submodule.smul_mem _ a (h₁W y), a * c₁, fun y => ?_⟩
    exact (kpBorelWhittakerCoefficient_smul hζ c hc ρ hJ s hs hOpen hπ σ hσ Ψ hdiag
      (hWC (h₁W y)) a _).trans
      ((congrArg (fun t => a * t) (hc₁ y)).trans (mul_assoc _ _ _).symm)

set_option maxHeartbeats 400000 in
/-- **Factorization along the new place.** Let `w ∉ S` and suppose that the Whittaker functionals
at `w` form a space of dimension `1`. Let `E` be a set of elements with trivial coordinate at `w`
and `Lp` a linear form on `⊗_{v ∈ insert w S} V(Rp v)` such that for every joint intertwiner `m`
into `W` for the places of `insert w S` and every `e ∈ E`, the coefficient `z ↦ W(m z)(e)` is a
multiple of `Lp`. Then there are linear forms `ℓ` on the factor at `w` and `L` on the factors at
`S` such that each coefficient `(u, y) ↦ W(m(y ⊗ u))(e)` is a multiple of `ℓ u · L y`. -/
theorem exists_borelWhittakerCoefficient_insertTensor_eq_mul [CompactSpace (AdeleQuotient K)]
    [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {ε : rootsOfUnity n K →* ℂˣ} {hε : Function.Injective ε}
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} (W' : Submodule ℂ ((D₀).cocycle.Extension → ℂ))
    (Ψ : UnitaryAdditiveCharacter (Adeles K)) (hdiag : ∀ k : K, Ψ (diagonal K k) = 1)
    (hW'C : letI := (D₀).adelicTopology; W' ≤ continuousRationalInvariantFunctions σ)
    {S : Finset (HeightOneSpectrum (𝓞 K))} {w : HeightOneSpectrum (𝓞 K)} (hwS : w ∉ S)
    (Rp : ∀ v : ↥(insert w S), KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v)
    (hb : Module.rank ℂ (kpWhittakerFunctionals
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ (TensorIsotypy.insertNew S w).1 c hc ρ)
      (Rp (TensorIsotypy.insertNew S w)).Dv (kpFinitePlace_natCast_ne_zero (TensorIsotypy.insertNew S w).1)
      (kpFiniteLocalAdditiveCharacter Ψ hdiag (TensorIsotypy.insertNew S w).1) (Rp (TensorIsotypy.insertNew S w)).rep) = 1)
    (E : Set (D₀).cocycle.Extension)
    (hE : ∀ e ∈ E, (D₀).placeCoordinate (.inl w : KTheory.NumberFieldPlace K) e = 1)
    (Lp : Module.Dual ℂ (⨂[ℂ] j : ↥(insert w S), (Rp j).space.obj))
    (hLp' : ∀ m ∈ TensorIsotypy.jointIntertwiners (fun j : ↥(insert w S) => (Rp j).rep)
      (fun j : ↥(insert w S) =>
        kpFinitePlaceRightTranslation (hζ := hζ) (c := c) (hJ := hJ) (hs := hs) j.1) W',
      ∀ e ∈ E, ∃ c' : ℂ, ∀ z : ⨂[ℂ] j : ↥(insert w S), (Rp j).space.obj,
        (letI := (D₀).adelicTopology
         borelWhittakerCoefficient 𝒰 Ψ.toAddChar (m z) e) = c' * Lp z) :
    ∃ (ℓ : Module.Dual ℂ (Rp (TensorIsotypy.insertNew S w)).space.obj)
    (L : Module.Dual ℂ (⨂[ℂ] i : S, (Rp (TensorIsotypy.insertIncl w i)).space.obj)),
    ∀ m ∈ TensorIsotypy.jointIntertwiners (fun j : ↥(insert w S) => (Rp j).rep)
      (fun j : ↥(insert w S) =>
        kpFinitePlaceRightTranslation (hζ := hζ) (c := c) (hJ := hJ) (hs := hs) j.1) W',
    ∀ e ∈ E, ∃ c' : ℂ, ∀ (u : (Rp (TensorIsotypy.insertNew S w)).space.obj)
      (y : ⨂[ℂ] i : S, (Rp (TensorIsotypy.insertIncl w i)).space.obj),
      (letI := (D₀).adelicTopology
       borelWhittakerCoefficient 𝒰 Ψ.toAddChar
        (m (TensorIsotypy.insertTensor (V := fun j => (Rp j).space.obj) u y)) e) =
        c' * (ℓ u * L y) := by
  classical
  by_cases hdeg : ∃ m ∈ TensorIsotypy.jointIntertwiners (fun j : ↥(insert w S) => (Rp j).rep)
      (fun j : ↥(insert w S) =>
        kpFinitePlaceRightTranslation (hζ := hζ) (c := c) (hJ := hJ) (hs := hs) j.1) W',
      ∃ e ∈ E, ∃ z : ⨂[ℂ] j : ↥(insert w S), (Rp j).space.obj,
        (letI := (D₀).adelicTopology
         borelWhittakerCoefficient 𝒰 Ψ.toAddChar (m z) e) ≠ 0
  · obtain ⟨m₀, hm₀, e₀, he₀, z₀, hz₀⟩ := hdeg
    have hq0 := hLp' m₀
    have hq1 := hq0 hm₀
    have hq2 := hq1 e₀
    have hq3 := hq2 he₀
    obtain ⟨c₀, hc₀⟩ := hq3
    have hc₀ne : c₀ ≠ 0 := by
      intro h0
      apply hz₀
      rw [hc₀ z₀, h0]
      exact zero_mul _
    have hLpW := apply_slotRep_eq_kpWhittakerCharacter_mul hζ c hc ρ hJ s hs hOpen hπ σ hσ Rp
      Ψ hdiag m₀ (fun z => hW'C (hm₀.1 z)) (fun v g y => hm₀.2 v g y) e₀
      (TensorIsotypy.insertNew S w) (hE e₀ he₀) Lp hc₀ne hc₀
    have hLpW' : ∀ (x : kpWhittakerSubgroup
        (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ (TensorIsotypy.insertNew S w).1 c hc ρ)
        (Rp (TensorIsotypy.insertNew S w)).Dv (kpFinitePlace_natCast_ne_zero (TensorIsotypy.insertNew S w).1))
        (z : ⨂[ℂ] j : ↥(insert w S), (Rp j).space.obj),
        Lp (TensorIsotypy.slotRep (fun j => (Rp j).rep) (TensorIsotypy.insertNew S w) x.val z) =
          (kpWhittakerCharacter (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ (TensorIsotypy.insertNew S w).1 c hc ρ)
            (Rp (TensorIsotypy.insertNew S w)).Dv (kpFinitePlace_natCast_ne_zero (TensorIsotypy.insertNew S w).1)
            (kpFiniteLocalAdditiveCharacter Ψ hdiag (TensorIsotypy.insertNew S w).1) x : ℂ) * Lp z := by
      with_reducible exact hLpW
    have key := exists_insertTensor_eq_mul_of_whittaker hζ c hc ρ hJ s hs Ψ hdiag hwS
      Rp hb Lp hLpW'
    obtain ⟨ℓ, L, hℓL⟩ := key
    refine ⟨ℓ, L, fun m hm e he => ?_⟩
    have hr0 := hLp' m
    have hr1 := hr0 hm
    have hr2 := hr1 e
    have hr3 := hr2 he
    obtain ⟨c', hc'⟩ := hr3
    exact ⟨c', fun u y => (hc' (TensorIsotypy.insertTensor (V := fun j => (Rp j).space.obj) u y)).trans
      (congrArg (fun t => c' * t) (hℓL u y))⟩
  · refine ⟨0, 0, fun m hm e he => ⟨0, fun u y => ?_⟩⟩
    exact (not_not.mp fun hne => hdeg ⟨m, hm, e, he, TensorIsotypy.insertTensor (V := fun j => (Rp j).space.obj) u y, hne⟩).trans
      (zero_mul _).symm

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- **Adding one place outside `S`.** Let `W` be a space of continuous rationally invariant
functions stable under right translation and isotypic for the local covers at the places of
`insert w S`, with irreducible realizations satisfying Schur's lemma, where `w ∉ S`. If the
Whittaker functionals at `w` form a space of dimension `1` and the rank-one property holds for
`insert w S`, realizations `Rp` and vectors spherical away from `insert w S ∪ A`, then it holds
for `S`, the restriction of `Rp` to `S` and vectors spherical away from `S ∪ insert w A`. -/
theorem kpWhittakerRankOneAt_insert [CompactSpace (AdeleQuotient K)]
    [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (W : Submodule ℂ ((D₀).cocycle.Extension → ℂ))
    (Ψ : UnitaryAdditiveCharacter (Adeles K)) (hdiag : ∀ k : K, Ψ (diagonal K k) = 1)
    (hWtr : ∀ h : (D₀).cocycle.Extension, ∀ f ∈ W,
      Whittaker.rightTranslation ℂ (D₀).cocycle.Extension h f ∈ W)
    (hWC : letI := (D₀).adelicTopology; W ≤ continuousRationalInvariantFunctions σ)
    (hirr : ∀ (v : HeightOneSpectrum (𝓞 K))
      (R : KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v), R.rep.IsIrreducible)
    (hSchur : ∀ (v : HeightOneSpectrum (𝓞 K))
      (R : KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v)
      (φ : R.rep.IntertwiningMap R.rep), ∃ a : ℂ, φ = a • Representation.IntertwiningMap.id R.rep)
    (hiso : ∀ (S : Finset (HeightOneSpectrum (𝓞 K)))
      (R : ∀ v : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v) (v : S),
      W ≤ ⨆ T ∈ TensorIsotypy.factorIntertwiners (fun w : S => (R w).rep)
        (fun w : S => kpFinitePlaceRightTranslation (hζ := hζ) (c := c) (hJ := hJ) (hs := hs) w.1)
        W v, LinearMap.range T)
    {S : Finset (HeightOneSpectrum (𝓞 K))} {A : Set (HeightOneSpectrum (𝓞 K))}
    {w : HeightOneSpectrum (𝓞 K)} (hwS : w ∉ S)
    (Rp : ∀ v : ↥(insert w S), KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v)
    (hb : Module.rank ℂ (kpWhittakerFunctionals
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ (TensorIsotypy.insertNew S w).1 c hc ρ)
      (Rp (TensorIsotypy.insertNew S w)).Dv (kpFinitePlace_natCast_ne_zero (TensorIsotypy.insertNew S w).1)
      (kpFiniteLocalAdditiveCharacter Ψ hdiag (TensorIsotypy.insertNew S w).1) (Rp (TensorIsotypy.insertNew S w)).rep) = 1)
    (IH : KPWhittakerRankOneAt hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W Ψ.toAddChar
      (insert w S) Subtype.val Rp A) :
    KPWhittakerRankOneAt hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W Ψ.toAddChar S
      (fun i : S => (TensorIsotypy.insertIncl w i).1)
      (fun i : S => Rp (TensorIsotypy.insertIncl w i)) (insert w A) := by
  classical
  obtain ⟨Lp, hLp⟩ := IH
  -- the places away from which the vectors are spherical
  let X : Set (KTheory.NumberFieldPlace K) :=
    Sum.inl '' ((S : Set (HeightOneSpectrum (𝓞 K))) ∪ insert w A)
  have hX : Sum.inl '' (((insert w S : Finset (HeightOneSpectrum (𝓞 K))) :
      Set (HeightOneSpectrum (𝓞 K))) ∪ A) = X := by
    congr 1
    ext v
    simp only [Finset.coe_insert, Set.mem_union, Set.mem_insert_iff, Finset.mem_coe]
    tauto
  let Φ : Set (((D₀).cocycle.Extension → ℂ) →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ)) :=
    {φ | ∃ k ∈ (D₀).liftedLevelAway X, φ = Whittaker.rightTranslation ℂ (D₀).cocycle.Extension k}
  let W' : Submodule ℂ ((D₀).cocycle.Extension → ℂ) := W ⊓ TensorIsotypy.fixedVectors Φ
  have hW'C : letI := (D₀).adelicTopology; W' ≤ continuousRationalInvariantFunctions σ := by
    intro f hf
    exact hWC (Submodule.mem_inf.mp hf).1
  let E : Set (D₀).cocycle.Extension :=
    {e' | (∀ v ∈ insert w S, (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e' = 1) ∧
      ∀ v : HeightOneSpectrum (𝓞 K), v ∉ insert w S → v ∉ A →
        (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e' ∈
          adelicTameLinearLevel kpNumberFieldIntegralRings (kpNumberFieldTamePlaces (K := K) n)
            (r + 1) (.inl v)}
  have hLp' : ∀ m ∈ TensorIsotypy.jointIntertwiners (fun j : ↥(insert w S) => (Rp j).rep)
      (fun j : ↥(insert w S) =>
        kpFinitePlaceRightTranslation (hζ := hζ) (c := c) (hJ := hJ) (hs := hs) j.1) W',
      ∀ e ∈ E, ∃ c' : ℂ, ∀ z : ⨂[ℂ] j : ↥(insert w S), (Rp j).space.obj,
        (letI := (D₀).adelicTopology
         borelWhittakerCoefficient 𝒰 Ψ.toAddChar (m z) e) = c' * Lp z := by
    intro m hm e he
    refine hLp m (fun y => (Submodule.mem_inf.mp (hm.1 y)).1) (fun v g y => hm.2 v g y)
      (fun y k hk x => ?_) e he.1 he.2
    rw [hX] at hk
    have hfix := (TensorIsotypy.mem_fixedVectors.mp (Submodule.mem_inf.mp (hm.1 y)).2) _
      ⟨k, hk, rfl⟩
    exact congrFun hfix x
  -- the factorization of `Lp` along the new place
  have hfac := exists_borelWhittakerCoefficient_insertTensor_eq_mul hζ c hc ρ hJ s hs
    hOpen hπ σ hσ W' Ψ hdiag hW'C hwS Rp hb E (fun e he => he.1 w (Finset.mem_insert_self w S)) Lp hLp'
  obtain ⟨ℓ, L, hℓL⟩ := hfac
  unfold KPWhittakerRankOneAt
  beta_reduce
  refine ⟨L, fun T hTW hTint hTinv e he htame => ?_⟩
  -- move the coordinate of `e` at `w` into the vector
  have hpex := exists_placeCoordinate_kpFinitePlaceAdelicEmbedding_eq hζ c hc ρ hJ s hs w
    ((D₀).placeCoordinate (.inl w) e)
  obtain ⟨p, hp⟩ := hpex
  have hee'ex : ∃ e' : (D₀).cocycle.Extension,
      e = e' * WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ w c hc ρ hJ s hs p :=
    ⟨e * (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ w c hc ρ hJ s hs p)⁻¹,
      (inv_mul_cancel_right e (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ w c hc ρ hJ s hs
        p)).symm⟩
  obtain ⟨e', hee'⟩ := hee'ex
  have hcoord_ne : ∀ v : HeightOneSpectrum (𝓞 K), v ≠ w →
      (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e' =
        (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e := by
    intro v hvw
    rw [hee', map_mul, placeCoordinate_kpFinitePlaceAdelicEmbedding_of_ne hζ c hc ρ hJ s hs w p
      (fun h => hvw (Sum.inl_injective h)), mul_one]
  have he' : ∀ v ∈ insert w S,
      (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e' = 1 := by
    intro v hv
    by_cases hvw : v = w
    · rw [hvw]
      have h1 : (D₀).placeCoordinate (.inl w : KTheory.NumberFieldPlace K) e =
          (D₀).placeCoordinate (.inl w : KTheory.NumberFieldPlace K) e' *
            (D₀).placeCoordinate (.inl w : KTheory.NumberFieldPlace K)
              (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ w c hc ρ hJ s hs p) := by
        rw [hee', map_mul]
      rw [← hp] at h1
      exact mul_right_cancel (h1.symm.trans (one_mul _).symm)
    · rw [hcoord_ne v hvw]
      exact he v ((Finset.mem_insert.mp hv).resolve_left hvw)
  have ht' : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ insert w S → v ∉ A →
      (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e' ∈
        adelicTameLinearLevel kpNumberFieldIntegralRings (kpNumberFieldTamePlaces (K := K) n)
          (r + 1) (.inl v) := by
    intro v hvS hvA
    have hvw : v ≠ w := fun h => hvS (h ▸ Finset.mem_insert_self w S)
    rw [hcoord_ne v hvw]
    refine htame v (fun h => hvS (Finset.mem_insert_of_mem h)) ?_
    rintro (h | h)
    · exact hvw h
    · exact hvA h
  -- `T` is a joint intertwiner into `W'`
  have hT : T ∈ TensorIsotypy.jointIntertwiners
      (fun i : S => (Rp (TensorIsotypy.insertIncl w i)).rep)
      (fun i : S => kpFinitePlaceRightTranslation (hζ := hζ) (c := c) (hJ := hJ) (hs := hs)
        (TensorIsotypy.insertIncl w i).1) W' := by
    refine ⟨fun y => Submodule.mem_inf.mpr ⟨hTW y, ?_⟩, fun i g y => hTint i g y⟩
    refine TensorIsotypy.mem_fixedVectors.mpr ?_
    rintro _ ⟨k, hk, rfl⟩
    exact funext fun x => hTinv y k hk x
  have hW' : W' ≤ LinearMap.range (TensorIsotypy.jointEval
      (fun j : ↥(insert w S) => (Rp j).rep)
      (fun j : ↥(insert w S) =>
        kpFinitePlaceRightTranslation (hζ := hζ) (c := c) (hJ := hJ) (hs := hs) j.1) W') := by
    refine TensorIsotypy.inf_fixedVectors_le_range_jointEval
      (commuting_kpFinitePlaceRightTranslation (insert w S)) (fun j => hSchur j.1 (Rp j)) ?_ ?_
      (TensorIsotypy.range_jointEval (commuting_kpFinitePlaceRightTranslation (insert w S))
        (fun j => hSchur j.1 (Rp j)) (hiso (insert w S) Rp)).ge
    · rintro _ ⟨k, -, rfl⟩ f hf
      exact hWtr k f hf
    · rintro _ ⟨k, hk, rfl⟩ j g f
      have hjX : (Sum.inl j.1 : KTheory.NumberFieldPlace K) ∈ X := by
        refine ⟨j.1, ?_, rfl⟩
        rcases Finset.mem_insert.mp j.2 with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
      exact rightTranslation_comm_kpFinitePlaceAdelicEmbedding hζ c hc ρ hJ s hs
        (placeCoordinate_eq_one_of_mem_liftedLevelAway hζ c hc ρ hJ s hs hk hjX) g f
  have hspan := TensorIsotypy.mem_span_comp_insertTensor (fun j : ↥(insert w S) => (Rp j).rep)
    (fun j : ↥(insert w S) =>
      kpFinitePlaceRightTranslation (hζ := hζ) (c := c) (hJ := hJ) (hs := hs) j.1) W'
    (commuting_kpFinitePlaceRightTranslation S) (fun i => hSchur _ _) hW' hT
  have hfin := exists_borelWhittakerCoefficient_eq_mul_of_mem_span hζ c hc ρ hJ s hs
    hOpen hπ σ hσ W' Ψ hdiag hW'C hwS Rp ℓ L e' (fun m hm => hℓL m hm e' ⟨he', ht'⟩) p hspan
  obtain ⟨-, c', hc'⟩ := hfin
  refine ⟨c', fun y => ?_⟩
  rw [hee']
  exact hc' y

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- **Adding one place.** Let `W` be a space of continuous rationally invariant functions stable
under right translation, isotypic for the local covers at every finite set of places, with
irreducible realizations satisfying Schur's lemma and with Whittaker functionals of dimension `1`
at every finite place not dividing `n`. If the rank-one property holds for vectors spherical away
from `S ∪ A` (for all `S`), it holds for vectors spherical away from `S ∪ insert w A`. -/
theorem kpWhittakerRankOneAway_insert [CompactSpace (AdeleQuotient K)]
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (W : Submodule ℂ ((D₀).cocycle.Extension → ℂ))
    (Ψ : UnitaryAdditiveCharacter (Adeles K)) (hdiag : ∀ k : K, Ψ (diagonal K k) = 1)
    (hWtr : ∀ h : (D₀).cocycle.Extension, ∀ f ∈ W,
      Whittaker.rightTranslation ℂ (D₀).cocycle.Extension h f ∈ W)
    (hWC : letI := (D₀).adelicTopology; W ≤ continuousRationalInvariantFunctions σ)
    (hirr : ∀ (v : HeightOneSpectrum (𝓞 K))
      (R : KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v), R.rep.IsIrreducible)
    (hSchur : ∀ (v : HeightOneSpectrum (𝓞 K))
      (R : KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v)
      (φ : R.rep.IntertwiningMap R.rep), ∃ a : ℂ, φ = a • Representation.IntertwiningMap.id R.rep)
    (hiso : ∀ (S : Finset (HeightOneSpectrum (𝓞 K)))
      (R : ∀ v : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v) (v : S),
      W ≤ ⨆ T ∈ TensorIsotypy.factorIntertwiners (fun w : S => (R w).rep)
        (fun w : S => kpFinitePlaceRightTranslation (hζ := hζ) (c := c) (hJ := hJ) (hs := hs) w.1)
        W v, LinearMap.range T)
    (hb : ∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) = 1 →
      ∀ R : KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v,
        Module.rank ℂ (kpWhittakerFunctionals (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
          R.Dv (kpFinitePlace_natCast_ne_zero v) (kpFiniteLocalAdditiveCharacter Ψ hdiag v)
          R.rep) = 1)
    (Rall : ∀ v : HeightOneSpectrum (𝓞 K), KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v)
    {A : Set (HeightOneSpectrum (𝓞 K))} (w : HeightOneSpectrum (𝓞 K))
    (IH : KPWhittakerRankOneAway hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W Ψ.toAddChar A) :
    KPWhittakerRankOneAway hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W Ψ.toAddChar (insert w A) := by
  classical
  intro S hS R
  by_cases hwS : w ∈ S
  · refine kpWhittakerRankOneAt_of_union_eq hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W Ψ.toAddChar
      ?_ (IH S hS R)
    ext v
    simp only [Set.mem_union, Set.mem_insert_iff, Finset.mem_coe]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | rfl | h)
      · exact Or.inl h
      · exact Or.inl hwS
      · exact Or.inr h
  have hwgood : HeightOneSpectrum.adicAbv K w (n : K) = 1 := by
    by_contra h
    exact hwS (hS w h)
  have hSp : ∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) ≠ 1 →
      v ∈ insert w S := fun v hv => Finset.mem_insert_of_mem (hS v hv)
  obtain ⟨Rp, hR⟩ : ∃ Rp : ∀ v : ↥(insert w S),
      KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v,
      (fun i : S => Rp (TensorIsotypy.insertIncl w i)) = R :=
    ⟨fun v => if h : v.1 ∈ S then R ⟨v.1, h⟩ else Rall v.1, funext fun i => dite_eq_left i.2⟩
  have hRR : HEq (fun i : S => Rp (TensorIsotypy.insertIncl w i)) R := heq_of_eq hR
  have hpl : (fun i : S => (TensorIsotypy.insertIncl w i).1) = Subtype.val := rfl
  have hbw := hb (TensorIsotypy.insertNew S w).1 hwgood (Rp (TensorIsotypy.insertNew S w))
  have IHw := IH (insert w S) hSp Rp
  have key := kpWhittakerRankOneAt_insert hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W Ψ hdiag hWtr
    hWC hirr hSchur hiso hwS Rp hbw IHw
  exact kpWhittakerRankOneAt_congr hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W Ψ.toAddChar
    hpl hRR key

omit [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension] in
/-- The coordinates of an element of the adelic cover at the finite places lie in the tame levels
outside a finite set of places. -/
theorem exists_finset_placeCoordinate_mem_adelicTameLinearLevel (e : (D₀).cocycle.Extension) :
    ∃ B : Finset (HeightOneSpectrum (𝓞 K)), ∀ v : HeightOneSpectrum (𝓞 K), v ∉ B →
      (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e ∈
        adelicTameLinearLevel kpNumberFieldIntegralRings (kpNumberFieldTamePlaces (K := K) n)
          (r + 1) (.inl v) := by
  have h : {i : KTheory.NumberFieldPlace K | e.right i ∉ adelicTameLinearLevel
      kpNumberFieldIntegralRings (kpNumberFieldTamePlaces (K := K) n) (r + 1) i}.Finite :=
    Filter.eventually_cofinite.mp e.right.eventually
  have h2 := h.preimage (f := Sum.inl) Sum.inl_injective.injOn
  refine ⟨h2.toFinset, fun v hv => ?_⟩
  by_contra hne
  exact hv (h2.mem_toFinset.mpr hne)

omit [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension] in
set_option maxHeartbeats 400000 in
/-- **Joint intertwiners are spherical away from a finite set.** Let `W` be stable under right
translation, with every element right invariant under the lifted levels away from some finite set
of places, and let `T` be a joint intertwiner into `W` for realizations at the places of `S` that
are irreducible and satisfy Schur's lemma. Then there is a finite set `A` of finite places such
that every `T y` is right invariant under the lifted levels away from `S ∪ A`: choose `y₀` with
`T y₀ ≠ 0` and `A` from the level of `T y₀`; for `k` in the lifted level away from `S ∪ A`,
`y ↦ T y (· k) - T y` is a joint intertwiner vanishing at `y₀`, hence zero. -/
theorem exists_finset_forall_mul_eq_of_mem_jointIntertwiners
    {ε : rootsOfUnity n K →* ℂˣ} {hε : Function.Injective ε}
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} (W : Submodule ℂ ((D₀).cocycle.Extension → ℂ))
    (hWtr : ∀ h : (D₀).cocycle.Extension, ∀ f ∈ W,
      Whittaker.rightTranslation ℂ (D₀).cocycle.Extension h f ∈ W)
    (hlevel : ∀ f ∈ W, ∃ X : Finset (KTheory.NumberFieldPlace K),
      ∀ k ∈ (D₀).liftedLevelAway (X : Set (KTheory.NumberFieldPlace K)), ∀ x, f (x * k) = f x)
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    (R : ∀ v : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v)
    (hirr : ∀ v : S, (R v).rep.IsIrreducible)
    (hSchur : ∀ (v : S) (φ : (R v).rep.IntertwiningMap (R v).rep),
      ∃ a : ℂ, φ = a • Representation.IntertwiningMap.id (R v).rep)
    {T : (⨂[ℂ] v : S, (R v).space.obj) →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ)}
    (hT : T ∈ TensorIsotypy.jointIntertwiners (fun v : S => (R v).rep)
      (fun v : S => kpFinitePlaceRightTranslation (hζ := hζ) (c := c) (hJ := hJ) (hs := hs) v.1)
      W) :
    ∃ A : Finset (HeightOneSpectrum (𝓞 K)), ∀ y, ∀ k ∈ (D₀).liftedLevelAway
      (Sum.inl '' ((S : Set (HeightOneSpectrum (𝓞 K))) ∪ A)), ∀ x, T y (x * k) = T y x := by
  classical
  by_cases h0 : ∀ y, T y = 0
  · refine ⟨∅, fun y k _ x => ?_⟩
    rw [h0 y]
    rfl
  push Not at h0
  obtain ⟨y₀, hy₀⟩ := h0
  have hy₀' : y₀ ≠ 0 := fun h => hy₀ (by rw [h, map_zero])
  have hX := hlevel (T y₀) (hT.1 y₀)
  obtain ⟨X, hXinv⟩ := hX
  refine ⟨X.preimage Sum.inl Sum.inl_injective.injOn, fun y k hk x => ?_⟩
  have hkX : k ∈ (D₀).liftedLevelAway (X : Set (KTheory.NumberFieldPlace K)) :=
    liftedLevelAway_inl_le hζ c hc ρ hJ s hs (fun v hv => Or.inr (Finset.mem_preimage.mpr hv)) hk
  let φ : ((D₀).cocycle.Extension → ℂ) →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ) :=
    Whittaker.rightTranslation ℂ (D₀).cocycle.Extension k - LinearMap.id
  have hφW : ∀ f ∈ W, φ f ∈ W := fun f hf => W.sub_mem (hWtr k f hf) hf
  have hφπ : ∀ (i : S)
      (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ i.1 c hc ρ).Extension) f,
      φ (kpFinitePlaceRightTranslation (hζ := hζ) (c := c) (hJ := hJ) (hs := hs) i.1 g f) =
        kpFinitePlaceRightTranslation (hζ := hζ) (c := c) (hJ := hJ) (hs := hs) i.1 g (φ f) := by
    intro i g f
    have hki : (D₀).placeCoordinate (.inl i.1) k = 1 :=
      placeCoordinate_eq_one_of_mem_liftedLevelAway hζ c hc ρ hJ s hs hk ⟨i.1, Or.inl i.2, rfl⟩
    have hcomm := rightTranslation_comm_kpFinitePlaceAdelicEmbedding hζ c hc ρ hJ s hs hki g f
    show Whittaker.rightTranslation ℂ (D₀).cocycle.Extension k
        (Whittaker.rightTranslation ℂ (D₀).cocycle.Extension
          (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ i.1 c hc ρ hJ s hs g) f) -
        Whittaker.rightTranslation ℂ (D₀).cocycle.Extension
          (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ i.1 c hc ρ hJ s hs g) f =
      Whittaker.rightTranslation ℂ (D₀).cocycle.Extension
        (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ i.1 c hc ρ hJ s hs g)
        (Whittaker.rightTranslation ℂ (D₀).cocycle.Extension k f - f)
    rw [hcomm, map_sub]
  let T' := TensorIsotypy.compIntertwiners φ hφW hφπ ⟨T, hT⟩
  have hT'y₀ : (T' : (⨂[ℂ] v : S, (R v).space.obj) →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ)) y₀ =
      0 := by
    show Whittaker.rightTranslation ℂ (D₀).cocycle.Extension k (T y₀) - T y₀ = 0
    rw [sub_eq_zero]
    funext x'
    exact hXinv k hkX x'
  have hT'0 := TensorIsotypy.eq_zero_of_apply_eq_zero (commuting_kpFinitePlaceRightTranslation S)
    hSchur T'.2 hy₀' hT'y₀
  have hTy : Whittaker.rightTranslation ℂ (D₀).cocycle.Extension k (T y) - T y = 0 :=
    LinearMap.congr_fun hT'0 y
  exact congrFun (sub_eq_zero.mp hTy) x

set_option maxHeartbeats 400000 in
/-- **The rank-one property away from every finite set**, by induction on the finite set from the
case `A = ∅` with `kpWhittakerRankOneAway_insert`. -/
theorem kpWhittakerRankOneAway_finset [CompactSpace (AdeleQuotient K)]
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (W : Submodule ℂ ((D₀).cocycle.Extension → ℂ))
    (Ψ : UnitaryAdditiveCharacter (Adeles K)) (hdiag : ∀ k : K, Ψ (diagonal K k) = 1)
    (hWtr : ∀ h : (D₀).cocycle.Extension, ∀ f ∈ W,
      Whittaker.rightTranslation ℂ (D₀).cocycle.Extension h f ∈ W)
    (hWC : letI := (D₀).adelicTopology; W ≤ continuousRationalInvariantFunctions σ)
    (hirr : ∀ (v : HeightOneSpectrum (𝓞 K))
      (R : KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v), R.rep.IsIrreducible)
    (hSchur : ∀ (v : HeightOneSpectrum (𝓞 K))
      (R : KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v)
      (φ : R.rep.IntertwiningMap R.rep), ∃ a : ℂ, φ = a • Representation.IntertwiningMap.id R.rep)
    (hiso : ∀ (S : Finset (HeightOneSpectrum (𝓞 K)))
      (R : ∀ v : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v) (v : S),
      W ≤ ⨆ T ∈ TensorIsotypy.factorIntertwiners (fun w : S => (R w).rep)
        (fun w : S => kpFinitePlaceRightTranslation (hζ := hζ) (c := c) (hJ := hJ) (hs := hs) w.1)
        W v, LinearMap.range T)
    (hb : ∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) = 1 →
      ∀ R : KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v,
        Module.rank ℂ (kpWhittakerFunctionals (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
          R.Dv (kpFinitePlace_natCast_ne_zero v) (kpFiniteLocalAdditiveCharacter Ψ hdiag v)
          R.rep) = 1)
    (Rall : ∀ v : HeightOneSpectrum (𝓞 K), KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v)
    (h0 : KPWhittakerRankOneAway hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W Ψ.toAddChar ∅)
    (A : Finset (HeightOneSpectrum (𝓞 K))) :
    KPWhittakerRankOneAway hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W Ψ.toAddChar
      (A : Set (HeightOneSpectrum (𝓞 K))) := by
  classical
  refine Finset.induction_on A ?_ ?_
  · rw [Finset.coe_empty]
    exact h0
  · intro w B _ ih
    rw [Finset.coe_insert]
    exact kpWhittakerRankOneAway_insert hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W Ψ hdiag hWtr hWC
      hirr hSchur hiso hb Rall w ih

set_option maxHeartbeats 400000 in
/-- **A common linear form for all levels.** Let `W` be stable under right translation, with every
element right invariant under the lifted levels away from some finite set of places, and let the
realizations at the places of `S` be irreducible and satisfy Schur's lemma. If the rank-one
property `KPWhittakerRankOneAt` holds for `S`, `R` and every finite set `A`, then there is one
linear form `L` on `⊗_{v ∈ S} V(R v)` such that for every joint intertwiner `T` into `W` and every
`e` trivial at the places of `S`, the Whittaker coefficient `y ↦ W(T y)(e)` is a multiple of `L`.
-/
theorem exists_dual_forall_borelWhittakerCoefficient_eq_mul [CompactSpace (AdeleQuotient K)]
    {ε : rootsOfUnity n K →* ℂˣ} {hε : Function.Injective ε}
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} (W : Submodule ℂ ((D₀).cocycle.Extension → ℂ))
    (ψ : AddChar (Adeles K) Circle)
    (hWtr : ∀ h : (D₀).cocycle.Extension, ∀ f ∈ W,
      Whittaker.rightTranslation ℂ (D₀).cocycle.Extension h f ∈ W)
    (hlevel : ∀ f ∈ W, ∃ X : Finset (KTheory.NumberFieldPlace K),
      ∀ k ∈ (D₀).liftedLevelAway (X : Set (KTheory.NumberFieldPlace K)), ∀ x, f (x * k) = f x)
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    (R : ∀ v : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v)
    (hirr : ∀ v : S, (R v).rep.IsIrreducible)
    (hSchur : ∀ (v : S) (φ : (R v).rep.IntertwiningMap (R v).rep),
      ∃ a : ℂ, φ = a • Representation.IntertwiningMap.id (R v).rep)
    (hRA : ∀ A : Finset (HeightOneSpectrum (𝓞 K)),
      KPWhittakerRankOneAt hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W ψ S Subtype.val R
        (A : Set (HeightOneSpectrum (𝓞 K)))) :
    ∃ L : Module.Dual ℂ (⨂[ℂ] v : S, (R v).space.obj),
      ∀ T : (⨂[ℂ] v : S, (R v).space.obj) →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ),
        (∀ y, T y ∈ W) →
        (∀ (v : S) (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
            (y : ⨂[ℂ] v : S, (R v).space.obj),
          T (TensorIsotypy.slotRep (fun v => (R v).rep) v g y) =
            Whittaker.rightTranslation ℂ (D₀).cocycle.Extension
              (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs g) (T y)) →
        ∀ e : (D₀).cocycle.Extension,
          (∀ v ∈ S, (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e = 1) →
          ∃ c' : ℂ, ∀ y : ⨂[ℂ] v : S, (R v).space.obj,
            (letI := (D₀).adelicTopology
             borelWhittakerCoefficient 𝒰 ψ (T y) e) = c' * L y := by
  classical
  let τ := {p : ((⨂[ℂ] v : S, (R v).space.obj) →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ)) ×
      (D₀).cocycle.Extension //
    (∀ y, p.1 y ∈ W) ∧
    (∀ (v : S) (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
        (y : ⨂[ℂ] v : S, (R v).space.obj),
      p.1 (TensorIsotypy.slotRep (fun v => (R v).rep) v g y) =
        Whittaker.rightTranslation ℂ (D₀).cocycle.Extension
          (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs g) (p.1 y)) ∧
    ∀ v ∈ S, (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) p.2 = 1}
  let adm : τ → Finset (HeightOneSpectrum (𝓞 K)) → Prop := fun t A =>
    (∀ y, ∀ k ∈ (D₀).liftedLevelAway
      (Sum.inl '' ((S : Set (HeightOneSpectrum (𝓞 K))) ∪ (A : Set (HeightOneSpectrum (𝓞 K))))),
      ∀ x, t.1.1 y (x * k) = t.1.1 y x) ∧
    ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → v ∉ (A : Set (HeightOneSpectrum (𝓞 K))) →
      (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) t.1.2 ∈
        adelicTameLinearLevel kpNumberFieldIntegralRings (kpNumberFieldTamePlaces (K := K) n)
          (r + 1) (.inl v)
  let coef : τ → (⨂[ℂ] v : S, (R v).space.obj) → ℂ := fun t y =>
    letI := (D₀).adelicTopology
    borelWhittakerCoefficient 𝒰 ψ (t.1.1 y) t.1.2
  have hsub : ∀ A A' : Finset (HeightOneSpectrum (𝓞 K)), A ⊆ A' →
      Sum.inl '' ((S : Set (HeightOneSpectrum (𝓞 K))) ∪ (A : Set (HeightOneSpectrum (𝓞 K)))) ⊆
        (Sum.inl '' ((S : Set (HeightOneSpectrum (𝓞 K))) ∪
          (A' : Set (HeightOneSpectrum (𝓞 K)))) : Set (KTheory.NumberFieldPlace K)) :=
    fun A A' h => Set.image_mono (Set.union_subset_union_right _ (Finset.coe_subset.mpr h))
  have hmono : ∀ t A A', A ⊆ A' → adm t A → adm t A' := by
    intro t A A' hAA' ht
    refine ⟨fun y k hk x => ht.1 y k
      (liftedLevelAway_anti hζ c hc ρ hJ s hs (hsub A A' hAA') hk) x, fun v hvS hvA' => ?_⟩
    exact ht.2 v hvS fun hvA => hvA' (hAA' hvA)
  have hex : ∀ t, ∃ A, adm t A := by
    intro t
    have hT : t.1.1 ∈ TensorIsotypy.jointIntertwiners (fun v : S => (R v).rep)
        (fun v : S => kpFinitePlaceRightTranslation (hζ := hζ) (c := c) (hJ := hJ) (hs := hs) v.1)
        W := ⟨t.2.1, t.2.2.1⟩
    have h1 := exists_finset_forall_mul_eq_of_mem_jointIntertwiners hζ c hc ρ hJ s hs W hWtr
      hlevel R hirr hSchur hT
    obtain ⟨A₁, hA₁⟩ := h1
    have h2 := exists_finset_placeCoordinate_mem_adelicTameLinearLevel hζ c hc ρ hJ s hs t.1.2
    obtain ⟨B, hB⟩ := h2
    refine ⟨A₁ ∪ B, fun y k hk x => hA₁ y k
      (liftedLevelAway_anti hζ c hc ρ hJ s hs (hsub A₁ (A₁ ∪ B) Finset.subset_union_left) hk) x,
      fun v _ hvA => hB v fun hvB => hvA (Finset.mem_union_right A₁ hvB)⟩
  have hrank : ∀ A, ∃ L : Module.Dual ℂ (⨂[ℂ] v : S, (R v).space.obj),
      ∀ t, adm t A → ∃ c' : ℂ, ∀ y, coef t y = c' * L y := by
    intro A
    have h1 := hRA A
    obtain ⟨L, hL⟩ := h1
    exact ⟨L, fun t ht => hL t.1.1 t.2.1 t.2.2.1 ht.1 t.1.2 t.2.2.2 ht.2⟩
  have key := exists_dual_forall_eq_mul_of_monotone adm hmono hex coef hrank
  obtain ⟨L, hL⟩ := key
  exact ⟨L, fun T hTW hTint e he => hL ⟨(T, e), hTW, hTint, he⟩⟩

set_option maxHeartbeats 400000 in
/-- The case `A = ∅` of the rank-one property, for every finite set `S` of finite places
containing the places dividing `n` and all realizations at the places of `S`, from the rank-one
property of Whittaker coefficients of vectors spherical away from `S` in the form of
`KPThetaSphericalWhittakerRankOneProperties`. -/
theorem kpWhittakerRankOneAway_empty_of_spherical [CompactSpace (AdeleQuotient K)]
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (W : Submodule ℂ ((D₀).cocycle.Extension → ℂ))
    (ψ : AddChar (Adeles K) Circle)
    (hsph : ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) ≠ 1 → v ∈ S) →
      ∀ R : ∀ v : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v,
      ∃ L : Module.Dual ℂ (KPRealizationTensorSpace R),
        ∀ T : KPRealizationTensorSpace R →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ),
          (∀ y, T y ∈ W) →
          (∀ (v : S) (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
            (y : KPRealizationTensorSpace R),
            T (kpRealizationTensorRep R v g y) =
              Whittaker.rightTranslation ℂ (D₀).cocycle.Extension
                (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs g) (T y)) →
          (∀ y, ∀ k ∈ (D₀).liftedLevelAway (Sum.inl '' (S : Set (HeightOneSpectrum (𝓞 K)))),
            ∀ x, T y (x * k) = T y x) →
          ∀ e : (D₀).cocycle.Extension,
            (∀ v ∈ S, (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e = 1) →
            (∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
              (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e ∈
                adelicTameLinearLevel kpNumberFieldIntegralRings
                  (kpNumberFieldTamePlaces (K := K) n) (r + 1) (.inl v)) →
            ∃ c' : ℂ, ∀ y : KPRealizationTensorSpace R,
              (letI := (D₀).adelicTopology
               borelWhittakerCoefficient 𝒰 ψ (T y) e) = c' * L y) :
    KPWhittakerRankOneAway hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W ψ ∅ := by
  intro S hS R
  have h1 := hsph S hS R
  obtain ⟨L, hL⟩ := h1
  refine ⟨L, fun T hTW hTint hTinv e he htame => ?_⟩
  have hTint' : ∀ (v : S)
      (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
      (y : KPRealizationTensorSpace R),
      T (kpRealizationTensorRep R v g y) =
        Whittaker.rightTranslation ℂ (D₀).cocycle.Extension
          (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs g) (T y) := by
    intro v g y
    have hslot := kpRealizationTensorRep_eq_slotRep R v
    exact (congrArg (fun p => T (p g y)) hslot).trans (hTint v g y)
  have hTinv' : ∀ y, ∀ k ∈ (D₀).liftedLevelAway (Sum.inl '' (S : Set (HeightOneSpectrum (𝓞 K)))),
      ∀ x, T y (x * k) = T y x := by
    intro y k hk x
    refine hTinv y k ?_ x
    rw [Set.union_empty]
    exact hk
  exact hL T hTW hTint' hTinv' e he (fun v hv => htame v hv (Set.notMem_empty v))

set_option maxHeartbeats 400000 in
/-- The conclusion of `exists_dual_forall_borelWhittakerCoefficient_eq_mul` in the form of
`KPThetaSemilocalWhittakerRankOneProperties`, with `KPRealizationTensorSpace` and
`kpRealizationTensorRep`. -/
theorem exists_dual_kpRealizationTensorSpace_of_tensor [CompactSpace (AdeleQuotient K)]
    {ε : rootsOfUnity n K →* ℂˣ} {hε : Function.Injective ε}
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} (W : Submodule ℂ ((D₀).cocycle.Extension → ℂ))
    (ψ : AddChar (Adeles K) Circle) {S : Finset (HeightOneSpectrum (𝓞 K))}
    (R : ∀ v : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v)
    (h : ∃ L : Module.Dual ℂ (⨂[ℂ] v : S, (R v).space.obj),
      ∀ T : (⨂[ℂ] v : S, (R v).space.obj) →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ),
        (∀ y, T y ∈ W) →
        (∀ (v : S) (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
            (y : ⨂[ℂ] v : S, (R v).space.obj),
          T (TensorIsotypy.slotRep (fun v => (R v).rep) v g y) =
            Whittaker.rightTranslation ℂ (D₀).cocycle.Extension
              (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs g) (T y)) →
        ∀ e : (D₀).cocycle.Extension,
          (∀ v ∈ S, (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e = 1) →
          ∃ c' : ℂ, ∀ y : ⨂[ℂ] v : S, (R v).space.obj,
            (letI := (D₀).adelicTopology
             borelWhittakerCoefficient 𝒰 ψ (T y) e) = c' * L y) :
    ∃ L : Module.Dual ℂ (KPRealizationTensorSpace R),
      ∀ T : KPRealizationTensorSpace R →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ),
        (∀ y, T y ∈ W) →
        (∀ (v : S) (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
          (y : KPRealizationTensorSpace R),
          T (kpRealizationTensorRep R v g y) =
            Whittaker.rightTranslation ℂ (D₀).cocycle.Extension
              (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs g) (T y)) →
        ∀ e : (D₀).cocycle.Extension,
          (∀ v ∈ S, (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e = 1) →
          ∃ c' : ℂ, ∀ y : KPRealizationTensorSpace R,
            (letI := (D₀).adelicTopology
             borelWhittakerCoefficient 𝒰 ψ (T y) e) = c' * L y := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L, fun T hTW hTint e he => ?_⟩
  have hTint' : ∀ (v : S)
      (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
      (y : ⨂[ℂ] v : S, (R v).space.obj),
      T (TensorIsotypy.slotRep (fun v => (R v).rep) v g y) =
        Whittaker.rightTranslation ℂ (D₀).cocycle.Extension
          (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs g) (T y) := by
    intro v g y
    have hslot := kpRealizationTensorRep_eq_slotRep R v
    exact (congrArg (fun p => T (p g y)) hslot).symm.trans (hTint v g y)
  exact hL T hTW hTint' e he

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
/-- **The rank-one property of the semilocal Whittaker coefficient from its inputs**: for the
number field cover built from the Hilbert symbol (`hcoeff`), the properties of the finite
components (`KPThetaFiniteComponentProperties`), of the exceptional residue
(`KPExceptionalResidueProperties`) and the rank-one property for vectors spherical away from `S`
(`KPThetaSphericalWhittakerRankOneProperties`) give `KPThetaSemilocalWhittakerRankOneProperties`.
-/
theorem kpThetaSemilocalWhittakerRankOneProperties_of_inputs
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε) [CompactSpace (AdeleQuotient K)]
    (hcoeff : ∀ (w : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1 + 1))
      (a b : (placeCompletion K w)ˣ),
      ρ w (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)
    (hfin : KPThetaFiniteComponentProperties hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε)
    (hres : KPExceptionalResidueProperties D₀ c hOpen hπ hA σ hσ ε)
    (hsph : KPThetaSphericalWhittakerRankOneProperties hζ c hc ρ hJ s hs ε hε hOpen hπ σ hσ) :
    KPThetaSemilocalWhittakerRankOneProperties hζ c hc ρ hJ s hs ε hε hOpen hπ σ hσ := by
  classical
  intro ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmero θ hθ hb S hS R ψ hψc hψK hψnt
  obtain ⟨Ψ, rfl⟩ : ∃ Ψ : UnitaryAdditiveCharacter (Adeles K), Ψ.toAddChar = ψ :=
    ⟨{ toAddChar := ψ
       continuous_toFun := hψc
       nontrivial := fun h => by
         obtain ⟨x, hx⟩ := hψnt
         exact hx (by rw [h]; rfl) }, rfl⟩
  have hdiag : ∀ k : K, Ψ (diagonal K k) = 1 := hψK
  let W : Submodule ℂ ((D₀).cocycle.Extension → ℂ) :=
    Submodule.span ℂ (θ '' kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω)
  have hres' := (hres ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmero).2 θ hθ
  have hWC : (letI := (D₀).adelicTopology; W ≤ continuousRationalInvariantFunctions σ) := by
    let := (D₀).adelicTopology
    rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    have H := (hres' f hf).1
    exact ⟨H.1, H.2.2.1⟩
  have hWtr : ∀ h : (D₀).cocycle.Extension, ∀ f ∈ W,
      Whittaker.rightTranslation ℂ (D₀).cocycle.Extension h f ∈ W := by
    intro h f hf
    have hle : W ≤ W.comap (Whittaker.rightTranslation ℂ (D₀).cocycle.Extension h) := by
      rw [Submodule.span_le]
      rintro _ ⟨g, hg, rfl⟩
      show Whittaker.rightTranslation ℂ (D₀).cocycle.Extension h (θ g) ∈ W
      rw [← (hres' g hg).2 h]
      exact Submodule.subset_span
        ⟨_, rightTranslation_mem_kpEisensteinSections D₀ c hOpen hπ hA σ hσ hg h, rfl⟩
    exact hle hf
  have hlevel : ∀ f ∈ W, ∃ X : Finset (KTheory.NumberFieldPlace K),
      ∀ k ∈ (D₀).liftedLevelAway (X : Set (KTheory.NumberFieldPlace K)), ∀ x, f (x * k) = f x := by
    intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨g, hg, rfl⟩
      exact (D₀).exists_finset_forall_mem_liftedLevelAway_mul_eq_of_hasFiniteLevel
        (hres' g hg).1.2.2.2.1
    · exact ⟨∅, fun k _ x => rfl⟩
    · rintro f₁ f₂ - - ⟨X₁, h₁⟩ ⟨X₂, h₂⟩
      refine ⟨X₁ ∪ X₂, fun k hk x => ?_⟩
      have hk₁ := liftedLevelAway_anti hζ c hc ρ hJ s hs
        (Finset.coe_subset.mpr (Finset.subset_union_left (s₂ := X₂))) hk
      have hk₂ := liftedLevelAway_anti hζ c hc ρ hJ s hs
        (Finset.coe_subset.mpr (Finset.subset_union_right (s₁ := X₁))) hk
      show f₁ (x * k) + f₂ (x * k) = f₁ x + f₂ x
      rw [h₁ k hk₁ x, h₂ k hk₂ x]
    · rintro a f₁ - ⟨X₁, h₁⟩
      refine ⟨X₁, fun k hk x => ?_⟩
      show a * f₁ (x * k) = a * f₁ x
      rw [h₁ k hk x]
  have hirr : ∀ (v : HeightOneSpectrum (𝓞 K))
      (R' : KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v), R'.rep.IsIrreducible :=
    fun v R' => R'.isIrreducible_rep hζ c hc ρ hJ s hs hcoeff hexc
  have hSchur : ∀ (v : HeightOneSpectrum (𝓞 K))
      (R' : KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v)
      (φ : R'.rep.IntertwiningMap R'.rep),
      ∃ a : ℂ, φ = a • Representation.IntertwiningMap.id R'.rep :=
    fun v R' => R'.exists_eq_smul_id hζ c hc ρ hJ s hs hcoeff hexc
  have hiso : ∀ (S' : Finset (HeightOneSpectrum (𝓞 K)))
      (R' : ∀ v : S', KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v) (v : S'),
      W ≤ ⨆ T ∈ TensorIsotypy.factorIntertwiners (fun w : S' => (R' w).rep)
        (fun w : S' => kpFinitePlaceRightTranslation (hζ := hζ) (c := c) (hJ := hJ) (hs := hs) w.1)
        W v, LinearMap.range T := by
    intro S' R' v
    have hlocal := hfin ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmero θ hθ v.1 (R' v).Dv
      (R' v).isHomeomorph (R' v).P (R' v).centralCharacter_eq (R' v).g (R' v).hg (R' v).μ
      (R' v).isHaarMeasure
    have htype := hlocal (by with_reducible_and_instances exact (R' v).I)
      (by with_reducible_and_instances exact (R' v).hasIntegral)
    with_reducible_and_instances
      exact KPFinitePlaceRealization.le_iSup_factorIntertwiners hζ c hc ρ hJ s hs R' v W htype
  have hb1 : ∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) = 1 →
      ∀ R' : KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v,
        Module.rank ℂ (kpWhittakerFunctionals
          (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) R'.Dv
          (kpFinitePlace_natCast_ne_zero v) (kpFiniteLocalAdditiveCharacter Ψ hdiag v)
          R'.rep) = 1 := by
    intro v hv R'
    have h := hb v hv R'.Dv R'.isHomeomorph R'.P R'.centralCharacter_eq R'.g R'.hg R'.μ
      R'.isHaarMeasure (by with_reducible_and_instances exact R'.I)
      (by with_reducible_and_instances exact R'.hasIntegral)
      (kpFiniteLocalAdditiveCharacter Ψ hdiag v)
    unfold KPFinitePlaceRealization.rep
    with_reducible_and_instances exact h
  have Rall : ∀ v : HeightOneSpectrum (𝓞 K),
      KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v := fun v =>
    Classical.choice (nonempty_kpFinitePlaceRealization_of_irreducible
      (h := kpFinitePlaceIrreducibleRealization_of_exceptional hζ c hc ρ hJ s hs ε hε hOpen hcoeff
        ω hω.1 hω.2.1 hexc v (hπ (.inl v))))
  have h0 := kpWhittakerRankOneAway_empty_of_spherical hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W
    Ψ.toAddChar (fun S' hS' R' => hsph ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmero θ hθ hb S' hS' R'
      Ψ.toAddChar hψc hψK hψnt)
  have hAway := kpWhittakerRankOneAway_finset hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W Ψ hdiag
    hWtr hWC hirr hSchur hiso hb1 Rall h0
  have hRA : ∀ A : Finset (HeightOneSpectrum (𝓞 K)),
      KPWhittakerRankOneAt hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W Ψ.toAddChar S Subtype.val R
        (A : Set (HeightOneSpectrum (𝓞 K))) := fun A => hAway A S hS R
  have hfinal := exists_dual_forall_borelWhittakerCoefficient_eq_mul hζ c hc ρ hJ s hs hOpen hπ σ
    hσ W Ψ.toAddChar hWtr hlevel R (fun v => hirr v.1 (R v)) (fun v => hSchur v.1 (R v)) hRA
  exact exists_dual_kpRealizationTensorSpace_of_tensor hζ c hc ρ hJ s hs hOpen hπ σ hσ W
    Ψ.toAddChar R hfinal

/-- **The rank-one property of the semilocal Whittaker coefficient from its inputs**: the
statements `KPThetaFiniteComponentStatement`, `KPExceptionalResidueStatement` and
`KPThetaSphericalWhittakerRankOneStatement` imply `KPThetaSemilocalWhittakerRankOneStatement`. -/
theorem kpThetaSemilocalWhittakerRankOne_of_inputs
    (hfin : KPThetaFiniteComponentStatement.{u}) (hres : KPExceptionalResidueStatement.{u})
    (hsph : KPThetaSphericalWhittakerRankOneStatement.{u}) :
    KPThetaSemilocalWhittakerRankOneStatement.{u} := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  exact kpThetaSemilocalWhittakerRankOneProperties_of_inputs hζ c hc ρ hJ s hs hOpen hπ _ _
    ε hε hcoeff (hfin K n hζ (r + 1) c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hres K n hζ (r + 1) c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hsph K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)

end Cover

end Langlands.KazhdanPatterson
