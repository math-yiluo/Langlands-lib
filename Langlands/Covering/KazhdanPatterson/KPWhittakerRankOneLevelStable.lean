import Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerRankOneReduction

/-!
# Rank one at a finite set of places under translation by the integral levels only

The lemmas of `Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerRankOneReduction` that
add finite places one at a time and remove the auxiliary finite set assume that the space `W` is
stable under right translation by every element of the adelic cover. Their proofs translate only
by elements of the lifted level away from the empty set of places, `D.liftedLevelAway ∅`. This
module proves the same lemmas under the hypothesis that `W` is stable under right translation by
the elements of `D.liftedLevelAway ∅`, with the same proofs. The names carry the suffix
`_of_levelStable`.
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

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- **Adding one place outside `S`.** Let `W` be a space of continuous rationally invariant
functions stable under right translation by the lifted levels away from the empty set of places
(`D.liftedLevelAway ∅`) and isotypic for the local covers at the places of `insert w S`, with
irreducible realizations satisfying Schur's lemma, where `w ∉ S`. If the
Whittaker functionals at `w` form a space of dimension `1` and the rank-one property holds for
`insert w S`, realizations `Rp` and vectors spherical away from `insert w S ∪ A`, then it holds
for `S`, the restriction of `Rp` to `S` and vectors spherical away from `S ∪ insert w A`. -/
theorem kpWhittakerRankOneAt_insert_of_levelStable [CompactSpace (AdeleQuotient K)]
    [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (W : Submodule ℂ ((D₀).cocycle.Extension → ℂ))
    (Ψ : UnitaryAdditiveCharacter (Adeles K)) (hdiag : ∀ k : K, Ψ (diagonal K k) = 1)
    (hWtr : ∀ h ∈ (D₀).liftedLevelAway (∅ : Set (KTheory.NumberFieldPlace K)), ∀ f ∈ W,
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
    · rintro _ ⟨k, hk, rfl⟩ f hf
      exact hWtr k (liftedLevelAway_anti hζ c hc ρ hJ s hs (Set.empty_subset X) hk) f hf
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
under right translation by `D.liftedLevelAway ∅`, isotypic for the local covers at every finite
set of places, with
irreducible realizations satisfying Schur's lemma and with Whittaker functionals of dimension `1`
at every finite place not dividing `n`. If the rank-one property holds for vectors spherical away
from `S ∪ A` (for all `S`), it holds for vectors spherical away from `S ∪ insert w A`. -/
theorem kpWhittakerRankOneAway_insert_of_levelStable [CompactSpace (AdeleQuotient K)]
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (W : Submodule ℂ ((D₀).cocycle.Extension → ℂ))
    (Ψ : UnitaryAdditiveCharacter (Adeles K)) (hdiag : ∀ k : K, Ψ (diagonal K k) = 1)
    (hWtr : ∀ h ∈ (D₀).liftedLevelAway (∅ : Set (KTheory.NumberFieldPlace K)), ∀ f ∈ W,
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
  have key := kpWhittakerRankOneAt_insert_of_levelStable hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W Ψ
    hdiag hWtr
    hWC hirr hSchur hiso hwS Rp hbw IHw
  exact kpWhittakerRankOneAt_congr hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W Ψ.toAddChar
    hpl hRR key

omit [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension] in
set_option maxHeartbeats 400000 in
/-- **Joint intertwiners are spherical away from a finite set.** Let `W` be stable under right
translation by `D.liftedLevelAway ∅`, with every element right invariant under the lifted levels
away from some finite set
of places, and let `T` be a joint intertwiner into `W` for realizations at the places of `S` that
are irreducible and satisfy Schur's lemma. Then there is a finite set `A` of finite places such
that every `T y` is right invariant under the lifted levels away from `S ∪ A`: choose `y₀` with
`T y₀ ≠ 0` and `A` from the level of `T y₀`; for `k` in the lifted level away from `S ∪ A`,
`y ↦ T y (· k) - T y` is a joint intertwiner vanishing at `y₀`, hence zero. -/
theorem exists_finset_forall_mul_eq_of_mem_jointIntertwiners_of_levelStable
    {ε : rootsOfUnity n K →* ℂˣ} {hε : Function.Injective ε}
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} (W : Submodule ℂ ((D₀).cocycle.Extension → ℂ))
    (hWtr : ∀ h ∈ (D₀).liftedLevelAway (∅ : Set (KTheory.NumberFieldPlace K)), ∀ f ∈ W,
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
  have hk0 : k ∈ (D₀).liftedLevelAway (∅ : Set (KTheory.NumberFieldPlace K)) :=
    liftedLevelAway_anti hζ c hc ρ hJ s hs (Set.empty_subset _) hkX
  have hφW : ∀ f ∈ W, φ f ∈ W := fun f hf => W.sub_mem (hWtr k hk0 f hf) hf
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
case `A = ∅` with `kpWhittakerRankOneAway_insert_of_levelStable`. -/
theorem kpWhittakerRankOneAway_finset_of_levelStable [CompactSpace (AdeleQuotient K)]
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (W : Submodule ℂ ((D₀).cocycle.Extension → ℂ))
    (Ψ : UnitaryAdditiveCharacter (Adeles K)) (hdiag : ∀ k : K, Ψ (diagonal K k) = 1)
    (hWtr : ∀ h ∈ (D₀).liftedLevelAway (∅ : Set (KTheory.NumberFieldPlace K)), ∀ f ∈ W,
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
    exact kpWhittakerRankOneAway_insert_of_levelStable hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε ω W Ψ
      hdiag hWtr hWC hirr hSchur hiso hb Rall w ih

set_option maxHeartbeats 400000 in
/-- **A common linear form for all levels.** Let `W` be stable under right translation by
`D.liftedLevelAway ∅`, with every element right invariant under the lifted levels away from some
finite set of places, and let the
realizations at the places of `S` be irreducible and satisfy Schur's lemma. If the rank-one
property `KPWhittakerRankOneAt` holds for `S`, `R` and every finite set `A`, then there is one
linear form `L` on `⊗_{v ∈ S} V(R v)` such that for every joint intertwiner `T` into `W` and every
`e` trivial at the places of `S`, the Whittaker coefficient `y ↦ W(T y)(e)` is a multiple of `L`.
-/
theorem exists_dual_forall_borelWhittakerCoefficient_eq_mul_of_levelStable
    [CompactSpace (AdeleQuotient K)]
    {ε : rootsOfUnity n K →* ℂˣ} {hε : Function.Injective ε}
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} (W : Submodule ℂ ((D₀).cocycle.Extension → ℂ))
    (ψ : AddChar (Adeles K) Circle)
    (hWtr : ∀ h ∈ (D₀).liftedLevelAway (∅ : Set (KTheory.NumberFieldPlace K)), ∀ f ∈ W,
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
    have h1 := exists_finset_forall_mul_eq_of_mem_jointIntertwiners_of_levelStable hζ c hc ρ hJ s hs W
      hWtr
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

end Cover

end Langlands.KazhdanPatterson
