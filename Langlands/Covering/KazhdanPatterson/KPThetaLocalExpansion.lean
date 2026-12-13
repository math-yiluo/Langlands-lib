import Langlands.Covering.KazhdanPatterson.KPPlaceSplitKFinite
import Langlands.Covering.KazhdanPatterson.KPThetaOutsideCoordinates

/-! # Local interpolation of compact-finite sections on restricted families -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open GeneralLinear (BlockShape permutation)
open GeneralLinear.BlockShape (singletons singletonLevi singletonLeviUnits)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Manifold NNReal commutatorElement

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

open _root_.Topology
open scoped Classical


namespace TensorInterpolation
open RestrictedProductCocycleData

section Abstract

variable {ι : Type*} [DecidableEq ι] {M : ι → Type*} [∀ i, Group (M i)]
  {N : ∀ i, Subgroup (M i)} {A : Type*} [CommGroup A]
  {D : RestrictedProductCocycleData N A} {i : ι}
  {G U : Type*} [Group G] [AddCommGroup U] [Module ℂ U]

local notation "E" => D.cocycle.Extension
local notation "B" => D.RestrictedLocalCovers

/-- An interpolation formula at one place, using the local principal series in a
possibly different but equivalent realization. -/
structure Expansion (W : Submodule ℂ (E → ℂ)) (Φ : (D.localCocycle i).Extension ≃* G)
    (ρ : Representation ℂ G U) where
  val : G → U →ₗ[ℂ] ℂ
  act : ∀ a g u, val g (ρ a u) = val (g * a) u
  sep : ∀ u v, (∀ g, val g u = val g v) → u = v
  parts : ∀ f ∈ W, ∃ T : G → U → ↥W,
    (∀ q p (b : B), (T q p).val (D.coverMap b) =
      f (D.coverMap (D.replaceAt b i (Φ.symm q))) * val (Φ (b i)) p) ∧
    ∃ (s : Finset G) (p : G → U), f = ∑ q ∈ s, (T q (p q)).val

variable {W : Submodule ℂ (D.cocycle.Extension → ℂ)} {Φ : (D.localCocycle i).Extension ≃* G}
  {ρ : Representation ℂ G U} (X : Expansion W Φ ρ)

/-- Change the model of the local representation without changing the functions. -/
def Expansion.transport {U' : Type*} [AddCommGroup U'] [Module ℂ U']
    {ρ' : Representation ℂ G U'} (e : U' ≃ₗ[ℂ] U) (he : ∀ a u, e (ρ' a u) = ρ a (e u)) :
    Expansion W Φ ρ' where
  val g := (X.val g).comp e.toLinearMap
  act a g u := by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, X.act]
  sep u v h := e.injective (X.sep _ _ h)
  parts f hf := by
    obtain ⟨T, ht, s, p, hp⟩ := X.parts f hf
    refine ⟨fun q u => T q (e u), fun q u => ht q (e u), s, fun q => e.symm (p q), ?_⟩
    simpa only [e.apply_symm_apply] using hp

private theorem replace_twice (b : B) (x y : (D.localCocycle i).Extension) :
    D.replaceAt (D.replaceAt b i x) i y = D.replaceAt b i y := by
  apply RestrictedProduct.ext
  intro j
  by_cases h : j = i
  · subst j; simp
  · rw [replaceAt_apply_of_ne _ h, replaceAt_apply_of_ne _ h, replaceAt_apply_of_ne _ h]

private theorem replace_same (b : B) (i : ι) : D.replaceAt b i (b i) = b := by
  apply RestrictedProduct.ext
  intro j
  by_cases h : j = i
  · subst j; simp
  · rw [replaceAt_apply_of_ne _ h]

private theorem Expansion.slice {f : E → ℂ} (hf : f ∈ W) (b : B) :
    ∃ p, ∀ k, f (D.coverMap (D.replaceAt b i k)) = X.val (Φ k) p := by
  obtain ⟨T, ht, s, p, hp⟩ := X.parts f hf
  refine ⟨∑ q ∈ s, f (D.coverMap (D.replaceAt b i (Φ.symm q))) • p q, fun k => ?_⟩
  conv_lhs => rw [hp, Finset.sum_apply]
  rw [map_sum]
  exact Finset.sum_congr rfl fun q _ => by
    rw [ht, replace_twice, replaceAt_apply_self, map_smul, smul_eq_mul]

private theorem Expansion.fixed {f : E → ℂ} (hf : f ∈ W)
    (hl : ∀ k ∈ D.liftedLevel i, ∀ x, f (x * D.localEmbedding i k) = f x) (b : B) :
    ∃ p, (∀ k ∈ D.liftedLevel i, ρ (Φ k) p = p) ∧
      ∀ k, f (D.coverMap (D.replaceAt b i k)) = X.val (Φ k) p := by
  obtain ⟨p, hp⟩ := X.slice hf b
  refine ⟨p, fun k hk => X.sep _ _ ?_, hp⟩
  intro g
  obtain ⟨y, rfl⟩ := Φ.surjective g
  rw [X.act, ← map_mul, ← hp, ← hp, ← D.coverMap_replaceAt_mul_localEmbedding, hl _ hk]

include X in
/-- Uniqueness up to scalars at the local level gives a two-function swap identity. -/
theorem Expansion.swap
    (hline : ∀ p q, p ≠ 0 → (∀ k ∈ D.liftedLevel i, ρ (Φ k) p = p) →
      (∀ k ∈ D.liftedLevel i, ρ (Φ k) q = q) → ∃ a : ℂ, q = a • p)
    {f g : E → ℂ} (hf : f ∈ W) (hg : g ∈ W)
    (hl : ∀ k ∈ D.liftedLevel i, ∀ x, f (x * D.localEmbedding i k) = f x)
    (hl' : ∀ k ∈ D.liftedLevel i, ∀ x, g (x * D.localEmbedding i k) = g x) (x y : B) :
    f (D.coverMap x) * g (D.coverMap y) =
      f (D.coverMap (D.replaceAt x i (y i))) * g (D.coverMap (D.replaceAt y i (x i))) := by
  obtain ⟨p, hpf, hp⟩ := X.fixed hf hl x
  obtain ⟨q, hqf, hq⟩ := X.fixed hg hl' y
  have hx := hp (x i)
  have hy := hq (y i)
  rw [replace_same] at hx hy
  rw [hx, hy, hp, hq]
  by_cases h : p = 0
  · simp [h]
  obtain ⟨a, rfl⟩ := hline p q h hpf hqf
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

private theorem place_eval {f : E → ℂ} {s : (D.localCocycle i).Extension → ℂ}
    (h : D.IsCentrallyCompatible i f s) (b : B) (q : (D.localCocycle i).Extension) :
    D.placeSection i f q s (D.coverMap b) = f (D.coverMap (D.replaceAt b i q)) * s (b i) := by
  rw [D.coverMap_eq_mul_localEmbedding b i, D.placeSection_mul_localEmbedding_eq h
    (D.coverMap_mul_inv_mulSingle_mem_localCommutant b i)]
  congr 2
  let j := RestrictedProduct.mulSingleMonoidHom D.liftedLevel i
  change D.coverMap (b * (j (b i))⁻¹) * D.coverMap (j q) = D.coverMap (b * j ((b i)⁻¹ * q))
  rw [← map_mul, mul_assoc, map_mul j, map_inv j]

end Abstract
section Membership

open Langlands.Global Langlands.Covering.GenuineAutomorphic NumberField IsDedekindDomain
open scoped Classical

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {Dσ : LocalSplitData (projection σ)} {εσ : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0) (P : KPPrincipalSeriesCharacter σ Dσ εσ)
  {K : Type*} [Field K] [NumberField K] {A : Type*} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hA : ∀ a : A, a ^ n = 1)
  {v : HeightOneSpectrum (𝓞 K)} {Φ : (D.localCocycle (.inl v)).Extension ≃* σ.Extension}

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology

variable {s : RationalGL K r →* D.cocycle.Extension}
  (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) s)
  {H : ∀ w, Subgroup (D.localCocycle w).Extension}
  (hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
  (ω' : kpAdelicLocalProduct D H →* ℂˣ)

local notation "E" => D.cocycle.Extension
local notation "C" => infiniteCompactPreimage (kpNumberFieldAdelicProjection D)
set_option hygiene false in
local notation "τ" => (Whittaker.rightTranslation ℂ E).comp (C).subtype
set_option hygiene false in
local notation "V" => (FiniteVectors.subrepresentation τ).toSubmodule
include hOpen hA in
theorem nonempty_expansion
    (hΦ : @Continuous _ _ _ Dσ.topology Φ) (hΦs : @Continuous _ _ Dσ.topology _ Φ.symm)
    (hU₁ : ∀ u ∈ kpBorelRadical Dσ hn, Φ.symm u ∈ kpLocalLiftedUnipotent D hA (.inl v))
    (hU₂ : ∀ y ∈ kpLocalLiftedUnipotent D hA (.inl v), Φ y ∈ kpBorelRadical Dσ hn)
    (hH : ∀ z ∈ H (.inl v), ∃ a : P.subgroup,
      ((a : leviPreimage (BlockShape.singletons r) σ) : σ.Extension) = Φ z)
    (hHP : ∀ a : P.subgroup,
      Φ.symm ((a : leviPreimage (BlockShape.singletons r) σ) : σ.Extension) ∈ H (.inl v))
    (hchar : ∀ a : P.subgroup,
      (kpBorelHalfModulus Dσ hn a : ℂ) * (P.character a : ℂ) =
        (ω' ⟨_, localEmbedding_mem_kpAdelicLocalProduct D H _ (hHP a)⟩ : ℂ) *
          (borelHalfModulus (kpNumberFieldAdelicProjection D)
            ⟨_, hB (localEmbedding_mem_kpAdelicLocalProduct D H _ (hHP a))⟩ : ℂ))
    (hcent : ∀ z ∈ Subgroup.center (D.localCocycle (.inl v)).Extension, z ∈ H (.inl v))
    : letI := Dσ.topology
      Nonempty (Expansion (borelInducedFunctions (kpNumberFieldAdelicProjection D) U
        (kpAdelicLocalProduct D H) hB ω' ⊓ V) Φ (P.principalSeries hn).obj.representation) := by
  let : TopologicalSpace σ.Extension := Dσ.topology
  let : IsTopologicalGroup σ.Extension := Dσ.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := Dσ.nonarchimedeanGroup
  refine ⟨⟨P.scalarValueLinear hn, fun a g p => P.scalarValue_action hn a g p,
    fun p q h => P.scalarValue_injective hn (funext h), ?_⟩⟩
  rintro F₀ ⟨hF₀,hfin⟩
  have hF₀' := hF₀
  obtain ⟨-, -, hFl, hFm, hFu⟩ := hF₀'
  have hΩ : ∀ (a : P.subgroup) (e : D.cocycle.Extension),
      F₀ (D.localEmbedding (.inl v) (Φ.symm ((a : leviPreimage (BlockShape.singletons r) σ) :
          σ.Extension)) * e) =
        (kpBorelHalfModulus Dσ hn a : ℂ) * (P.character a : ℂ) * F₀ e := by
    intro a e
    rw [hchar a]
    exact hFm ⟨_, localEmbedding_mem_kpAdelicLocalProduct D H _ (hHP a)⟩ e
  have hU : ∀ u ∈ kpBorelRadical Dσ hn, ∀ e,
      F₀ (D.localEmbedding (.inl v) (Φ.symm u) * e) = F₀ e := fun u hu e =>
    apply_localEmbedding_mul_of_mem_kpLocalLiftedUnipotent D hA U.lift U.isUnipotentLift hFu
      (.inl v) (hU₁ u hu) e
  have hψ : Continuous fun k : σ.Extension => D.localEmbedding (.inl v) (Φ.symm k) :=
    (D.continuous_localEmbedding hOpen (.inl v)).comp hΦs
  have hN : (fun k : σ.Extension => D.localEmbedding (.inl v) (Φ.symm k)) ⁻¹'
      {y | AdelicGL.infinite K r (kpNumberFieldAdelicProjection D y) = 1 →
        ∀ e, F₀ (e * y) = F₀ e} ∈ 𝓝 (1 : σ.Extension) :=
    hψ.continuousAt.preimage_mem_nhds (by simp only [map_one]; exact hFl)
  obtain ⟨K', hK'⟩ := NonarchimedeanGroup.is_nonarchimedean _ hN
  have hK : ∀ k ∈ K', ∀ e, F₀ (e * D.localEmbedding (.inl v) (Φ.symm k)) = F₀ e :=
    fun k hk e => hK' hk (infinite_kpNumberFieldAdelicProjection_localEmbedding D v _) e
  obtain ⟨X, f, hsum⟩ := exists_finset_eq_sum_placeSection hn P F₀ hU hΩ K' hK
  have heq : F₀ = ∑ x ∈ X, placeIntertwiner hn P D (.inl v) Φ F₀ x (f x) := by
    funext g
    rw [hsum g, Finset.sum_apply]
    rfl
  have hcent' : ∀ z ∈ Subgroup.center (D.localCocycle (.inl v)).Extension, ∃ a : P.subgroup,
      ((a : leviPreimage (BlockShape.singletons r) σ) : σ.Extension) = Φ z :=
    fun z hz => hH z (hcent z hz)
  refine ⟨fun x p => ⟨placeIntertwiner hn P D (.inl v) Φ F₀ x p, ⟨?_, ?_⟩⟩, ?_, X, f, heq⟩
  · exact placeIntertwiner_mem_borelInducedFunctions hn P hOpen hA U hB ω' hΦ hU₂ hH hHP hchar
      hcent hF₀ x p
  · exact placeSection_mem_infiniteCompactFinite
      (isCentrallyCompatible_scalarValue hn P F₀ hΩ hcent' p) hfin _
  · intro x p b
    exact place_eval (isCentrallyCompatible_scalarValue hn P F₀ hΩ hcent' p) b (Φ.symm x)

end Membership
end TensorInterpolation
end Langlands.KazhdanPatterson
