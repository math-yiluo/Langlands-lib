import Batteries.Tactic.OpenPrivate
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLocalFactorizationReduction
import Langlands.Covering.KazhdanPatterson.KPThetaPlaceKernelSectionsStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueLocalFactorizationProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationStatement
import Langlands.Covering.KazhdanPatterson.KPLocalLongSpherical
import Langlands.Covering.KazhdanPatterson.KPIntertwiningConvergenceProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalLocalComponentProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalRootData
import Langlands.Covering.KazhdanPatterson.KPFiniteSphericalFactor
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceSphericalData
import Langlands.Covering.KazhdanPatterson.KPLocalSplitDataOfTopology
import Langlands.Covering.KazhdanPatterson.KPRationalTorusSumPureTensor
import Langlands.Covering.KazhdanPatterson.KPPlaceSectionPureTensor
import Langlands.Covering.AdeleCovolumeHaar
import Langlands.Global.AdelicEisensteinContinuationLocalFrechet

/-!
# Reduction of the vanishing of residues of pure tensors with a factor in the local kernel

This module proves that `KPThetaPlaceKernelSectionsStatement` follows from
`KPExceptionalGlobalKernelStatement` and `KPEisensteinContinuationStatement`
(`kpThetaPlaceKernelSectionsStatement_of_inputs`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open private isKPExceptionalResidue_of_subset from Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLocalFactorizationReduction

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open GeneralLinear (BlockShape permutation)
open NormalizedTwoCocycle.Extension (projection inl sectionMap)
open scoped Manifold

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

section RankZero

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {A : Type*} [CommGroup A]

/-- For `GL_0` the long intertwining integral is the identity: the domain of integration is a
point, and the lifts of the longest permutation and of the unipotent element are trivial. -/
theorem kpLocalLongIntertwiningIntegral_of_rank_zero
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) 0) A)
    (hA : ∀ a : A, a ^ n = 1) (v : KTheory.NumberFieldPlace K)
    (μv : @Measure (placeCompletion K v) (borel (placeCompletion K v)))
    (φ : (D.localCocycle v).Extension → ℂ) (g : (D.localCocycle v).Extension) :
    kpLocalLongIntertwiningIntegral D hA v μv φ g = φ g := by
  let : MeasurableSpace (placeCompletion K v) := borel _
  have : IsEmpty (permutationInversions 0 (Fin.revPerm (n := 0))⁻¹) := ⟨fun p => p.1.1.elim0⟩
  have h1 : sectionMap (D.localCocycle v)
      (GroupScheme.GeneralLinear.permGL (placeCompletion K v) (Fin.revPerm (n := 0))) = 1 :=
    NormalizedTwoCocycle.Extension.ext rfl (Subsingleton.elim _ _)
  have h2 : ∀ Y, kpLocalUpperUnipotentLift D hA v (weylInversionUnipotent Fin.revPerm Y) = 1 :=
    fun Y => by
      rw [show weylInversionUnipotent Fin.revPerm Y = 1 from Subsingleton.elim _ _, map_one]
  unfold kpLocalLongIntertwiningIntegral
  simp only [h1, h2, inv_one, one_mul]
  rw [Measure.pi_of_empty]
  simp

end RankZero

section ScalarValueZero

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- A principal series vector whose scalar value function is `φ ∘ e` with `φ = 0` is zero. -/
theorem KPPrincipalSeriesCharacter.eq_zero_of_scalarValue_eq_comp
    (P : KPPrincipalSeriesCharacter σ D ε) (hn : (n : F) ≠ 0) {X : Type*}
    (x : letI := D.topology; (P.principalSeries hn).obj) {φ : X → ℂ} {e : σ.Extension → X}
    (hx : P.scalarValue hn x = fun y => φ (e y)) (hφ : φ = 0) : x = 0 := by
  apply P.scalarValue_injective hn
  rw [hx, hφ]
  funext y
  exact ((P.scalarValueLinear hn y).map_zero).symm

end ScalarValueZero

section Translation

variable {G X V ι : Type*} [Group G] [Group X] [AddCommGroup V] [Module ℂ V]

/-- Sums over left translates commute with right translation: if `L` intertwines `ρ` with right
translation through `j`, then so does `x ↦ (g ↦ ∑' q, L x (a q * g))`, pointwise. -/
theorem tsum_apply_left_mul_rightTranslation (ρ : Representation ℂ G V) (j : G →* X)
    (L : V →ₗ[ℂ] (X → ℂ)) (a : ι → X)
    (hL : ∀ h x, L (ρ h x) = Whittaker.rightTranslation ℂ X (j h) (L x)) (h : G) (x : V) (g : X) :
    ∑' q, L (ρ h x) (a q * g) =
      Whittaker.rightTranslation ℂ X (j h) (fun g => ∑' q, L x (a q * g)) g := by
  simp only [hL]
  exact tsum_congr fun q => congrArg (L x) (mul_assoc _ _ _)

/-- **Sums over left translates as an intertwining map.** If `L` intertwines `ρ` with right
translation through `j` and every sum `∑' q, L x (a q * g)` has finitely many nonzero terms,
then `x ↦ (g ↦ ∑' q, L x (a q * g))` is a linear map intertwining `ρ` with right translation
through `j`. -/
theorem exists_linearMap_tsum_left_mul (ρ : Representation ℂ G V) (j : G →* X)
    (L : V →ₗ[ℂ] (X → ℂ)) (a : ι → X)
    (hfin : ∀ x g, (Function.support fun q => L x (a q * g)).Finite)
    (hL : ∀ h x, L (ρ h x) = Whittaker.rightTranslation ℂ X (j h) (L x)) :
    ∃ T : V →ₗ[ℂ] (X → ℂ), (∀ x g, T x g = ∑' q, L x (a q * g)) ∧
      ∀ h x, T (ρ h x) = Whittaker.rightTranslation ℂ X (j h) (T x) := by
  refine ⟨{ toFun := fun x g => ∑' q, L x (a q * g)
            map_add' := fun x x' => ?_
            map_smul' := fun c x => ?_ }, fun x g => rfl, fun h x => ?_⟩
  · funext g
    simp only [map_add, Pi.add_apply]
    exact (summable_of_hasFiniteSupport (hfin x g)).tsum_add
      (summable_of_hasFiniteSupport (hfin x' g))
  · funext g
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact tsum_mul_left
  · funext g
    exact tsum_apply_left_mul_rightTranslation ρ j L a hL h x g

end Translation

section IntertwinerKernel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

/-- If the scalar values of `x` are a function `ψ` whose integrals
`y ↦ ∫ ψ(g⁻¹ a y) dμ(a)` over the intertwining subgroup all vanish, then the intertwiner given by
this integral kills `x`. -/
theorem HasKPIntertwiningIntegral.apply_eq_zero_of_integral_eq_zero
    {P : KPPrincipalSeriesCharacter σ D ε} {w : Equiv.Perm (Fin r)} {g : σ.Extension}
    {hg : projection σ g = GeneralLinear.permutation r F w}
    {μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    {I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg)}
    (hI : HasKPIntertwiningIntegral hn P hg μ I)
    {x : letI := D.topology; (P.principalSeries hn).obj} {ψ : σ.Extension → ℂ}
    (hx : P.scalarValue hn x = ψ)
    (hψ : ∀ y, ∫ a : kpIntertwiningSubgroup σ D hn g, ψ (g⁻¹ * a.val * y) ∂μ = 0) :
    I x = 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  apply (P.weylTwist hg).scalarValue_injective hn
  funext y
  rw [(hI x y).2, hx, hψ y, ← (P.weylTwist hg).scalarValueLinear_apply hn, map_zero]

end IntertwinerKernel

section PureTensorIntertwiner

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

include hOpen hA in
/-- **The local intertwining map through a pure tensor.** Under the hypotheses of
`placeIntertwiner_mem_borelInducedFunctions`, let `f ∈ borelInducedFunctions p U H̃_{*,𝔸} ω'` be a
pure tensor `f(coverMap y) = ∏ᶠ_w Ψ_w(y_w)` with `Ψ_w = 1` on the lifted level for `w ∉ S`, right
invariant under the lifted levels away from `S`, and `b` a restricted family with
`Ψ_v(b_v) ≠ 0`. Then `L = Ψ_v(b_v)⁻¹ · placeIntertwiner hn P D (.inl v) Φ f (Φ b_v)` is a linear
map from the principal series of `P` into that space, intertwining it with right translation
through `j_v ∘ Φ⁻¹`, and every `L x` is the pure tensor with the factor at `v` replaced by
`S_x ∘ Φ`, right invariant under the lifted levels away from `S ∪ {v}`. -/
theorem exists_placeIntertwiner_of_pureTensor
    (hΦ : @Continuous _ _ _ Dσ.topology Φ)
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
    {f : D.cocycle.Extension → ℂ}
    (hf : f ∈ (letI := D.adelicTopology;
      borelInducedFunctions (kpNumberFieldAdelicProjection D) U (kpAdelicLocalProduct D H) hB ω'))
    (S : Finset (KTheory.NumberFieldPlace K)) (Ψ : ∀ w, (D.localCocycle w).Extension → ℂ)
    (hΨ1 : ∀ w ∉ S, ∀ k ∈ D.liftedLevel w, Ψ w k = 1)
    (hpure : ∀ y : D.RestrictedLocalCovers, f (D.coverMap y) = ∏ᶠ w, Ψ w (y w))
    (hlevel : ∀ y ∈ D.liftedLevelAway (S : Set (KTheory.NumberFieldPlace K)), ∀ g, f (g * y) = f g)
    (b : D.RestrictedLocalCovers) (hb : Ψ (.inl v) (b (.inl v)) ≠ 0) :
    letI := Dσ.topology
    ∃ L : (P.principalSeries hn).obj →ₗ[ℂ] (D.cocycle.Extension → ℂ),
      (∀ h x, L ((P.principalSeries hn).obj.representation h x) =
        Whittaker.rightTranslation ℂ _ (((D.localEmbedding (.inl v)).comp Φ.symm.toMonoidHom) h)
          (L x)) ∧
      ∀ x, L x ∈ (letI := D.adelicTopology;
          borelInducedFunctions (kpNumberFieldAdelicProjection D) U (kpAdelicLocalProduct D H) hB
            ω') ∧
        (∀ y : D.RestrictedLocalCovers, L x (D.coverMap y) =
          ∏ᶠ w, Function.update Ψ (.inl v) (fun k => P.scalarValue hn x (Φ k)) w (y w)) ∧
        (∀ w ∉ (insert (.inl v) S : Finset (KTheory.NumberFieldPlace K)), ∀ k ∈ D.liftedLevel w,
          Function.update Ψ (.inl v) (fun k => P.scalarValue hn x (Φ k)) w k = 1) ∧
        (∀ y ∈ D.liftedLevelAway ((insert (.inl v) S : Finset (KTheory.NumberFieldPlace K)) :
            Set (KTheory.NumberFieldPlace K)), ∀ g, L x (g * y) = L x g) := by
  let : TopologicalSpace σ.Extension := Dσ.topology
  have hf' := hf
  obtain ⟨-, -, -, hFm, -⟩ := hf'
  have hΩ : ∀ (a : P.subgroup) (e : D.cocycle.Extension),
      f (D.localEmbedding (.inl v) (Φ.symm ((a : leviPreimage (BlockShape.singletons r) σ) :
          σ.Extension)) * e) =
        (kpBorelHalfModulus Dσ hn a : ℂ) * (P.character a : ℂ) * f e := by
    intro a e
    rw [hchar a]
    exact hFm ⟨_, localEmbedding_mem_kpAdelicLocalProduct D H _ (hHP a)⟩ e
  have hcent' : ∀ z ∈ Subgroup.center (D.localCocycle (.inl v)).Extension, ∃ a : P.subgroup,
      ((a : leviPreimage (BlockShape.singletons r) σ) : σ.Extension) = Φ z :=
    fun z hz => hH z (hcent z hz)
  have hFS : ∀ x : (P.principalSeries hn).obj,
      D.IsCentrallyCompatible (.inl v) f (fun k => P.scalarValue hn x (Φ k)) :=
    fun x => RestrictedProductCocycleData.isCentrallyCompatible_scalarValue hn P f hΩ hcent' x
  refine ⟨(Ψ (.inl v) (b (.inl v)))⁻¹ •
      RestrictedProductCocycleData.placeIntertwiner hn P D (.inl v) Φ f (Φ (b (.inl v))),
    fun h x => ?_, fun x => ⟨?_, fun y => ?_, fun w hw k hk => ?_, fun y hy g => ?_⟩⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      RestrictedProductCocycleData.placeIntertwiner_representation hn P f hFS (Φ (b (.inl v))) h x]
  · exact Submodule.smul_mem _ _
      (RestrictedProductCocycleData.placeIntertwiner_mem_borelInducedFunctions hn P hOpen hA U hB ω'
        hΦ hU₂ hH hHP hchar hcent hf _ x)
  · rw [LinearMap.smul_apply, Pi.smul_apply, RestrictedProductCocycleData.placeIntertwiner_apply,
      MulEquiv.symm_apply_apply, RestrictedProductCocycleData.placeSection_coverMap_eq_finprod
        S.finite_toSet hΨ1 hpure (hFS x) b y, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]
  · rw [Finset.mem_insert, not_or] at hw
    rw [Function.update_of_ne hw.1]
    exact hΨ1 w hw.2 k hk
  · rw [LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply,
      RestrictedProductCocycleData.placeIntertwiner_apply,
      RestrictedProductCocycleData.placeSection_mul_liftedLevelAway hlevel (hFS x) y
        (by simpa only [Finset.coe_insert] using hy) g]

end PureTensorIntertwiner

section FinitePlace

open scoped Classical

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1))
    (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "σv" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ

set_option hygiene false in
local notation "Φv" => WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "jv" => WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion

set_option hygiene false in
local notation "hnv" => kpFinitePlace_natCast_ne_zero (n := n) v

set_option hygiene false in
local notation "hA₀" =>
  (fun a : rootsOfUnity n K => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))

variable (v : HeightOneSpectrum (𝓞 K)) [∀ w, TopologicalSpace ((D₀).localCocycle w).Extension]

set_option maxHeartbeats 1000000 in
/-- **A local induced function as a vector of the principal series.** Let `Φv` be a
homeomorphism from the local factor of `D₀` at `v`, with its given topology, onto the cover of
`σv` with the topology of `Dv`, and `P` inducing data whose inducing subgroup is carried by `Φv⁻¹`
into `Hv`, with `δ^{1/2} · ω_P = χ ∘ Φv⁻¹` there. Then every `φ ∈ kpLocalInducedFunctions D₀ hA (.inl v) Hv χ`
is `S_x ∘ Φv` for a vector `x` of the principal series of `P`, `S_x` its scalar value function. -/
theorem exists_scalarValue_eq_comp_kpFinitePlaceCoverEquiv_symm
    (Dv : LocalSplitData (projection σv)) (hDv : @IsHomeomorph _ _ _ Dv.topology Φv)
    {ε' : FaithfulCoefficientCharacter (rootsOfUnity n Fv)}
    (P : KPPrincipalSeriesCharacter σv Dv ε')
    {Hv : Subgroup ((D₀).localCocycle (.inl v)).Extension} {χ : Hv →* ℂˣ}
    (hHP : ∀ a : P.subgroup,
      (Φv).symm ((a : leviPreimage (BlockShape.singletons r) σv) : (σv).Extension) ∈ Hv)
    (hchar : ∀ a : P.subgroup,
      (kpBorelHalfModulus Dv hnv a : ℂ) * (P.character a : ℂ) = (χ ⟨_, hHP a⟩ : ℂ))
    {φ : ((D₀).localCocycle (.inl v)).Extension → ℂ}
    (hφ : φ ∈ kpLocalInducedFunctions D₀ hA₀ (.inl v) Hv χ) :
    letI := Dv.topology
    ∃ x : (P.principalSeries hnv).obj, P.scalarValue hnv x = fun y => φ ((Φv).symm y) := by
  let : TopologicalSpace (σv).Extension := Dv.topology
  obtain ⟨hlaw, W, hWo, hW⟩ := hφ
  let K' : OpenSubgroup (σv).Extension :=
    ⟨W.map (Φv).toMonoidHom, by
      have h := hDv.isOpenMap _ hWo
      exact h⟩
  refine P.exists_scalarValue_eq_of_rank hnv _ ?_ ?_ K' ?_
  · intro u hu y
    have hu' := kpFinitePlaceCoverEquiv_symm_mem_kpLocalLiftedUnipotent hζ c hc ρ hJ s hs v Dv hu
    have h := hlaw 1 _ ((Φv).symm y) hu'
    simp only [OneMemClass.coe_one, one_mul, map_one, Units.val_one] at h
    rw [map_mul (Φv).symm u y]
    exact h
  · intro a y
    have h := hlaw ⟨_, hHP a⟩ 1 ((Φv).symm y) (kpLocalLiftedUnipotent D₀ hA₀ (.inl v)).one_mem
    rw [mul_one, ← hchar a] at h
    rw [map_mul (Φv).symm ((a : leviPreimage (BlockShape.singletons r) σv) : (σv).Extension) y]
    exact h
  · intro k y
    obtain ⟨w, hw, hwk⟩ := Subgroup.mem_map.mp k.2
    rw [map_mul (Φv).symm y (k : (σv).Extension), ← hwk, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply]
    exact hW _ w hw

variable (hTor : Function.Injective (typeATorusQuotientProjection r K))
  [∀ w, IsTopologicalGroup ((D₀).localCocycle w).Extension]
  (hOpen : ∀ᶠ w in cofinite, IsOpen ((D₀).liftedLevel w : Set ((D₀).localCocycle w).Extension))
  (hπ : ∀ w, IsLocalHomeomorph (projection ((D₀).localCocycle w)))

set_option hygiene false in
local notation "σR" =>
  WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor

set_option hygiene false in
local notation "hσR" =>
  WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor

set_option hygiene false in
local notation "𝓕₀" => kpEisensteinSections D₀ c σR hOpen hπ hA₀ hσR

include hcoeff in
set_option maxHeartbeats 1000000 in
/-- **The intertwining map through a pure tensor.** Let `f ∈ 𝓕_*(ω')` be a pure tensor
`∏ᶠ_w Φ_w` with `Φ_w = 1` on the lifted level for `w ∉ S`, right invariant under the lifted levels
away from `S`, and `b` a restricted family with `Φ_v(b_v) ≠ 0`. For inducing data `P` at `v`
compatible with `ω'` through `Φv`, there is a linear map `T` from the principal series of `P` to
`𝓕₀(ω)`, intertwining it with right translation through `j_v`, such that every `T x` is the sum
over the rational torus of a function `f' ∈ 𝓕_*(ω')` whose local factors are those of `f` with
the factor at `v` replaced by `S_x ∘ Φv`, right invariant under the lifted levels away from
`S ∪ {v}`. -/
theorem exists_rightTranslationIntertwiner_of_pureTensor
    {ε : rootsOfUnity n K →* ℂˣ} (hε : Function.Injective ε)
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} (hω : IsKPEisensteinCharacter D₀ c σR ε ω)
    {H : ∀ w, Subgroup ((D₀).localCocycle w).Extension} (hH : IsKPLocalMaximalAbelianFamily D₀ H)
    {hcH : kpPowerCenterPreimage D₀ c ≤ kpAdelicLocalProduct D₀ H}
    {hB : kpAdelicLocalProduct D₀ H ≤ borelPreimage (kpNumberFieldAdelicProjection D₀)}
    {ω' : kpAdelicLocalProduct D₀ H →* ℂˣ}
    (hω' : IsKPStarCharacter D₀ c σR (kpAdelicLocalProduct D₀ H) hcH ω ω')
    (Dv : LocalSplitData (projection σv)) (hΦc : @Continuous _ _ _ Dv.topology Φv)
    {ε' : FaithfulCoefficientCharacter (rootsOfUnity n Fv)}
    (P : KPPrincipalSeriesCharacter σv Dv ε')
    (hH' : ∀ z ∈ H (.inl v), ∃ a : P.subgroup,
      ((a : leviPreimage (BlockShape.singletons r) σv) : (σv).Extension) = Φv z)
    (hHP : ∀ a : P.subgroup,
      (Φv).symm ((a : leviPreimage (BlockShape.singletons r) σv) : (σv).Extension) ∈ H (.inl v))
    (hchar : ∀ a : P.subgroup,
      (kpBorelHalfModulus Dv hnv a : ℂ) * (P.character a : ℂ) =
        (ω' ⟨_, localEmbedding_mem_kpAdelicLocalProduct D₀ H _ (hHP a)⟩ : ℂ) *
          (borelHalfModulus (kpNumberFieldAdelicProjection D₀)
            ⟨_, hB (localEmbedding_mem_kpAdelicLocalProduct D₀ H _ (hHP a))⟩ : ℂ))
    {f : (D₀).cocycle.Extension → ℂ}
    (hf : f ∈ (letI := (D₀).adelicTopology;
      borelInducedFunctions (kpNumberFieldAdelicProjection D₀)
        (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σR hA₀ hσR) (kpAdelicLocalProduct D₀ H) hB
          ω'))
    (S : Finset (KTheory.NumberFieldPlace K)) (Φ : ∀ w, ((D₀).localCocycle w).Extension → ℂ)
    (hΦ1 : ∀ w ∉ S, ∀ k ∈ (D₀).liftedLevel w, Φ w k = 1)
    (hpure : ∀ y : (D₀).RestrictedLocalCovers, f ((D₀).coverMap y) = ∏ᶠ w, Φ w (y w))
    (hlevel : ∀ y ∈ (D₀).liftedLevelAway (S : Set (KTheory.NumberFieldPlace K)),
      ∀ g, f (g * y) = f g)
    (b : (D₀).RestrictedLocalCovers) (hb : Φ (.inl v) (b (.inl v)) ≠ 0) :
    letI := Dv.topology
    ∃ T : (P.principalSeries hnv).obj →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ),
      T ∈ rightTranslationIntertwiners (P.principalSeries hnv).obj.representation jv (𝓕₀ ω) ∧
      ∀ x, ∃ f' ∈ (letI := (D₀).adelicTopology;
          borelInducedFunctions (kpNumberFieldAdelicProjection D₀)
            (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σR hA₀ hσR) (kpAdelicLocalProduct D₀ H)
              hB ω'),
        (∀ g, T x g = ∑' t : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D₀ c σR,
          f' (σR (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out t)) * g)) ∧
        (∀ y : (D₀).RestrictedLocalCovers, f' ((D₀).coverMap y) =
          ∏ᶠ w, Function.update Φ (.inl v) (fun k => P.scalarValue hnv x (Φv k)) w (y w)) ∧
        (∀ y ∈ (D₀).liftedLevelAway ((insert (.inl v) S : Finset (KTheory.NumberFieldPlace K)) :
            Set (KTheory.NumberFieldPlace K)), ∀ g, f' (g * y) = f' g) := by
  let : TopologicalSpace (σv).Extension := Dv.topology
  obtain ⟨L, hLrep, hL⟩ := exists_placeIntertwiner_of_pureTensor hnv P hOpen hA₀
    (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σR hA₀ hσR) hB ω' hΦc
    (fun y hy => kpFinitePlaceCoverEquiv_mem_kpBorelRadical hζ c hc ρ hJ s hs v Dv hy) hH' hHP hchar
    (center_le_of_isKPLocalMaximalAbelianFamily hH (.inl v)) hf S Φ hΦ1 hpure hlevel b hb
  obtain ⟨T, hTapply, hTrep⟩ := exists_linearMap_tsum_left_mul _ jv L
    (fun q : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D₀ c σR =>
      σR (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)))
    (fun x g => WeilHilbertSymbol.finite_support_rationalTorus_of_pureTensor hζ c hc ρ hJ s hs
      hcoeff hOpen hπ hA₀ hσR hε hω hH hω' (hL x).1 _ _ (hL x).2.2.1 (hL x).2.1 (hL x).2.2.2 g)
    hLrep
  refine ⟨T, ⟨fun x => ?_, hTrep⟩, fun x => ⟨L x, (hL x).1, hTapply x, (hL x).2.1, (hL x).2.2.2⟩⟩
  rw [show T x = _ from funext (hTapply x)]
  exact WeilHilbertSymbol.tsum_rationalTorus_mem_kpEisensteinSections_of_pureTensor hζ c hc ρ hJ s
    hs hcoeff hOpen hπ hA₀ hσR hε hω hH hω' (hL x).1 _ _ (hL x).2.2.1 (hL x).2.1 (hL x).2.2.2

end FinitePlace

section FinitePlaceSucc

open scoped Classical

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {m : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (m + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (m + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot (m + 1 + 1))
    (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (v : HeightOneSpectrum (𝓞 K))

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "σv" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ

set_option hygiene false in
local notation "Φv" => WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "jv" => WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion

set_option hygiene false in
local notation "hnv" => kpFinitePlace_natCast_ne_zero (n := n) v

set_option hygiene false in
local notation "hA₀" =>
  (fun a : rootsOfUnity n K => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))

set_option hygiene false in
local notation "gv" => kpFinitePlaceLongWeylLift hζ c hc ρ hJ s hs v

/-- **The kernel of the local long intertwining integral in the coordinates of `σv`.** If the long
intertwining integral of `φ` vanishes identically, then so does the integral of
`a ↦ φ(Φv⁻¹(g_v⁻¹ a y))` over the intertwining subgroup with the coordinate measure, for every `y`,
`g_v` being the lift of the longest permutation `kpFinitePlaceLongWeylLift`. -/
theorem integral_kpInversionMeasure_eq_zero_of_kpLocalLongIntertwiningIntegral
    (Dv : LocalSplitData (projection σv)) (μv : @Measure Fv (borel Fv))
    (hμv : letI : MeasurableSpace Fv := borel Fv; μv.IsAddHaarMeasure)
    {φ : ((D₀).localCocycle (.inl v)).Extension → ℂ}
    (hker : ∀ g, kpLocalLongIntertwiningIntegral D₀ hA₀ (.inl v) μv φ g = 0) (y : (σv).Extension) :
    ∫ a, φ ((Φv).symm (gv⁻¹ * a.val * y)) ∂(kpInversionMeasure Dv hnv
      (projection_kpFinitePlaceLongWeylLift hζ c hc ρ hJ s hs v) μv) = 0 := by
  have h := kpLocalLongIntertwiningAtOne_eq_integral_kpInversionMeasure hζ c hc ρ hJ s hs v Dv μv
    hμv (fun x => φ (x * (Φv).symm y))
  have h1 : kpLocalLongIntertwiningAtOne D₀ hA₀ (.inl v) μv (fun x => φ (x * (Φv).symm y)) = 0 := by
    rw [← hker ((Φv).symm y)]
    simp only [kpLocalLongIntertwiningAtOne, kpLocalLongIntertwiningIntegral, mul_one]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)) (h.symm.trans h1)
  change φ ((Φv).symm (gv⁻¹ * a.val * y)) = φ ((Φv).symm (gv⁻¹ * a.val) * (Φv).symm y)
  rw [map_mul (Φv).symm (gv⁻¹ * a.val) y]

variable (hTor : Function.Injective (typeATorusQuotientProjection (m + 1) K))
  [∀ w, TopologicalSpace ((D₀).localCocycle w).Extension]
  [∀ w, IsTopologicalGroup ((D₀).localCocycle w).Extension]
  (hOpen : ∀ᶠ w in cofinite, IsOpen ((D₀).liftedLevel w : Set ((D₀).localCocycle w).Extension))
  (hπ : ∀ w, IsLocalHomeomorph (projection ((D₀).localCocycle w)))
  {ε : rootsOfUnity n K →* ℂˣ} (hε : Function.Injective ε)

set_option hygiene false in
local notation "σR" =>
  WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor

set_option hygiene false in
local notation "hσR" =>
  WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor

set_option hygiene false in
local notation "𝓕₀" => kpEisensteinSections D₀ c σR hOpen hπ hA₀ hσR

include hcoeff in
set_option maxRecDepth 4096 in
/-- **The kernel condition through the local long intertwining integral.** For the data of
`kpLongResidue_eq_zero_of_hasKPIntertwiningIntegral` in rank `m + 1`, if the scalar values of `x`
are `φ ∘ Φv⁻¹` for a function `φ` on the local factor at `v` whose long intertwining integral
`kpLocalLongIntertwiningIntegral` vanishes identically for a Haar measure `μv`, then `Ĩ (T x) = 0`.
The long intertwining integral of `P` converges because the central character of `P` is the local
component of the exceptional `ω` (`kpExceptionalLocalComponent`). -/
theorem kpLongResidue_eq_zero_of_kpLocalLongIntertwiningIntegral_eq_zero
    {μA : @Measure (Adeles K) (borel (Adeles K))} (hμA : IsCovolumeOneAdeleHaar μA)
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ}
    (hω : IsKPEisensteinCharacter D₀ c σR ε ω) {l : Fin (m + 1) → ℝ}
    (hl : IsKPEisensteinExponent D₀ c ω l) (hexc : IsKPAdelicExceptionalCharacter D₀ c ω)
    {Λ : Fin (m + 1) → Fin (m + 1) → ℂ → ℂ}
    (hΛ : ∀ i j : Fin (m + 1), i < j → MeromorphicOn (Λ i j) Set.univ)
    {Iw : (Fin (m + 1) → ℂ) → ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ}
    {V : Set (Fin (m + 1) → ℂ)}
    (hchamber : ∀ ν : Fin (m + 1) → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ 𝓕₀ ω, ∀ (g : (D₀).cocycle.Extension) (t : Fin (m + 1) → Ideles K),
        IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D₀ g) t →
        letI := (D₀).adelicTopology
        borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σR hA₀ hσR) μA
            Fin.revPerm (flatBorelFamily (kpNumberFieldAdelicProjection D₀) f ν) g =
          borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f g)
    (hmero : ∀ f ∈ 𝓕₀ ω, ∀ g : (D₀).cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin (m + 1) → ℂ) (fun ν => Iw ν f g) V)
    {Ĩ : ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ}
    (hres : IsKPExceptionalResidue D₀ (𝓕₀ ω) Λ Iw V Ĩ)
    (Dv : LocalSplitData (projection σv))
    (P : KPPrincipalSeriesCharacter σv Dv (kpFinitePlaceCoefficientCharacter hζ v ε hε))
    (hP : ∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons (m + 1)) σv))
        (hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ c), P.centralCharacter z = ω ⟨_, hz⟩)
    {T : (letI := Dv.topology; (P.principalSeries hnv).obj) →ₗ[ℂ]
      ((D₀).cocycle.Extension → ℂ)}
    (hT : letI := Dv.topology
      T ∈ rightTranslationIntertwiners (P.principalSeries hnv).obj.representation jv (𝓕₀ ω))
    (μv : @Measure Fv (borel Fv))
    (hμv : letI : MeasurableSpace Fv := borel Fv; μv.IsAddHaarMeasure)
    {φ : ((D₀).localCocycle (.inl v)).Extension → ℂ}
    (hker : ∀ g, kpLocalLongIntertwiningIntegral D₀ hA₀ (.inl v) μv φ g = 0)
    {x : letI := Dv.topology; (P.principalSeries hnv).obj}
    (hx : P.scalarValue hnv x = fun y => φ ((Φv).symm y)) : Ĩ (T x) = 0 := by
  let : TopologicalSpace (σv).Extension := Dv.topology
  have hdiag := kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v
  have hexcv := kpExceptionalLocalComponent K n hζ (m + 1) c hc ρ J hJ s hs hcoeff ω hexc v
    P.centralCharacter hP hdiag
  have hPR := P.powerRootCondition_of_norm hnv (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v)
    c (kpFinitePlace_rootsOfUnity_pow v) hdiag (π := kpFiniteUniformizer v)
    (w := (Fin.revPerm : Equiv.Perm (Fin (m + 1)))) fun i j hij _ =>
      norm_kpRootPowerCharacter_lt_one_of_isKPExceptionalCharacter σv
        (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c (kpFinitePlace_rootsOfUnity_pow v)
        hdiag P.centralCharacter hexcv (kpFiniteUniformizer_ord v) hij
  have hg := projection_kpFinitePlaceLongWeylLift hζ c hc ρ hJ s hs v
  obtain ⟨I, hI⟩ := exists_hasKPIntertwiningIntegral_coordinate hnv μv hμv
    (kpFiniteUniformizer_ord v) _ _ rfl P gv hg hPR
  have hμ := (isKPIntertwiningHaarMeasure_kpInversionMeasure (D := Dv) hnv hg μv hμv).1
  have hψ := integral_kpInversionMeasure_eq_zero_of_kpLocalLongIntertwiningIntegral hζ c hc ρ hJ s
    hs v Dv μv hμv hker
  have hIx : I x = 0 := HasKPIntertwiningIntegral.apply_eq_zero_of_integral_eq_zero hnv hI hx hψ
  exact kpLongResidue_eq_zero_of_hasKPIntertwiningIntegral hζ c hc ρ hJ s hs hcoeff v hTor hOpen hπ
    hε hμA hω hl hexc hΛ hchamber hmero hres Dv P hP hg hμ hI hT hIx

end FinitePlaceSucc

section Domains

end Domains

section Main

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "σv" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ

set_option hygiene false in
local notation "Φv" => WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "hnv" => kpFinitePlace_natCast_ne_zero (n := n) v

set_option hygiene false in
local notation "σR" =>
  WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor

set_option hygiene false in
local notation "hσR" =>
  WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor

set_option maxHeartbeats 1000000 in
/-- **Reduction of `KPThetaPlaceKernelSectionsStatement`.** The global kernel statement
(`KPExceptionalGlobalKernelStatement`) and the continuation of the Eisenstein series and
intertwining integrals (`KPEisensteinContinuationStatement`) imply that residues of pure tensors
with a local factor in the kernel of the long intertwining integral vanish. -/
theorem kpThetaPlaceKernelSectionsStatement_of_inputs
    (hK : KPExceptionalGlobalKernelStatement.{u}) (hC : KPEisensteinContinuationStatement.{u}) :
    KPThetaPlaceKernelSectionsStatement.{u} := by
  classical
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε ω l hω hl hexc χ hχ Λ hΛ Eis
    U hEis hEisMer θ hθ H hH hcH hB ω' hω'
  have hA₀ : ∀ a : rootsOfUnity n K, a ^ n = 1 :=
    fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  have hμA := isCovolumeOneAdeleHaar_adeleCovolumeHaar K
  obtain ⟨Eis', Mw, U₀, hC'⟩ :=
    hC K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε (adeleCovolumeHaar K) hε hμA
  have hdom := (hC' ω l hω hl).1
  have hmer := (hC' ω l hω hl).2.1
  have h0 : (0 : (D₀).cocycle.Extension → ℂ) ∈ kpEisensteinSections D₀ c σR hOpen hπ hA₀ hσR ω :=
    Submodule.zero_mem _
  have hUo : IsOpen U := (hEisMer 0 h0 1).1
  have hUd : Dense U := (hEisMer 0 h0 1).2.1
  have hU₀o : IsOpen (U₀ ω) := ((hmer 0 h0 1).2 Fin.revPerm).1
  have hU₀d : Dense (U₀ ω) := ((hmer 0 h0 1).2 Fin.revPerm).2.1
  have hU'o : IsOpen (U ∩ U₀ ω) := hUo.inter hU₀o
  have hU'd : Dense (U ∩ U₀ ω) := hUd.inter_of_isOpen_left hU₀d hUo
  have hIwdom : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ kpEisensteinSections D₀ c σR hOpen hπ hA₀ hσR ω,
      ∀ F : (Fin r → ℂ) → (D₀).cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D₀) f F →
        ∀ (x : (D₀).cocycle.Extension) (t : Fin r → Ideles K),
          IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D₀ x) t →
          letI := (D₀).adelicTopology
          borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σR hA₀ hσR)
              (adeleCovolumeHaar K) Fin.revPerm (F ν) x =
            borelHeightCharacter (fun i => ν (Fin.rev i)) t * Mw Fin.revPerm ω ν f x := by
    intro ν hν f hf F hF x t ht
    have h := (hdom ν hν f hf F hF).2 Fin.revPerm x t ht
    have hrev : (fun i => ν ((Fin.revPerm : Equiv.Perm (Fin r))⁻¹ i)) =
        fun i => ν (Fin.rev i) := by
      funext i
      rfl
    rw [hrev] at h
    exact h
  have hIwMer : ∀ f ∈ kpEisensteinSections D₀ c σR hOpen hπ hA₀ hσR ω,
      ∀ x : (D₀).cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Mw Fin.revPerm ω ν f x) (U ∩ U₀ ω) :=
    fun f hf x => Langlands.Analysis.Meromorphic.IsMeromorphicOn.mono_of_isOpen_of_dense
      ((hmer f hf x).2 Fin.revPerm) hU'o hU'd Set.inter_subset_right
  have hK' := hK K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε (adeleCovolumeHaar K) hε hμA
    ω l hω hl hexc χ hχ Λ hΛ Eis (Mw Fin.revPerm ω) (U ∩ U₀ ω)
    (fun ν hν f hf F hF => ⟨hEis ν hν f hf F hF, hIwdom ν hν f hf F hF⟩)
    (fun f hf x => ⟨Langlands.Analysis.Meromorphic.IsMeromorphicOn.mono_of_isOpen_of_dense
      (hEisMer f hf x) hU'o hU'd Set.inter_subset_left, hIwMer f hf x⟩)
  obtain ⟨Ĩ, hĨ⟩ := hK'.1
  have hker := hK'.2
  have hθ' := isKPExceptionalResidue_of_subset hθ (Set.inter_subset_left (t := U₀ ω))
  have hΛm : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ := fun i j hij => (hΛ i j hij).1
  have hchamber' := fun (ν : Fin r → ℂ) (hν : IsKPEisensteinDominant (fun i => l i + (ν i).re))
      (f : _) (hf : f ∈ _) (g : _) (t : Fin r → Ideles K) (ht : IsBorelIwasawaDiagonal _ t) =>
    hIwdom ν hν f hf (flatBorelFamily (kpNumberFieldAdelicProjection _) f)
      (isFlatBorelFamily_flatBorelFamily _ f) g t ht
  refine ⟨Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩,
    fun S hS w hw f hf hf0 Φ hΦ1 hpure hlevel μv hμv φ hφ hkerφ => ?_⟩
  obtain ⟨v, rfl⟩ : ∃ v, w = .inl v := by
    rcases w with v | w
    · exact ⟨v, rfl⟩
    · exact absurd (hS (Finset.mem_map_of_mem _ (Finset.mem_univ w))) hw
  obtain ⟨g₀, hg₀⟩ : ∃ g, f g ≠ 0 := by
    by_contra h
    push Not at h
    exact hf0 (funext h)
  obtain ⟨b, rfl⟩ := (D₀).coverMap_surjective g₀
  have hb : Φ (.inl v) (b (.inl v)) ≠ 0 := by
    intro h0
    apply hg₀
    rw [hpure b]
    exact finprod_eq_zero _ (.inl v) h0
      ((D₀).mulSupport_finite_of_eq_one S.finite_toSet hΦ1 b)
  obtain ⟨Dv, hDv⟩ := exists_kpFinitePlaceLocalSplitData_isHomeomorph hζ c hc ρ hJ s hs v (hπ _)
  let : TopologicalSpace (σv).Extension := Dv.topology
  have hΦT := mem_kpLocalTorusPreimage_iff_kpFinitePlaceCoverEquiv hζ c hc ρ hJ s hs v
  have hΦc : Continuous Φv := hDv.continuous
  have hΦs : Continuous (Φv).symm := by
    have h : ((Φv).symm : _ → _) = (hDv.homeomorph Φv).symm := by
      funext y
      apply (Φv).injective
      rw [MulEquiv.apply_symm_apply]
      exact ((hDv.homeomorph Φv).apply_symm_apply y).symm
    rw [h]
    exact (hDv.homeomorph Φv).continuous_symm
  let P := starPrincipalSeriesCharacter (Dσ := Dv)
    (εσ := kpFinitePlaceCoefficientCharacter hζ v ε hε)
    hH hΦT hOpen hΦs ω' hω'.1 (starCharacter_localEmbedding_inl hζ c hc ρ hJ s hs v hε hω hω')
  have hH' : ∀ z ∈ H (.inl v), ∃ a : P.subgroup,
      ((a : leviPreimage (BlockShape.singletons r) σv) : (σv).Extension) = Φv z :=
    fun z hz => ⟨⟨⟨Φv z, (hΦT z).mp (hH.1 _ hz)⟩, by
      change (Φv).symm (Φv z) ∈ H _
      rw [MulEquiv.symm_apply_apply]
      exact hz⟩, rfl⟩
  have hHP : ∀ a : P.subgroup,
      (Φv).symm ((a : leviPreimage (BlockShape.singletons r) σv) : (σv).Extension) ∈ H (.inl v) :=
    fun a => a.2
  have hchar : ∀ a : P.subgroup,
      (kpBorelHalfModulus Dv hnv a : ℂ) * (P.character a : ℂ) =
        (ω' ⟨_, localEmbedding_mem_kpAdelicLocalProduct D₀ H _ (hHP a)⟩ : ℂ) *
          (borelHalfModulus (kpNumberFieldAdelicProjection D₀)
            ⟨_, hB (localEmbedding_mem_kpAdelicLocalProduct D₀ H _ (hHP a))⟩ : ℂ) :=
    fun a => (congrArg (· * (P.character a : ℂ)) (kpBorelHalfModulus_eq_borelHalfModulus hζ c hc
      ρ hJ s hs v Dv a.1 _)).trans (mul_comm _ _)
  obtain ⟨x, hx⟩ := exists_scalarValue_eq_comp_kpFinitePlaceCoverEquiv_symm hζ c hc ρ hJ s hs v Dv
    hDv P hHP hchar hφ
  obtain ⟨T, hT, hTx⟩ := exists_rightTranslationIntertwiner_of_pureTensor hζ c hc ρ hJ s hs hcoeff v
    hTor hOpen hπ hε hω hH hω' Dv hΦc P hH' hHP hchar hf S Φ hΦ1 hpure hlevel b hb
  obtain ⟨f', hf', hT1, hT2, hT3⟩ := hTx x
  have hupd : (fun k => P.scalarValue hnv x (Φv k)) = φ := by
    funext k
    rw [hx]
    exact congrArg φ ((Φv).symm_apply_apply k)
  rw [hupd] at hT2
  refine ⟨T x, hT.1 x, f', hf', hT1, hT2, hT3, ?_⟩
  refine ((hker θ Ĩ hθ' hĨ (T x) (hT.1 x)).2.2).mpr ?_
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    have hφ0 : φ = 0 := funext fun g =>
      (kpLocalLongIntertwiningIntegral_of_rank_zero _ hA₀ _ μv φ g).symm.trans (hkerφ g)
    have hx0 : x = 0 := P.eq_zero_of_scalarValue_eq_comp hnv x hx hφ0
    have hzero : Ĩ 0 = 0 := by
      have h := kpLongResidue_add_smul D₀ c hOpen hπ hA₀ σR hσR ω hμA hω hl hΛm hchamber' hIwMer hĨ
        (Submodule.zero_mem _) (Submodule.zero_mem _) 0 0
      simpa using h
    exact ((congrArg (fun w => Ĩ (T w)) hx0).trans (congrArg Ĩ (map_zero T))).trans hzero
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hr.ne'
    exact kpLongResidue_eq_zero_of_kpLocalLongIntertwiningIntegral_eq_zero hζ c hc ρ hJ s hs hcoeff
      v hTor hOpen hπ hε hμA hω hl hexc hΛm hchamber' hIwMer hĨ Dv P (fun z hz => hω'.2.1 ⟨_, hz⟩)
      hT μv hμv.1 hkerφ hx

/-- `KPThetaPlaceKernelSectionsStatement` follows from the global kernel statement
(`KPExceptionalGlobalKernelStatement`: on `𝓕₀(ω)` the residue `θ` and the normalized long
intertwining operator `Ĩ_{w₀}` have the same kernel) and the continuation of the Eisenstein
series and intertwining integrals (`KPEisensteinContinuationStatement`), all at the same
universe. -/
def KPThetaPlaceKernelSectionsReduction : Prop :=
  KPExceptionalGlobalKernelStatement.{u} → KPEisensteinContinuationStatement.{u} →
    KPThetaPlaceKernelSectionsStatement.{u}

theorem kpThetaPlaceKernelSectionsReduction : KPThetaPlaceKernelSectionsReduction.{u} :=
  fun hK hC => kpThetaPlaceKernelSectionsStatement_of_inputs hK hC

end Main

end Langlands.KazhdanPatterson
