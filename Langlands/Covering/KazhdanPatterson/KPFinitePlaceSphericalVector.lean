import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResiduePlacePlumbing
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceSphericalCharacter
import Langlands.Covering.KazhdanPatterson.KPScalarIntertwiner

/-! # Realization of a finite-place spherical factor -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open NumberField IsDedekindDomain KTheory ValuativeRel Langlands.Global Filter
open GlobalClassFieldTheory.Reciprocity
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical NNReal

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ q : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K q)))
  (ρ : ∀ q : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker →* rootsOfUnity n K)
  {J : ∀ q : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin ((m + 1) + 1)) (placeCompletion K q))}
  (hJ : ∀ q ∈ kpNumberFieldTamePlaces (K := K) n,
    J q = integralSpecialLinear ((m + 1) + 1) (kpNumberFieldIntegralRings q))
  (s : ∀ q : NumberFieldPlace K, J q →* (steinbergPushoutCocycle (hc q) (ρ q)).Extension)
  (hs : ∀ q (x : J q), (s q x).right = x.val)
  (v : Langlands.Global.FinitePlace K)
  (hv : (.inl v : NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)

set_option quotPrecheck false in
local notation "Fᵥ" => (HeightOneSpectrum.adicAbv K v).Completion
set_option hygiene false in
local notation "D₀" =>
  kpNumberFieldAdelicCocycleData (K := K) (n := n) (r := m + 1) hζ c hc ρ (J := J) hJ s hs
local notation "Cᵥ" => kpFinitePlaceLocalCocycle hζ v c hc ρ
local notation "eᵥ" => kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
local notation "jᵥ" => kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs
local notation "Bᵥ" => kpFiniteTameSplitData hζ c hc ρ hJ s hs v hv
local notation "hnᵥ" => kpFinitePlace_natCast_ne_zero v
local notation "H₀[" G "]" =>
  kpAdelicLocalProduct (K := K) (n := n) (r := m + 1) (A := rootsOfUnity n K) D₀ G

private theorem kpFinitePlace_borelHalfModulus_eq
    (t : leviPreimage (singletons (m + 1)) Cᵥ)
    (ht : jᵥ t.val ∈ borelPreimage (kpNumberFieldAdelicProjection D₀)) :
    (borelHalfModulus (kpNumberFieldAdelicProjection D₀) ⟨_, ht⟩ : ℂ) =
      (((kpTorusHalfModulus Cᵥ Bᵥ hnᵥ t : ℝ≥0) : ℝ) : ℂ) := by
  let d := torusUnits Cᵥ t
  have hd : ((projection Cᵥ t.val : GeneralLinear (m + 1) Fᵥ) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) Fᵥ) = Matrix.diagonal fun i => (d i : Fᵥ) := by
    rw [← torusDiagonal_torusUnits Cᵥ t, torusDiagonal_eq_diagonalUnits, diagonalUnits_val]
  rw [borelHalfModulus_kpFinitePlaceAdelicEmbedding_of_diagonal hζ c hc ρ hJ s hs v _ d hd ht,
    kpTorusHalfModulus_val, kpTorusModulus_eq hnᵥ t d hd, Real.coe_sqrt, coe_upperRootProduct_one,
    sqrt_prod_Ioi_div_eq_prod_rpow_borelRho _ (fun i => NNReal.coe_pos.mpr
      (pos_iff_ne_zero.mpr (Units.ne_zero _)))]

variable [∀ q, TopologicalSpace ((D₀).localCocycle q).Extension]
  [∀ q, IsTopologicalGroup ((D₀).localCocycle q).Extension]
  (hOpen : ∀ᶠ q in Filter.cofinite, IsOpen ((D₀).liftedLevel q : Set ((D₀).localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection ((D₀).localCocycle q)))
  (σ : RationalGL K (m + 1) →* (D₀).cocycle.Extension)
  (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K (m + 1) γ)

/-- An adelic spherical factor with the prescribed inducing character comes from
a level-fixed vector of the local principal series, normalized at the identity. -/
def KPFinitePlaceSphericalVectorStatement
    (H : ∀ q : NumberFieldPlace K, Subgroup ((D₀).localCocycle q).Extension)
    (hB : H₀[H] ≤ borelPreimage (kpNumberFieldAdelicProjection D₀))
    (ω' : H₀[H] →* ℂˣ)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n Fᵥ))
    (P : KPPrincipalSeriesCharacter Cᵥ Bᵥ ε)
    (φ : ((D₀).localCocycle (.inl v)).Extension → ℂ) : Prop :=
  IsKPNormalizedSphericalVector D₀ hOpen hπ hA σ hσ H hB ω' (.inl v) φ →
  (∀ a : P.subgroup, (eᵥ).symm a.val.val ∈ H (.inl v)) →
  (∀ a : P.subgroup, ∃ h : H₀[H],
    (h : (D₀).cocycle.Extension) = jᵥ a.val.val ∧ P.character a = ω' h) →
  letI := (Bᵥ).topology
  ∃ f ∈ fixedVectors (P.principalSeries hnᵥ).obj.representation (Bᵥ).lift.range,
    P.scalarValue hnᵥ f 1 = 1 ∧ ∀ x, P.scalarValue hnᵥ f (eᵥ x) = φ x

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
theorem kpFinitePlaceSphericalVector
    (H : ∀ q : NumberFieldPlace K, Subgroup ((D₀).localCocycle q).Extension)
    (hB : H₀[H] ≤ borelPreimage (kpNumberFieldAdelicProjection D₀))
    (ω' : H₀[H] →* ℂˣ)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n Fᵥ))
    (P : KPPrincipalSeriesCharacter Cᵥ Bᵥ ε)
    (φ : ((D₀).localCocycle (.inl v)).Extension → ℂ) :
    KPFinitePlaceSphericalVectorStatement hζ c hc ρ hJ s hs v hv hOpen hπ σ hA hσ H hB ω' ε P φ := by
  intro hφ hH hP
  let : TopologicalSpace (Cᵥ).Extension := (Bᵥ).topology
  let S := φ ∘ (eᵥ).symm
  let L : OpenSubgroup (Cᵥ).Extension :=
    ⟨(Bᵥ).lift.range, (Bᵥ).isOpenEmbedding_lift.isOpen_range⟩
  obtain ⟨hRight, hOne, hTorus, hUnipotent⟩ := hφ
  have hL (k : L) (y : (Cᵥ).Extension) : S (y * k) = S y := by
    have hk : (k : (Cᵥ).Extension) ∈ (Bᵥ).lift.range := k.property
    have he := (kpFinitePlaceCoverEquiv_mem_lift_range_iff hζ c hc ρ hJ s hs v hv
      ((eᵥ).symm k)).mp (by simpa only [MulEquiv.apply_symm_apply] using hk)
    change φ ((eᵥ).symm (y * (k : (Cᵥ).Extension))) = _
    rw [map_mul]
    exact hRight _ _ he
  have hT (a : P.subgroup) (y : (Cᵥ).Extension) :
      S (a.val.val * y) =
        (((kpTorusHalfModulus Cᵥ Bᵥ hnᵥ a.val : ℝ≥0) : ℝ) : ℂ) *
          (P.character a : ℂ) * S y := by
    obtain ⟨h, he, ha⟩ := hP a
    have hmod := kpFinitePlace_borelHalfModulus_eq hζ c hc ρ hJ s hs v hv a.val
      (he ▸ hB h.property)
    change φ ((eᵥ).symm (a.val.val * y)) = _
    rw [map_mul, hTorus _ (hH a) h he, ha, mul_comm (ω' h : ℂ)]
    congr 2
    exact (congrArg (fun z : borelPreimage (kpNumberFieldAdelicProjection D₀) =>
      (borelHalfModulus (kpNumberFieldAdelicProjection D₀) z : ℂ)) (Subtype.ext he)).trans hmod
  have hU (u : (Cᵥ).Extension) (hu : u ∈ kpWhittakerSubgroup Cᵥ Bᵥ hnᵥ)
      (y : (Cᵥ).Extension) : S (u * y) = S y := by
    let M : Submonoid ((D₀).localCocycle (.inl v)).Extension :=
      { carrier := {x | ∀ z, φ (x * z) = φ z}
        one_mem' := fun z => congrArg φ (one_mul z)
        mul_mem' := fun {x₁ x₂} hx₁ hx₂ z => by
          change ∀ t, φ (x₁ * t) = φ t at hx₁
          change ∀ t, φ (x₂ * t) = φ t at hx₂
          change φ ((x₁ * x₂) * z) = φ z
          rw [mul_assoc, hx₁, hx₂] }
    have hu' := kpFinitePlaceCoverEquiv_symm_mem_kpLocalLiftedUnipotent
      hζ c hc ρ hJ s hs v Bᵥ hu
    let : TopologicalSpace (D₀).cocycle.Extension := (D₀).adelicTopology
    let U := kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ
    have huM : (eᵥ).symm u ∈ M :=
      kpLocalLiftedUnipotent_le_of_blockUnipotent D₀ hA (.inl v) M
        (fun hab C => hUnipotent _ hab _
          (localEmbedding_kpLocalUpperUnipotentLift_blockUnipotent D₀ hA (.inl v)
            hab (U.isUnipotentLift hab) C)) hu'
    change φ ((eᵥ).symm (u * y)) = _
    rw [map_mul]
    exact huM _
  obtain ⟨f, hf⟩ := P.exists_scalarValue_eq hnᵥ S hU hT L hL
  have hfL : f ∈ fixedVectors (P.principalSeries hnᵥ).obj.representation (Bᵥ).lift.range := by
    apply (Representation.mem_invariants _ f).mpr
    intro k
    apply P.scalarValue_injective hnᵥ
    funext y
    refine (P.scalarValue_action hnᵥ k.val y f).trans ?_
    rw [hf]
    exact hL ⟨k.val, k.property⟩ y
  have hf₀ : P.scalarValue hnᵥ f 1 = 1 := by
    rw [hf]
    simpa only [S, Function.comp_apply, map_one] using hOne
  have hfφ (x : ((D₀).localCocycle (.inl v)).Extension) : P.scalarValue hnᵥ f (eᵥ x) = φ x := by
    rw [hf]
    simp only [S, Function.comp_apply, MulEquiv.symm_apply_apply]
  exact ⟨f, hfL, hf₀, hfφ⟩

end Langlands.KazhdanPatterson.WeilHilbertSymbol
