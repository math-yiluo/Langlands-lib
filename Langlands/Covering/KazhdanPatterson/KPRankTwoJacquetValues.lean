import Langlands.Covering.KazhdanPatterson.KPRankTwoLineRootProduct
import Langlands.Covering.KazhdanPatterson.StableFixedDimension
import Langlands.Covering.KazhdanPatterson.KPJacquetStarFormulaProof
import Langlands.Covering.KazhdanPatterson.KPSteinbergFamilyExtension

/-! # The Jacquet character of a lift of the ordinary special constituent -/

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa GeneralLinear.BlockShape JacquetLanglands KTheory
open NormalizedTwoCocycle.Extension (projection)
open Classification (IsIrreducibleSocle)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- Finite dimension and equality with the inducing character traces on the distinguished
central lifts of diagonal powers. -/
def HasRankTwoTorusValues (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hσ : ∀ t u : Fin 2 → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (P : KPPrincipalSeriesCharacter σ D ε)
    (τ : KPGenuineLeviSmoothRep.{0,0} σ D.topology ε (singletons 2)) : Prop :=
  letI := D.topology
  FiniteDimensional ℂ τ.obj.obj ∧ ∀ d : Fin 2 → Fˣ,
    let x := (kpTorusPowerSection σ H 0 n hA hσ d).val
    LinearMap.trace ℂ τ.obj.obj (τ.obj.representation x) =
      LinearMap.trace ℂ P.torusRepresentation.obj.obj (P.torusRepresentation.obj.representation x)

private theorem finite_trace_of_values {G : Type} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    {A : Type} [Group A] (s : A →* Subgroup.center G) (f : A → ℂ)
    (h : ∀ d, ∃ ha : IsAdmissible ρ, HasCharacterValue ρ ha (s d).val (f d)) :
    FiniteDimensional ℂ V ∧ ∀ d, LinearMap.trace ℂ V (ρ (s d).val) = f d := by
  obtain ⟨_, h1⟩ := h 1
  rw [map_one, Subgroup.coe_one] at h1
  have hf := h1.finite_of_one.1
  refine ⟨hf, fun d => ?_⟩
  obtain ⟨ha, hd⟩ := h d
  exact (hasCharacterValue_trace ρ ha _).unique hd

set_option maxHeartbeats 1800000 in
/-- The singleton Jacquet character formula identifies the traces of any lift of the
special subrepresentation with those of the genuine inducing datum. -/
theorem rankTwo_jacquet_values [CharZero F] [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
    (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hc₀ : (typeASteinbergProjection 2 F).ker ≤ Subgroup.center (TypeASteinbergGroup 2 F))
    (ψ₀ : (typeASteinbergProjection 2 F).ker →* rootsOfUnity n F)
    (hψ₀ : ∀ α x y, ψ₀ (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let K := steinbergKPCocycle hc₀ ψ₀ n hn hA H 0
    let G := K.pointwiseMul (determinantTwist H 0)
    ∀ (D₀ : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (P : KPPrincipalSeriesCharacter G D₀ ε) (L : KPGenuineSmoothRep.{0,0} G D₀.topology ε)
      (X : SmoothRep.{0,0,0} ℂ (GeneralLinear 2 F)),
    letI := D₀.topology
    let hG := rankTwo_untwisted_diagonal hn hA H hζ hH hc₀ ψ₀ hψ₀
    let χ := P.rankTwoParameter H hG hA
    χ 0 = χ 1 * kpAbsoluteValueCharacter F → IsIrreducibleSocle (rankTwoLinearPrincipal χ) X.representation →
    IsKPCharacterLift hn K H 0 D₀ ε L.obj.representation X.representation →
    HasRankTwoTorusValues H hG hA P ((kpNormalizedJacquet G D₀ hn ε (singletons 2)).obj L) := by
  dsimp only
  intro D₀ ε
  obtain ⟨hc, ψ, hψ, D, he, hD⟩ := exists_kpSteinbergFamily_extending hζ hn hA hH 0 hc₀ ψ₀ hψ₀ D₀
  subst ψ₀
  have heD := eq_of_heq hD
  subst D₀
  intro P L X hχ hx hl
  let K := fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
  let G := (K 2).pointwiseMul (determinantTwist H 0)
  let B := singletons 2
  let J := (kpNormalizedJacquet G (D 2) hn ε B).obj L
  let := (D 2).topology
  have := (D 2).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F 2
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
  have := LocalFieldTopology.generalLinear_nonarchimedean F 2
  have := (D 2).t2Space
  have := (D 2).locallyCompactSpace
  have := (D 2).totallyDisconnectedSpace
  have := (D 2).nonarchimedeanGroup
  have : LocallyCompactSpace (leviPreimage B G) := (kpParabolicTriple G (D 2) hn B).closed_M.locallyCompactSpace
  have : NonarchimedeanGroup (leviPreimage B G) := subgroupNonarchimedean (leviPreimage B G)
  have hG := rankTwo_untwisted_diagonal hn hA H hζ hH (hc 2) (ψ 2) (hψ 2)
  let χ := P.rankTwoParameter H hG hA
  have ho := P.rankTwoParameter_open H hG hn hA
  have hK (t u : Fin 1 → Fˣ) : K 1 (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u := by
    refine steinbergKPCocycle_diagonal (hc 1) (ψ 1) n hn hA H 0 (fun i => hψ 1 _) ?_ t u
    intro x y
    simp only [MonoidHom.inv_apply, hilbertNormResiduePairing_skew hζ hH x y, inv_inv, inv_mul_cancel]
  have hj := rankTwo_special_jacquet χ ho hχ (X := X) hx
  have hirr (i : Fin 2) : (rankTwoLinearFactors χ ho i).representation.IsIrreducible :=
    (rankTwoLineObject χ ho i).property.1
  let s := kpTorusPowerSection G H 0 n hA hG
  apply finite_trace_of_values J.obj.representation s (fun d => LinearMap.trace ℂ _
    (P.torusRepresentation.obj.representation (s d).val))
  intro d
  have hr (i : Fin 2) : IsRegularSemisimple ((singletonLevi F d i) ^ n) := by
    change IsRegularSemisimple ((scalar (d i) : GeneralLinear 1 F) ^ n)
    rw [← diagonalUnits_const_eq_scalar, ← map_pow, kp_isRegularSemisimple_diagonalUnits_iff]
    exact fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨ha, hv⟩ := (kpJacquetStarFormula F n hζ hn hA H hH 0 hc ψ hψ D ε 2 B (by decide)
    X L hl (singletonLevi F d) hr).2 (rankTwoLinearFactors χ ho) hj hirr
  change HasCharacterValue J.obj.representation ha (kpLeviStar hn K H 0 (singletons 2) (singletonLevi F d))
    (rankTwoLineRootProduct χ ho hn (K 1) H ε d) at hv
  rw [kpLeviStar_singletons hn hζ hA H hH K hK hG,
    rankTwoLineRootProduct_eq χ ho hn hζ hA (K 1) H hH hK ε (P.rankTwoParameter_root H hG hA)] at hv
  refine ⟨ha, ?_⟩
  rw [P.rankTwo_torus_trace H hG (hilbertNormResiduePairing_skew hζ hH)
    (hilbertNormResiduePairing_radical hζ hH) hn hA]
  exact hv

end Langlands.KazhdanPatterson
