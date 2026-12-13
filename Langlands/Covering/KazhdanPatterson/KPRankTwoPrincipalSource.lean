import Langlands.Covering.KazhdanPatterson.KPRankTwoPrincipalCentre
import Langlands.Covering.KazhdanPatterson.KPRankTwoNonexceptional
import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelEvaluation
import Langlands.Covering.KazhdanPatterson.KPEllipticWitness
import Langlands.Covering.KazhdanPatterson.KPCharacterLiftTransport
import Langlands.Covering.KazhdanPatterson.KPRankTwoPrincipalSeriesStatement

/-! # The forward implication for full principal series in rank two -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection inl)
open KTheory MeasureTheory
open Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

/-- The genuine representation is a full principal series with irreducible ordinary transfer. -/
def IsRankTwoPrincipalSource {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) {σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F)}
    (hσ : ∀ t u : Fin 2 → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (D : LocalSplitData (projection σ))
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    (L : KPGenuineSmoothRep.{0,0} σ D.topology ε) : Prop :=
  letI := D.topology
  ∃ P : KPPrincipalSeriesCharacter σ D ε,
    Nonempty (L.obj.representation.Equiv (P.principalSeries hn).obj.representation) ∧
    (rankTwoLinearPrincipal (P.rankTwoParameter H hσ hA)).IsIrreducible

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} (hn : (n : F) ≠ 0) {σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- The covered scalar character is determined by the inducing representation. -/
theorem KPPrincipalSeriesCharacter.rankTwoAmbientCharacter_of_equiv
    (P : KPPrincipalSeriesCharacter σ D ε) (L : KPGenuineSmoothRep.{0,0} σ D.topology ε)
    (ωt : Subgroup.center σ.Extension →* ℂˣ) :
    letI := D.topology
    L.obj.IsIrreducible → HasScalarCharacter L.obj.representation (Subgroup.center σ.Extension).subtype ωt →
    L.obj.representation.Equiv (P.principalSeries hn).obj.representation →
    ωt = P.rankTwoAmbientCharacter := by
  let := D.topology
  intro hi hL e
  let : Nontrivial L.obj := IsSimpleModule.nontrivial (MonoidAlgebra ℂ σ.Extension) L.obj.representation.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : L.obj)
  ext z
  have h : e.toLinearEquiv (L.obj.representation ((Subgroup.center σ.Extension).subtype z) v) =
      (P.principalSeries hn).obj.representation ((Subgroup.center σ.Extension).subtype z)
        (e.toLinearEquiv v) := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' _) v
  rw [hL, map_smul, P.rankTwoAmbientCharacter_action hn] at h
  exact smul_left_injective ℂ (e.toLinearEquiv.map_ne_zero_iff.mpr hv) h

set_option maxHeartbeats 2200000 in
/-- At fixed central characters, full principal series with irreducible ordinary transfer
have nonsupercuspidal lifts and cannot be essentially square-integrable modulo the centre. -/
theorem exists_nonsupercuspidal_lift_of_rankTwoPrincipalSource [CharZero F] [NeZero n]
    (hmet : KPMetaplecticCorrespondenceStatement) (hInd : KPCoverInducedCharacterFormulaStatement.{0,0})
    (hζ : (primitiveRoots n F).Nonempty) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hc : (typeASteinbergProjection 2 F).ker ≤ Subgroup.center (TypeASteinbergGroup 2 F))
    (ψ : (typeASteinbergProjection 2 F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let K := steinbergKPCocycle hc ψ n hn hA H 0
    let G := K.pointwiseMul (determinantTwist H 0)
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (ω : Fˣ →* ℂˣ) (ωt : Subgroup.center G.Extension →* ℂˣ),
    (∀ a, ωt ⟨inl G a, G.inl_mem_center a⟩ = ε.val a) →
    (∀ z : Fˣ, ωt ⟨scalarPowerLift G n z, scalarPowerLift_mem_center G n hA z⟩ = ω z) →
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := G.Extension ⧸ Subgroup.center G.Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∀ L : KPGenuineSmoothRep.{0,0} G D.topology ε, L.obj.IsIrreducible →
    HasScalarCharacter L.obj.representation (Subgroup.center G.Extension).subtype ωt →
    IsRankTwoPrincipalSource hn H (rankTwo_untwisted_diagonal hn hA H hζ hH hc ψ hψ) hA D L →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (π : Representation ℂ (GeneralLinear 2 F) W),
      IsKPCharacterLift hn K H 0 D ε L.obj.representation π ∧ HasScalarCharacter π scalar ω ∧
      ¬ GeneralLinear.IsSupercuspidal π ∧
      ¬ (∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsEssentiallySquareIntegrableModuloCenter μ) := by
  intro K G D ε ω ωt he hp
  let := D.topology
  let := D.isTopologicalGroup
  intro Q L hi hL
  rintro ⟨P, ⟨e⟩, hπ⟩
  have hG := rankTwo_untwisted_diagonal hn hA H hζ hH hc ψ hψ
  have hK : ∀ t u : Fin 2 → Fˣ, K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u := by
    intro t u
    have h := hG t u
    rw [rankTwo_zero_twist] at h
    exact h
  let χ := P.rankTwoParameter H hG hA
  have hω : ω = χ 0 * χ 1 := by
    apply MonoidHom.ext
    intro z
    rw [← hp, P.rankTwoAmbientCharacter_of_equiv hn L ωt hi hL e]
    exact P.rankTwoAmbientCharacter_power H hG hA z
  have hsc : HasScalarCharacter (rankTwoLinearPrincipal χ) scalar ω :=
    hω.symm ▸ rankTwoLinearPrincipal_scalar χ
  have hir := (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv e).mp hi
  have hl := (P.isKPCharacterLift_rankTwoTransfer hn hζ K H hH hK hG hA hInd hir hπ).of_equiv_left e.symm
  refine ⟨_, _, _, rankTwoLinearPrincipal χ, hl, hsc, rankTwoLinearPrincipal_not_supercuspidal χ hπ, ?_⟩
  intro hs
  have hw (a : rootsOfUnity n F) : ω a.val = 1 := by
    rw [hω, MonoidHom.mul_apply, P.rankTwoParameter_root H hG hA 0 a,
      P.rankTwoParameter_root H hG hA 1 a, one_mul]
  obtain ⟨W, _, _, π, ⟨_, hd, hscalar⟩, hl', _⟩ :=
    (hmet F n hζ hn hA H hH 2 (by decide) 0 hc ψ hψ D ε ω ωt he hp).2 L ⟨hi, hs, hL⟩
  exact IsKPCharacterLift.not_discrete_of_rankTwoLinearPrincipal hζ hn hA K H hH hG ε ω hw D χ
    (P.rankTwoParameter_open H hG hn hA) hscalar hsc hl' hl hd

end Langlands.KazhdanPatterson
