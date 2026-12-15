import Langlands.Covering.KazhdanPatterson.KPFixedCentreTameCharacter
import Langlands.Covering.KazhdanPatterson.CoverParabolicCentralCharacter
import Langlands.Covering.KazhdanPatterson.KPExceptionalImageJacquet

/-! # Spherical tame series with a prescribed central character -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Classification (HasScalarCharacter)
open NormalizedTwoCocycle.Extension (inl)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open ValuativeRel Langlands.Unramified PadicField.TopologicalData

attribute [local instance] trivialCoefficientAction heckeFieldTopology heckeFieldValuativeRel
  heckeFieldLocalField heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p)
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (e : E.Carrier ≃+* F) (he : Continuous e) (he' : Continuous e.symm)
variable {r n : ℕ} [NeZero n]
  (σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (r+1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The three restrictions needed on the full centre to realize a spherical tuple. -/
def IsKPTameTupleCentre (E : PadicField.{0} p) (e : E.Carrier ≃+* F)
    (σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (z : Fin (r+1) → ℂˣ)
    (ω : Subgroup.center σ.Extension →* ℂˣ) : Prop :=
  (∀ a, ω ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a) ∧
  (∀ x : Subgroup.center σ.Extension, x.val ∈ D.lift.range → ω x = 1) ∧
  ∀ a : Fˣ, ω ⟨_, scalarPowerLift_mem_center σ n hA a⟩ =
    kpTupleCharacter (fun i => kpTransportCharacter E e (z i)) (fun _ => a)

omit [NeZero n] in
theorem KPPrincipalSeriesCharacter.hasScalarCharacter_of_centre
    (P : KPPrincipalSeriesCharacter σ D ε) (ω : Subgroup.center σ.Extension →* ℂˣ)
    (h : ∀ x, P.centralCharacter (kpCentreToTorus σ x) = ω x) :
    letI := D.topology
    HasScalarCharacter (P.principalSeries hn).obj.representation (Subgroup.center σ.Extension).subtype ω := by
  let := D.topology
  refine kpNormalizedInduction_hasCentralCharacter σ D hn ε (singletons (r+1)) ω P.torusRepresentation ?_
  intro x v
  have hv := P.torusRepresentation_apply_center (kpCentreToTorus σ x) v
  rw [h] at hv
  exact hv

variable (hζ : (primitiveRoots n F).Nonempty)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hc : (typeASteinbergProjection (r+1) F).ker ≤ Subgroup.center (TypeASteinbergGroup (r+1) F))
  (ψ : (typeASteinbergProjection (r+1) F).ker →* rootsOfUnity n F)
  (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)
  (hcov : σ = steinbergKPCocycle hc ψ n hn hA H c)
include he he' hH hψ hcov in
/-- Construct an irreducible admissible genuine principal series with a spherical
line and a compatible central character for the power values of the specified linear tuple. -/
theorem exists_kpTameTupleSeries_withCentre (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (htame : (n : 𝓀[F]) ≠ 0)
    (z : Fin (r+1) → ℂˣ) (hi : (principalSeriesOfTuple E z).IsIrreducible)
    (ω : Subgroup.center σ.Extension →* ℂˣ) (hω : IsKPTameTupleCentre E e σ D hA ε z ω) :
    letI := D.topology
    ∃ P : KPPrincipalSeriesCharacter σ D ε,
      HasScalarCharacter (P.principalSeries hn).obj.representation (Subgroup.center σ.Extension).subtype ω ∧
      IsKPTameTupleSeries E e σ D H c hA hσ ε z P ∧
      (P.principalSeries hn).obj.IsIrreducible ∧ (P.principalSeries hn).obj.IsAdmissible ∧
      Module.finrank ℂ (fixedVectors (P.principalSeries hn).obj.representation D.lift.range) = 1 := by
  let := D.topology
  obtain ⟨P, hcan, hp, hz⟩ := exists_kpTameTupleCharacter_withCentre σ H c hA hσ D hn hD
    (Nat.succ_pos r) hζ hH ω (fun i => kpTransportCharacter E e (z i)) (by
      intro i x hx
      rw [kpTransportCharacter_apply_ord E e he he' _ _ (m := 0), zpow_zero]
      exact FML.ord_unitGroup F x hx) hω.2.1 hω.2.2 htame ε hω.1
  have hP : IsKPTameTupleSeries E e σ D H c hA hσ ε z P := ⟨hcan, hp⟩
  refine ⟨P, P.hasScalarCharacter_of_centre σ D hn ε ω hz, hP,
    hP.isIrreducible E e he he' σ D hn H c hA hσ ε hζ hH hc ψ hψ hcov hi,
    P.isAdmissible_principalSeries hn, Module.rank_eq_one_iff_finrank_eq_one.mp ?_⟩
  exact KPPrincipalSeriesCharacter.rank_fixedVectors_principalSeries_eq_one σ D hn H c hA hσ
    (hilbertNormResiduePairing_skew hζ hH) (Nat.succ_pos r) hD P P hcan rfl

end Langlands.KazhdanPatterson
