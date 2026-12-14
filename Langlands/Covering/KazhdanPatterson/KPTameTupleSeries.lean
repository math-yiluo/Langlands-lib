import Langlands.Covering.KazhdanPatterson.KPTameTupleCharacter
import Langlands.Covering.KazhdanPatterson.KPUnramifiedRootRatios
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIrreducibilityProof
import Langlands.Covering.KazhdanPatterson.KPNormalizedWeylIntertwiningProof
import Langlands.Covering.KazhdanPatterson.KPUnramifiedSphericalLine
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesInterpolation

/-! # Spherical irreducible genuine principal series from linear tuples -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open ValuativeRel Langlands.Unramified PadicField.TopologicalData

attribute [local instance] trivialCoefficientAction heckeFieldTopology heckeFieldValuativeRel
  heckeFieldLocalField heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p)
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (e : E.Carrier ≃+* F) (he : Continuous e) (he' : Continuous e.symm)

include he he' in
/-- The transported character takes the prescribed value to the power given by the order. -/
theorem kpTransportCharacter_apply_ord (a : ℂˣ) (x : Fˣ) {m : ℤ}
    (hx : FML.ord F (x : F) = m) : kpTransportCharacter E e a x = a ^ m := by
  change a ^ E.canonicalTopologicalData.ord (e.symm x) = a ^ m
  congr 1
  have h := (LocalField.ord_map e.symm he' he (x : F)).trans hx
  have hm := FML.Padic.ord_eq_host_ord_of_ne_zero E.canonicalTopologicalData
    ((map_ne_zero e.symm).mpr x.ne_zero)
  exact WithTop.coe_injective (hm.symm.trans h)

variable {r n : ℕ} [NeZero n]
  (σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (r+1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- A canonical tame genuine inducing datum realizing the linear tuple on diagonal powers. -/
def IsKPTameTupleSeries (z : Fin (r+1) → ℂˣ) (P : KPPrincipalSeriesCharacter σ D ε) : Prop :=
  P.IsCanonicalTame σ D c ∧ ∀ t, P.centralCharacter (kpTorusPowerSection σ H c n hA hσ t) =
    kpTupleCharacter (fun i => kpTransportCharacter E e (z i)) t

variable (hζ : (primitiveRoots n F).Nonempty)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hc : (typeASteinbergProjection (r+1) F).ker ≤ Subgroup.center (TypeASteinbergGroup (r+1) F))
  (ψ : (typeASteinbergProjection (r+1) F).ker →* rootsOfUnity n F)
  (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)
  (hcov : σ = steinbergKPCocycle hc ψ n hn hA H c)

include he he' hH hψ hcov in
/-- The positive-root criterion applies to every such datum when the full linear
principal series of the tuple is irreducible. -/
theorem IsKPTameTupleSeries.isIrreducible {z : Fin (r+1) → ℂˣ}
    {P : KPPrincipalSeriesCharacter σ D ε}
    (hP : IsKPTameTupleSeries E e σ D H c hA hσ ε z P)
    (hi : (principalSeriesOfTuple E z).IsIrreducible) :
    letI := D.topology
    (P.principalSeries hn).obj.IsIrreducible := by
  subst σ
  apply kpPrincipalSeriesIrreducibility F (r+1) n hζ hn H hH c hc ψ hψ (Nat.succ_pos r)
    D ε P.subgroup P.maximal P.character P.continuous_character P.coefficient
  intro i j hij
  have hr := KPPrincipalSeriesCharacter.root_eq_tuple_ratio _ H c hA hσ D P _ hP.2 hij.ne
  have h := kpTransportCharacter_ratios E e he he' z hi i j
  change kpRootPowerCharacter _ H c n hA hσ P.centralCharacter i j ≠ _ ∧
    kpRootPowerCharacter _ H c n hA hσ P.centralCharacter i j ≠ _
  rw [hr]
  exact h

include he he' hH hψ hcov in
/-- Construct an irreducible admissible genuine principal series with a spherical
line and the power values of the specified linear tuple. -/
theorem exists_kpTameTupleSeries (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (htame : (n : 𝓀[F]) ≠ 0) (hgcd : Int.gcd (n : ℤ) (((r+1 : ℕ) : ℤ) * (1 + 2 * c) - 1) = 1)
    (z : Fin (r+1) → ℂˣ) (hi : (principalSeriesOfTuple E z).IsIrreducible) :
    letI := D.topology
    ∃ P : KPPrincipalSeriesCharacter σ D ε, IsKPTameTupleSeries E e σ D H c hA hσ ε z P ∧
      (P.principalSeries hn).obj.IsIrreducible ∧ (P.principalSeries hn).obj.IsAdmissible ∧
      Module.finrank ℂ (fixedVectors (P.principalSeries hn).obj.representation D.lift.range) = 1 := by
  let := D.topology
  obtain ⟨P, hcan, hp⟩ := exists_kpTameTupleCharacter σ H c hA hσ hgcd D hn hD hζ hH htame ε
    (fun i => kpTransportCharacter E e (z i)) (by
      intro i x hx
      rw [kpTransportCharacter_apply_ord E e he he' _ _ (m := 0), zpow_zero]
      exact FML.ord_unitGroup F x hx)
  have hP : IsKPTameTupleSeries E e σ D H c hA hσ ε z P := ⟨hcan, hp⟩
  refine ⟨P, hP, hP.isIrreducible E e he he' σ D hn H c hA hσ ε hζ hH hc ψ hψ hcov hi,
    P.isAdmissible_principalSeries hn, Module.rank_eq_one_iff_finrank_eq_one.mp ?_⟩
  exact KPPrincipalSeriesCharacter.rank_fixedVectors_principalSeries_eq_one σ D hn H c hA hσ
    (hilbertNormResiduePairing_skew hζ hH) (Nat.succ_pos r) hD P P hcan rfl

end Langlands.KazhdanPatterson
