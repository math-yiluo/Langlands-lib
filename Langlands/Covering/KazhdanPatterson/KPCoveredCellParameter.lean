import Langlands.Covering.KazhdanPatterson.KPCoveredCellGeneric
import Langlands.Covering.KazhdanPatterson.KPTameTupleSeries
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesCentralCharacterIso
import Langlands.Covering.KazhdanPatterson.KPExceptionalImageJacquet
import Langlands.Covering.KazhdanPatterson.KPTameSeriesVector

/-! # Identifying a genuine principal series by a covered cell exponent -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands BaseChange CharZeroLocalField
open NormalizedTwoCocycle.Extension (projection sectionMap)
open Langlands.Unramified PadicField.TopologicalData
open private tameGeneration from Langlands.Covering.KazhdanPatterson.KPTameTupleCharacter
attribute [local instance] trivialCoefficientAction LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t u : Fin (r+1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
local notation "B" => singletons (r+1)
local notation "Z" => Subgroup.center (leviPreimage B σ)
local notation "S" => kpTorusPowerSection σ H c n hA hσ

/-- The ordered tuple obtained by evaluating the inducing central character
on the power lifts of the coordinate uniformizers. -/
def kpCellCentralTuple (ϖ : Fˣ) (P : KPPrincipalSeriesCharacter σ D ε) : Fin (r+1) → ℂˣ :=
  fun i => P.centralCharacter (kpCellCoordinate σ ϖ i)

/-- The central character is trivial on the integral lift whenever a cell-level
fixed vector occurs in the inducing representation. -/
theorem kpCellCentralCharacter_integral (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (P : KPPrincipalSeriesCharacter σ D ε)
    (hk : letI := D.topology; fixedVectors P.torusRepresentation.obj.representation (kpCoveredCellLevel σ D) ≠ ⊥)
    (z : Z) (hz : z.val.val ∈ D.lift.range) : P.centralCharacter z = 1 := by
  let := D.topology
  rw [kpCoveredCellLevel_eq σ D hn hD] at hk
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hk
  have he : P.torusRepresentation.obj.representation z.val v = v := hv ⟨z.val, hz⟩
  refine Units.ext (smul_left_injective ℂ hv0 ?_)
  exact ((P.torusRepresentation_apply_center z v).symm.trans he).trans (one_smul ℂ v).symm

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) (e : E.Carrier ≃+* F)
  (he : Continuous e) (he' : Continuous e.symm) {ϖ : Fˣ}

include he he' in
set_option maxHeartbeats 1200000 in
theorem kpCellCentralCharacter_power (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (ho : Odd n) (hord : FML.ord F (ϖ : F) = 1) (P : KPPrincipalSeriesCharacter σ D ε)
    (hk : letI := D.topology; fixedVectors P.torusRepresentation.obj.representation (kpCoveredCellLevel σ D) ≠ ⊥)
    {z : Fin (r+1) → ℂˣ} (hz : kpCellCentralTuple σ D ϖ P = z)
    (t : Fin (r+1) → Fˣ) : P.centralCharacter (S t) = kpTupleCharacter (fun i => kpTransportCharacter E e (z i)) t := by
  let χ := P.centralCharacter.comp (S)
  have haxis (i : Fin (r+1)) : χ (Pi.mulSingle i ϖ) = z i := by
    have h := congrFun hz i
    unfold kpCellCentralTuple at h
    unfold kpCellCoordinate at h
    rw [kpCoveredCellDiagonal_eq_powerSection σ H c hA hσ ho] at h
    have hd : uniformizerDiagonal ϖ (Pi.single i (1 : ℤ)) = Pi.mulSingle i ϖ := by
      funext j
      by_cases hji : j = i
      · subst j; simp [uniformizerDiagonal]
      · simp [uniformizerDiagonal, Pi.single_eq_of_ne hji, Pi.mulSingle_eq_of_ne hji]
    rw [hd] at h
    exact h
  obtain ⟨b, u, hu, rfl⟩ := exists_uniformizerDiagonal_mul
    (GeneralLinear.PositiveSpherical.isUniformizingElement_of_ord_eq_one hord) t
  have hunit : χ u = 1 := by
    apply kpCellCentralCharacter_integral σ D hn hD P hk
    rw [kpTorusPowerSection_apply_coe]
    exact hD.sectionMap_diagonalUnits_mem fun j => (FML.unitGroup F).pow_mem (hu j) n
  change χ _ = ∏ i, kpTransportCharacter E e (z i) (ϖ ^ b i * u i)
  rw [map_mul, hunit, mul_one]
  conv_lhs => rw [← Finset.univ_prod_mulSingle (uniformizerDiagonal ϖ b), map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  let ι := MonoidHom.mulSingle (fun _ : Fin (r+1) => Fˣ) i
  change χ (ι (ϖ ^ b i)) = _
  rw [map_zpow, map_zpow, show χ (ι ϖ) = z i from haxis i, map_mul, map_zpow,
    kpTransportCharacter_apply_ord E e he he' _ _ (m := 1) hord, zpow_one,
    kpTransportCharacter_apply_ord E e he he' _ (u i) (m := 0) (FML.ord_unitGroup F _ (hu i)),
    zpow_zero, mul_one]

include he he' in
set_option maxHeartbeats 1400000 in
theorem kpCellCentralCharacter_eq (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (ho : Odd n) (hord : FML.ord F (ϖ : F) = 1)
    (hgcd : Int.gcd (n : ℤ) (((r+1 : ℕ) : ℤ) * (1 + 2 * c) - 1) = 1)
    (P Q : KPPrincipalSeriesCharacter σ D ε)
    (hk : letI := D.topology; fixedVectors P.torusRepresentation.obj.representation (kpCoveredCellLevel σ D) ≠ ⊥)
    {z : Fin (r+1) → ℂˣ} (hz : kpCellCentralTuple σ D ϖ P = z)
    (hQ : IsKPTameTupleSeries E e σ D H c hA hσ ε z Q) : P.centralCharacter = Q.centralCharacter := by
  apply MonoidHom.ext
  intro x
  have hx : x.val ∈ kpTameInducingSubgroup σ c := hQ.1.1 ▸ Q.maximal.center_le x.property
  obtain ⟨⟨a,t⟩, u, hu, hxu⟩ := tameGeneration σ H c hA hσ hgcd hx
  let b : Z := ⟨_, leviPreimageCoefficientInclusion_mem_center B σ a⟩
  let y := (b * S t)⁻¹ * x
  have hy : y.val.val ∈ D.lift.range := by
    have h : y.val = torusSection σ u := by
      change (kpCoefficientPowerSection σ H c hA hσ (a,t)).val⁻¹ * x.val = _
      rw [hxu, inv_mul_cancel_left]
    rw [h, torusSection_coe]
    exact hD.sectionMap_diagonalUnits_mem hu
  have hyp := kpCellCentralCharacter_integral σ D hn hD P hk y hy
  have hyq : Q.centralCharacter y = 1 := hQ.1.2 ⟨_, Q.maximal.center_le y.property⟩ hy
  have hb : P.centralCharacter b = Q.centralCharacter b := (P.coefficient a).trans (Q.coefficient a).symm
  have ht := kpCellCentralCharacter_power σ D hn H c hA hσ E e he he' hD ho hord P hk hz t
  rw [← hQ.2] at ht
  rw [show x = b * S t * y from (mul_inv_cancel_left _ _).symm, map_mul, hyp, map_mul,
    hb, ht, map_mul, hyq, map_mul]

set_option quotPrecheck false in
local notation "I" => (B).leviCongruenceOpenSubgroup F

include he he' in
set_option maxHeartbeats 1600000 in
/-- An exponent belonging to an irreducible tame tuple series determines the
whole genuine irreducible representation up to equivalence. -/
theorem kpCoveredCellEquiv (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (ho : Odd n) (hI : (I).toSubgroup ≤ D.base.toSubgroup)
    (hnp : n.Coprime (residueChar F)) (hϖ : ValuativeRel.valuation F (ϖ : F) < 1)
    (hord : FML.ord F (ϖ : F) = 1)
    (hgcd : Int.gcd (n : ℤ) (((r+1 : ℕ) : ℤ) * (1 + 2 * c) - 1) = 1)
    (Q : KPPrincipalSeriesCharacter σ D ε) {z : Fin (r+1) → ℂˣ}
    (hQ : IsKPTameTupleSeries E e σ D H c hA hσ ε z Q)
    (X : KPGenuineSmoothRep.{0,0} σ D.topology ε) :
    letI := D.topology
    (Q.principalSeries hn).obj.IsIrreducible →
    ∀ (hX : X.obj.IsAdmissible), X.obj.IsIrreducible →
    z ∈ kpCoveredCellExponents σ D hn ho hI hnp hϖ X.obj.representation hX →
    Nonempty (Representation.Equiv X.obj.representation (Q.principalSeries hn).obj.representation) := by
  let := D.topology
  intro hiQ hX hi hz
  obtain ⟨P, ⟨f, hf⟩, hk, hp⟩ := exists_kpCoveredCellEmbedding σ D hn ho hI hnp hϖ X z hX hi hz
  have hc := kpCellCentralCharacter_eq σ D hn H c hA hσ E e he he' hD ho hord hgcd P Q hk (funext hp) hQ
  obtain ⟨a⟩ := KPPrincipalSeriesCharacter.nonempty_principalSeries_iso hn P Q hc
  let g := SmoothRep.equivOfIso a
  let j := g.toIntertwiningMap.comp (SmoothRep.hom f)
  have hj : Function.Injective j := g.injective.comp hf
  have : X.obj.representation.IsIrreducible := hi
  have : (Q.principalSeries hn).obj.representation.IsIrreducible := hiQ
  have : Nontrivial X.obj := CuspidalSupport.nontrivial_of_isIrreducible X.obj.representation
  have hj0 : j ≠ 0 := by
    intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : X.obj)
    exact hx (hj (show j x = j 0 by rw [h]; rfl))
  exact ⟨j.ofBijective ⟨hj, (Representation.IsIrreducible.surjective_or_eq_zero j).resolve_right hj0⟩⟩

end Langlands.KazhdanPatterson
