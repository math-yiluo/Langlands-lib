import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerDimensionStatement
import Langlands.Covering.KazhdanPatterson.KPWhittakerTameExceptionalRank
import Langlands.Covering.KazhdanPatterson.KPTameExceptionalRealization
import Langlands.Covering.KazhdanPatterson.KPWhittakerImageTransfer
import Langlands.Covering.KazhdanPatterson.KPWhittakerCharacterScaling
import Langlands.Covering.KazhdanPatterson.KPLocalIntegralSplittingProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalRootData
import Langlands.Covering.KazhdanPatterson.KPRankOneComposite
import Langlands.Covering.KazhdanPatterson.KPWhittakerIntegralConvergence

/-! # Proof of Theorem I.3.5 of Kazhdan–Patterson -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open MeasureTheory MeasureTheory.Measure
open HarmonicAnalysis (UnitaryAdditiveCharacter)
open scoped ValuativeRel

attribute [local instance] trivialCoefficientAction

attribute [-instance] NormalizedTwoCocycle.Extension.instTopologicalSpace

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The uniformizer `ϖ` as a unit. -/
local notation "ϖ₀" => Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)

section RankZero

variable {n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear (0 + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

include hn in
/-- For `GL₁`, the functionals on the inducing space of a principal series with the tame inducing
subgroup form a space of dimension `kpFreeDotOrbitImageCount 1 n c`: the counting bounds apply to
the whole dual, with no simple transposition to test. -/
theorem finrank_top_dual_torusRepresentation_rankZero (P : KPPrincipalSeriesCharacter σ D ε)
    (c : ℤ) (hT : P.subgroup = kpTameInducingSubgroup σ c) :
    letI := D.topology
    Module.finrank ℂ (⊤ : Submodule ℂ (Module.Dual ℂ P.torusRepresentation.obj.obj)) =
      kpFreeDotOrbitImageCount (0 + 1) n c := by
  let : TopologicalSpace σ.Extension := D.topology
  refine le_antisymm (finrank_le_kpFreeDotOrbitImageCount hn P c hT ⊤ fun i => i.elim0) ?_
  refine kpFreeDotOrbitImageCount_le_finrank hn P c ⊤ 1 fun m _ => ?_
  obtain ⟨b, rfl⟩ := kpTameClass_surjective (σ := σ) c m
  exact ⟨_, Submodule.mem_top, kpTameSupportedAt_torusEvaluationDual hn P c hT b⟩

end RankZero

section AtCover

variable {r n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}

set_option maxHeartbeats 4000000 in
/-- Kazhdan–Patterson, Theorem I.3.5, at one cover whose cocycle on the torus is the
Kazhdan–Patterson pairing for the Hilbert symbol or its inverse, when `|n| = 1` and the cover has a
normalized integral splitting. -/
theorem kpExceptionalWhittakerDimensionAtCover_of_normalized
    (hζ : (primitiveRoots n F).Nonempty) {H : Fˣ →* Fˣ →* rootsOfUnity n F}
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hn : (n : F) ≠ 0) (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    {D₀ : LocalSplitData (projection σ)} (hD₀ : IsKPNormalizedIntegralSplitData σ D₀ hn) :
    KPExceptionalWhittakerDimensionAtCover σ H c hn hA hσ := by
  intro D ε P hexc g hg U μ hμ I hI ψ
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : LocallyCompactSpace (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : Fintype 𝓀[F] := Fintype.ofFinite _
  -- a tame, unit-symmetric datum with the same central character
  obtain ⟨P₀, hP₀c, hP₀⟩ :=
    P.exists_isTameUnitSymmetric_of_exceptional hζ hH hn hn1 hD₀ c hA hσ hexc
  have hexc₀ : IsKPExceptionalCharacter σ H c hA hσ P₀.centralCharacter := by
    rw [hP₀c]
    exact hexc
  have : FiniteDimensional ℂ P₀.torusRepresentation.obj.obj :=
    P₀.finiteDimensional_torusRepresentation hn
  -- an additive character of conductor `𝒪`
  obtain ⟨a, hψ0, y, hy, hψy⟩ := exists_scale_conductor_zero ψ
  rw [rank_kpWhittakerFunctionals_scale D hn ψ a]
  have hI0 : I ≠ 0 := HasKPIntertwiningIntegral.ne_zero hn hμ hI
  have hreg := isKPRegular_of_isKPExceptionalCharacter σ H c hA hσ _ hexc
  -- a Haar measure on the lifted upper unipotent group
  let : MeasurableSpace (kpWhittakerSubgroup σ D hn) := kpWhittakerBorel σ D hn
  have : BorelSpace (kpWhittakerSubgroup σ D hn) := ⟨rfl⟩
  have : LocallyCompactSpace (kpWhittakerSubgroup σ D hn) :=
    (kpParabolicTriple σ D hn (singletons (r + 1))).closed_U.locallyCompactSpace
  let K : TopologicalSpace.PositiveCompacts (kpWhittakerSubgroup σ D hn) := Classical.arbitrary _
  let μW : Measure (kpWhittakerSubgroup σ D hn) := Measure.haarMeasure K
  have hμW : μW.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure K
  have : μW.IsMulRightInvariant := kpWhittaker_isMulRightInvariant D hn μW hμW
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- `GL₁`: the image of `I` has the Whittaker functionals of the whole principal series of `P₀`
    have hw : (Fin.revPerm : Equiv.Perm (Fin (0 + 1))) = 1 :=
      Equiv.ext fun i => Fin.ext (by
        have h1 := (Fin.revPerm i).isLt
        have h2 := i.isLt
        simp only [Equiv.Perm.one_apply]
        omega)
    have hg1 : projection σ g = 1 := by rw [hg, hw, map_one]
    have hgc : g ∈ Subgroup.center σ.Extension :=
      σ.ker_projection_le_center (MonoidHom.mem_ker.mpr hg1)
    have hQ : (P.weylTwist hg).centralCharacter = P₀.centralCharacter := by
      rw [KPPrincipalSeriesCharacter.centralCharacter_weylTwist, hP₀c]
      refine MonoidHom.ext fun z => ?_
      rw [kpWeylTwist_apply]
      congr 1
      apply Subtype.ext
      apply Subtype.ext
      change g⁻¹ * ((z : leviPreimage (singletons (0 + 1)) σ) : σ.Extension) * g = _
      rw [mul_assoc, Subgroup.mem_center_iff.mp hgc, inv_mul_cancel_left]
    let J := Representation.IntertwiningMap.id (P₀.principalSeries hn).obj.representation
    have hJ : J ≠ 0 := by
      intro h0
      apply hI0
      obtain ⟨e⟩ := KPPrincipalSeriesCharacter.nonempty_principalSeries_iso hn (P.weylTwist hg) P₀ hQ
      refine Representation.IntertwiningMap.ext (LinearMap.ext fun f => ?_)
      apply SmoothRep.hom_inv_injective e.symm
      have h1 : SmoothRep.hom e.hom (I f) = 0 := by
        have := congrArg (fun T => T (SmoothRep.hom e.hom (I f))) h0
        simpa [J] using this
      change SmoothRep.hom e.hom (I f) = SmoothRep.hom e.hom 0
      rw [h1, map_zero]
    rw [rank_kpWhittakerFunctionals_intertwinerImage_eq_of_centralCharacter hn (ψ.scale a) hP₀c.symm
      hQ hreg I J hI0 hJ, rank_kpWhittakerFunctionals_intertwinerImage hn (ψ.scale a) J μW]
    have hJt : kpWhittakerTranspose hn (ψ.scale a) J μW = LinearMap.id :=
      LinearMap.ext fun ℓ =>
        kpWhittakerTranspose_eq_of_forall hn (ψ.scale a) J μW ℓ ℓ (LinearMap.comp_id _).symm
    rw [hJt, LinearMap.range_id, ← Module.finrank_eq_rank,
      finrank_top_dual_torusRepresentation_rankZero hn P₀ c hP₀.1]
  · -- `r ≥ 1`: compare with the standard intertwiner at `P₀` for the coordinate measure
    obtain ⟨ϖ, hϖ⟩ := GeneralLinear.Iwasawa.exists_isUniformizingElement F
    let : MeasurableSpace F := borel F
    have : BorelSpace F := ⟨rfl⟩
    let μF : Measure F := Measure.addHaar
    have hnull : μF {0} = 0 := measure_singleton_eq_zero hϖ μF 0
    have hπ : FML.ord F ((ϖ₀ : Fˣ) : F) = 1 := LocalField.ord_uniformizer F
    have hroot := kpTameRootCondition_of_exceptional H c hA hσ hexc₀ Fin.revPerm
    have hPow : P₀.PowerRootCondition hn ϖ₀ Fin.revPerm :=
      P₀.powerRootCondition_of_norm hn H c hA hσ fun a b hab hwab => (hroot a b hab hwab).2
    obtain ⟨I₀, hI₀⟩ := exists_hasKPIntertwiningIntegral_coordinate hn μF inferInstance hπ _
      Fin.revPerm rfl P₀ g hg hPow
    have hI₀0 : I₀ ≠ 0 := HasKPIntertwiningIntegral.ne_zero hn
      (isKPIntertwiningHaarMeasure_kpInversionMeasure hn hg μF inferInstance).1 hI₀
    have hQ : (P.weylTwist hg).centralCharacter = (P₀.weylTwist hg).centralCharacter := by
      rw [KPPrincipalSeriesCharacter.centralCharacter_weylTwist,
        KPPrincipalSeriesCharacter.centralCharacter_weylTwist, hP₀c]
    have : FiniteDimensional ℂ (P₀.weylTwist hg).torusRepresentation.obj.obj :=
      (P₀.weylTwist hg).finiteDimensional_torusRepresentation hn
    rw [rank_kpWhittakerFunctionals_intertwinerImage_eq_of_centralCharacter hn (ψ.scale a)
      hP₀c.symm hQ hreg I I₀ hI0 hI₀0,
      rank_kpWhittakerFunctionals_intertwinerImage hn (ψ.scale a) I₀ μW, ← Module.finrank_eq_rank,
      finrank_range_kpWhittakerTranspose_revPerm hn (ψ.scale a) hζ hH hD₀ μF inferInstance hnull c
        hA hσ hn1 hψ0 hy hψy hr P₀ hP₀ hexc₀ hg I₀ hI₀ μW]

end AtCover

/-- **Kazhdan–Patterson, Theorem I.3.5.** When the residue characteristic does not divide `n`,
the Whittaker functionals on every exceptional representation of the Kazhdan–Patterson cover of
`GL_{r+1}` with parameter `c` form a space of dimension `kpFreeDotOrbitImageCount (r + 1) n c`. -/
theorem kpExceptionalWhittakerDimension : KPExceptionalWhittakerDimensionStatement.{u} := by
  intro F _ _ _ _ r n _ hζ hn H hH c hc ψ hψ hn1 hA σ hσ
  obtain ⟨D₀, hD₀, -⟩ :=
    (kpLocalIntegralSplitting F (r + 1) n hζ hn H hH c hc ψ hψ (Nat.succ_pos r)).2 hn1
  exact kpExceptionalWhittakerDimensionAtCover_of_normalized hζ hH hn hn1 c hA hσ hD₀

end Langlands.KazhdanPatterson
