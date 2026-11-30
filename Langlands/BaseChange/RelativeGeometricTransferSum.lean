import Langlands.BaseChange.RelativeGeometricAssociatedTrace
import Langlands.BaseChange.RelativeGeometricInductionTrace
import Langlands.BaseChange.RelativeGeometricSourceJacquet

/-! # Transferring the sum of relative geometric cells -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric HarmonicAnalysis Induction MeasureTheory
open scoped MonoidAlgebra

universe u v z

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p} [Algebra F D.Carrier]
  (T : D.TopologicalData) {n : ℕ} (B : BlockShape n) (Q S : BlockRefinement B)

local notation "E" => D.Carrier
local notation "H" => B.flatten Q
local notation "K" => B.flatten S
local notation "χQ" => relativeLeviHalfModulus T B Q
local notation "χS" => relativeLeviHalfModulus T B S
local notation "Ind[" X "," Y "]" ξ =>
  smoothInduced (relParabolic E X Y) (MonoidHom.comp ξ (relProjection E X Y))

/-- After induction transfer, the geometric expansion of the relative Jacquet
trace is the sum of the inductions of the geometric source coefficients. The
enumeration and the source refinements depend only on the two parabolics. -/
theorem exists_relativeGeometricTransferSum (hn : 0 < n)
    (hS : (K).parabolic E ≤ B.parabolic E)
    (hAssoc : TwistedLeviAssociatedInductionStatement.{u, v, z}) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.leviTopologicalGroup B
    letI := T.leviT2Space B
    letI := T.leviLocallyCompactSpace B
    letI := T.leviT2Space K
    letI := T.leviLocallyCompactSpace K
    ∃ (b : ℕ) (w : Fin b ≃ BlockMinimalRepresentatives B Q S)
      (L : Fin b → BlockRefinement H),
      (∀ i, IsIntersectionRefinement (F := E) H K (w i).val.val (L i)) ∧
      ∀ [TotallyDisconnectedSpace (B.Levi E)] [MeasurableSpace (B.Levi E)]
        [BorelSpace (B.Levi E)]
        [TotallyDisconnectedSpace ((K).Levi E)] [MeasurableSpace ((K).Levi E)]
        [BorelSpace ((K).Levi E)]
        (μ : Measure (B.Levi E)) [μ.IsHaarMeasure]
        (ν : Measure ((K).Levi E)) [ν.IsHaarMeasure]
        [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (l : ℕ), IsCyclicAlgebra σ l →
      ∀ (CT : SchwartzBruhat (B.Levi E) →ₗ[ℂ] SchwartzBruhat ((K).Levi E)),
        IsLeviInductionTransfer.{u, v, max v z} σ B μ K ν CT →
      ∀ (V : Type z) [AddCommGroup V] [Module ℂ V]
        (Ξ : Representation ℂ ((H).Levi E) V), IsAdmissible Ξ →
        IsFiniteLength ℂ[(H).Levi E] Ξ.asModule →
      ∀ (a : Ξ.Equiv (Ξ.comp (leviAut σ H).toMonoidHom)),
        let τ := Ind[B,H] Ξ
        let A := relInducedSigmaIntertwiner σ B H Ξ a
        let J := relJacquet hS τ
        let ρ := twist (χQ)⁻¹ Ξ
        let c := twistTwistedIntertwiner (leviAut σ H) (χQ)⁻¹
          (fun m => congrArg Inv.inv (relativeLeviHalfModulus_entrywise T B Q σ m)) a
        let U := fun i => B.composeRefinement Q (L i)
        let M := fun i => B.flatten (U i)
        let χ := fun i => relativeLeviHalfModulus T B (U i)
        let ξ := fun i => twist (χ i) (geometricSourceCoefficient T B Q (L i) ρ)
        let d := fun i => twistTwistedIntertwiner (leviAut σ (M i)) (χ i)
          (relativeLeviHalfModulus_entrywise T B (U i) σ)
          (geometricSourceSigmaEquiv T B Q (L i) ρ σ c)
        ∀ hJ : IsAdmissible J,
          ∃ hM : ∀ i, IsAdmissible (Ind[B,M i] (ξ i)),
            twistedDistribution ν J hJ (relJacquetSigmaIntertwiner σ hS A).toLinearMap ∘ₗ CT =
              ∑ i, twistedDistribution μ (Ind[B,M i] (ξ i)) (hM i)
                (relInducedSigmaIntertwiner σ B (M i) (ξ i) (d i)).toLinearMap := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.leviTopologicalGroup B
  let := T.leviT2Space B
  let := T.leviLocallyCompactSpace B
  let := T.leviT2Space K
  let := T.leviLocallyCompactSpace K
  obtain ⟨b, w, L, R, hL, hR, hgeom⟩ :=
    exists_relativeGeometricInductionTrace.{u, v, z} (F := F) T B Q S hn hS
  refine ⟨b, w, L, hL, ?_⟩
  intro _ _ _ _ _ _ μ _ ν _ _ σ l hcyc CT hCT V _ _ Ξ hΞ hfin a τ A J ρ c U M χ ξ d hJ
  obtain ⟨hησ, hI, _, hsum⟩ :=
    hgeom ν σ l hcyc.pos.ne' hcyc.pow_eq_one V Ξ hΞ hfin a hJ
  let C := fun i => (K).flatten (R i)
  let hC : ∀ i, (C i).parabolic E ≤ (K).parabolic E :=
    fun i => Aubert.parabolic_le_of_cuts_subset (Aubert.cuts_subset_flatten K (R i))
  let ω := fun i => (refinedIntersectionTransport E H K (w i).val.val
    (L i) (R i) (hL i).2.1 (hR i).2.1 (T.normalizedRefinedJacquet H (L i) ρ)).comp
    (flattenedLeviEquiv E K (R i)).toMonoidHom
  let η := fun i => relativeCharacterRestriction (hC i) χS
  let ζ := fun i => twist (η i) (twist (relativeLeviHalfModulus T K (R i)) (ω i))
  let I := fun i => Ind[K,C i] (ζ i)
  let e := fun i => relInducedSigmaIntertwiner σ K (C i) (ζ i)
    (twistTwistedIntertwiner (leviAut σ (C i)) (η i) (hησ i)
      (twistTwistedIntertwiner (leviAut σ (C i)) (relativeLeviHalfModulus T K (R i))
        (relativeLeviHalfModulus_entrywise T K (R i) σ)
        (geometricCoefficientSigmaEquiv T H (L i) ρ K (R i) (w i).val.val
          (hL i).2.1 (hR i).2.1 σ c)))
  have hρ : IsAdmissible ρ :=
    (isAdmissible_twist_iff _ _ (isOpen_ker_inv (isOpen_ker_relativeLeviHalfModulus T B Q))).mpr hΞ
  have hρfin : IsFiniteLength ℂ[(H).Levi E] ρ.asModule :=
    (finiteLength_twist_iff _ _).mpr hfin
  have hStage (i : Fin b) : IsAdmissible (Ind[B,K] (I i)) :=
    relInduced_isAdmissible hS (I i) (hI i)
  have hCell (i : Fin b) : ∃ hM : IsAdmissible (Ind[B,M i] (ξ i)),
      twistedDistribution μ (Ind[B,K] (I i)) (hStage i)
          (relInducedSigmaIntertwiner σ B K (I i) (e i)).toLinearMap =
        twistedDistribution μ (Ind[B,M i] (ξ i)) hM
          (relInducedSigmaIntertwiner σ B (M i) (ξ i) (d i)).toLinearMap := by
    have hi := twistedDistribution_geometricInductionStages (F := F) (V := V)
      T B Q S (L i) (R i) (w i).val.val hAssoc (w i).property (hL i).2.1 (hR i).2.1
      hS (hC i) μ σ l hcyc ρ hρ hρfin c
    have hit := hi (hησ i)
    exact hit (hStage i)
  choose hM hMsum using hCell
  refine ⟨hM, ?_⟩
  ext f
  simp only [LinearMap.comp_apply, LinearMap.sum_apply]
  have hf := DFunLike.congr_fun hsum (CT f)
  rw [LinearMap.sum_apply] at hf
  refine hf.trans (Finset.sum_congr rfl fun i _ => ?_)
  exact (DFunLike.congr_fun (hCT _ (I i) (hI i) (e i) (hStage i)) f).trans
    (DFunLike.congr_fun (hMsum i) f)

set_option maxHeartbeats 4200000 in
/-- The transferred geometric expansion uses the unnormalized relative
Jacquet quotients of the original inducing coefficient. -/
theorem exists_relativeGeometricJacquetTraceSum (hn : 0 < n)
    (hS : (K).parabolic E ≤ B.parabolic E)
    (hAssoc : TwistedLeviAssociatedInductionStatement.{u, v, z}) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.leviTopologicalGroup B
    letI := T.leviT2Space B
    letI := T.leviLocallyCompactSpace B
    letI := T.leviT2Space K
    letI := T.leviLocallyCompactSpace K
    ∃ (b : ℕ) (w : Fin b ≃ BlockMinimalRepresentatives B Q S)
      (L : Fin b → BlockRefinement H),
      (∀ i, IsIntersectionRefinement (F := E) H K (w i).val.val (L i)) ∧
      ∀ [TotallyDisconnectedSpace (B.Levi E)] [MeasurableSpace (B.Levi E)]
        [BorelSpace (B.Levi E)]
        [TotallyDisconnectedSpace ((K).Levi E)] [MeasurableSpace ((K).Levi E)]
        [BorelSpace ((K).Levi E)]
        (μ : Measure (B.Levi E)) [μ.IsHaarMeasure]
        (ν : Measure ((K).Levi E)) [ν.IsHaarMeasure]
        [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (l : ℕ), IsCyclicAlgebra σ l →
      ∀ (CT : SchwartzBruhat (B.Levi E) →ₗ[ℂ] SchwartzBruhat ((K).Levi E)),
        IsLeviInductionTransfer.{u, v, max v z} σ B μ K ν CT →
      ∀ (V : Type z) [AddCommGroup V] [Module ℂ V]
        (Ξ : Representation ℂ ((H).Levi E) V), IsAdmissible Ξ →
        IsFiniteLength ℂ[(H).Levi E] Ξ.asModule →
      ∀ (a : Ξ.Equiv (Ξ.comp (leviAut σ H).toMonoidHom)),
        let τ := Ind[B,H] Ξ
        let A := relInducedSigmaIntertwiner σ B H Ξ a
        let J := relJacquet hS τ
        let C := fun i => (H).flatten (L i)
        let hC : ∀ i, (C i).parabolic E ≤ (H).parabolic E :=
          fun i => Aubert.parabolic_le_of_cuts_subset (Aubert.cuts_subset_flatten H (L i))
        let ξ := fun i => relJacquet (B := H) (C := C i) (hC i) Ξ
        ∀ hJ : IsAdmissible J,
          ∃ hI : ∀ i, IsAdmissible (Ind[B,C i] (ξ i)),
            twistedDistribution ν J hJ (relJacquetSigmaIntertwiner σ hS A).toLinearMap ∘ₗ CT =
              ∑ i, twistedDistribution μ (Ind[B,C i] (ξ i)) (hI i)
                (relInducedSigmaIntertwiner σ B (C i) (ξ i)
                  (relJacquetSigmaIntertwiner σ (B := H) (C := C i) (hC i) a)).toLinearMap := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.leviTopologicalGroup B
  let := T.leviT2Space B
  let := T.leviLocallyCompactSpace B
  let := T.leviT2Space K
  let := T.leviLocallyCompactSpace K
  obtain ⟨b, w, L, hL, hsum⟩ :=
    exists_relativeGeometricTransferSum.{u, v, z} (F := F) T B Q S hn hS hAssoc
  refine ⟨b, w, L, hL, ?_⟩
  intro _ _ _ _ _ _ μ _ ν _ _ σ l hcyc CT hCT V _ _ Ξ hΞ hfin a τ A J C hC ξ hJ
  have hNormalized := hsum μ ν σ l hcyc CT hCT
  have hNormalizedΞ := hNormalized V Ξ hΞ hfin a
  obtain ⟨hM, hsum⟩ := hNormalizedΞ hJ
  have hCell (i : Fin b) := by
    have hi := twistedDistribution_geometricSource_eq_relJacquet
      (F := F) (V := V) T B Q (L i) Ξ (hC i) μ σ a
    exact hi (hM i)
  choose hI hcompare using hCell
  refine ⟨hI, ?_⟩
  apply LinearMap.ext
  intro f
  simp only [LinearMap.comp_apply, LinearMap.sum_apply]
  have hf := DFunLike.congr_fun hsum f
  simp only [LinearMap.comp_apply, LinearMap.sum_apply] at hf
  exact hf.trans (Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (hcompare i) f)

end Langlands.BaseChange.TwistedLeviPaleyWiener
