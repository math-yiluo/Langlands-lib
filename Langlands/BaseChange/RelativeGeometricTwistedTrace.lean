import Langlands.BaseChange.ProductLeviGeometricTwistedTrace
import Langlands.BaseChange.RelativeInductionAutomorphism
import Langlands.BaseChange.TwistedCharacter.TwistRegularity

/-! # Geometric twisted trace expansion for relative induction and Jacquet restriction -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open CategoryTheory hiding eval
open GeneralLinear Geometric HarmonicAnalysis Induction MeasureTheory

universe u v z w

variable {F : Type u} [Field F] [TopologicalSpace F]
  {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p} [Algebra F D.Carrier]
  (T : D.TopologicalData) {n : ℕ} (B : BlockShape n) (Q S : BlockRefinement B)

local notation "E" => D.Carrier
local notation "H" => B.flatten Q
local notation "K" => B.flatten S
local notation "χQ" => relativeLeviHalfModulus T B Q
local notation "χS" => relativeLeviHalfModulus T B S
local notation "Pq" => relParabolic E B H
local notation "pq" => relProjection E B H
set_option quotPrecheck false in
local notation "I" => SmoothRep.pullbackFunctor (flattenedLeviEquivContinuous E B Q).symm ⋙
  T.normalizedRefinedInductionFunctor B Q

private def relativeToInnerJacquet
    (hS : (K).parabolic E ≤ B.parabolic E)
    {W : Type w} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (B.Levi E) W) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (X : SmoothRep.{0, v, z} ℂ ((H).Levi E)),
      τ.Equiv ((I).obj X).representation →
      (twist (χS)⁻¹ (relJacquet hS τ)).Equiv
        ((innerJacquetInductionFunctor T B Q S).obj X).ρ := by
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  intro X e₀
  change (twist (χS)⁻¹ (relJacquet hS τ)).Equiv
    ((T.normalizedRefinedJacquet B S ((I).obj X).representation).comp
      (flattenedLeviEquiv E B S).toMonoidHom)
  exact relativeJacquetNormalizedCongr T B S hS τ e₀

/-- The unnormalized relative Jacquet trace of a relative induction is the
sum of the geometric traces with the output half modulus restored. The input
of the normalized geometric pieces is the inverse half-modulus twist of the
original inducing representation. -/
theorem exists_relativeGeometricTwistedTrace (hn : 0 < n)
    (hS : (K).parabolic E ≤ B.parabolic E) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.leviTopologicalGroup B
    letI := T.leviT2Space K
    letI := T.leviLocallyCompactSpace K
    ∃ (b : ℕ) (w : Fin b ≃ BlockMinimalRepresentatives B Q S)
      (L : Fin b → BlockRefinement H) (R : Fin b → BlockRefinement K)
      (hL : ∀ i, IsIntersectionRefinement (F := E) H K (w i).val.val (L i))
      (hR : ∀ i, IsIntersectionRefinement (F := E) K H (w i).val.val⁻¹ (R i)),
      ∀ [TotallyDisconnectedSpace ((K).Levi E)] [MeasurableSpace ((K).Levi E)]
        [BorelSpace ((K).Levi E)]
        (μ : Measure ((K).Levi E)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant],
      ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (k : ℕ), k ≠ 0 → σ ^ k = 1 →
      ∀ (V : Type z) [AddCommGroup V] [Module ℂ V]
        (Ξ : Representation ℂ ((H).Levi E) V) (_hΞ : IsSmooth Ξ)
        (a : Ξ.Equiv (Ξ.comp (leviAut σ H).toMonoidHom)),
        let τ := smoothInduced Pq (Ξ.comp pq)
        let A := relInducedSigmaIntertwiner σ B H Ξ a
        let J := relJacquet hS τ
        let c := twistTwistedIntertwiner (leviAut σ H) (χQ)⁻¹
          (fun m => congrArg Inv.inv (relativeLeviHalfModulus_entrywise T B Q σ m)) a
        let P := fun i => T.normalizedRefinedInduced K (R i)
          (refinedIntersectionTransport E H K (w i).val.val (L i) (R i) (hL i).2.1 (hR i).2.1
            (T.normalizedRefinedJacquet H (L i) (twist (χQ)⁻¹ Ξ)))
        ∀ (hJ : IsAdmissible J),
          ∃ (hP : ∀ i, IsAdmissible (P i)) (dP : ∀ _i : Fin b, Module.End ℂ _),
            twistedDistribution μ J hJ (relJacquetSigmaIntertwiner σ hS A).toLinearMap =
              ∑ i, characterTwistDistribution (χS) (isOpen_ker_relativeLeviHalfModulus T B S)
                (twistedDistribution μ (P i) (hP i) (dP i)) ∧
            ∀ i f m, eval _ _ (dP i f) (leviAut σ K m) =
              refinedJacquetEntrywiseMap σ H (L i) c.toIntertwiningMap (eval _ _ f m) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.leviTopologicalGroup B
  let := T.leviT2Space K
  let := T.leviLocallyCompactSpace K
  obtain ⟨b, w, L, R, hL, hR, hgeom⟩ :=
    PadicField.TopologicalData.exists_productLeviGeometricTwistedTrace.{u, v, z} (F := F) T B Q S hn
  refine ⟨b, w, L, R, hL, hR, ?_⟩
  intro _ _ _ μ _ _ _ σ k hk hσ V _ _ Ξ hΞ a τ A J c P hJ
  let A₀ := SmoothRep.of (twist (χQ)⁻¹ Ξ)
    ((isSmooth_twist_iff _ _ (isOpen_ker_inv (isOpen_ker_relativeLeviHalfModulus T B Q))).mpr hΞ)
  let τ₀ := ((I).obj A₀).representation
  let e₀ : τ.Equiv τ₀ := by
    exact relativeInductionEquiv T B Q Ξ
  let e : τ₀.Equiv (τ₀.comp (leviAut σ B).toMonoidHom) := by
    exact relativeNormalizedInductionSigmaEquiv T B Q σ Ξ a
  let c₀ : A₀.representation.Equiv
      (A₀.representation.comp (leviAut σ H).toMonoidHom) := c
  let πQ := refinedInducingRepresentation B Q (T.refinedLeviHalfModulus B Q)
    (A₀.representation.comp (flattenedLeviEquiv E B Q).symm.toMonoidHom)
  have he (f : (I).obj A₀) (m : B.Levi E) :
      eval (refinedParabolic E B Q) πQ (e f) (leviAut σ B m) =
        c₀ (eval (refinedParabolic E B Q) πQ f m) := by
    obtain ⟨x, rfl⟩ := e₀.surjective f
    exact relativeNormalizedInductionSigmaEquiv_eval T B Q σ Ξ a x m
  let ρ := ((innerJacquetInductionFunctor T B Q S).obj A₀).ρ
  let d := refinedJacquetEntrywiseMap σ B S e.toIntertwiningMap
  let j := relativeToInnerJacquet T B Q S hS τ A₀ e₀
  let aJ := relJacquetSigmaIntertwiner σ hS A
  have hχ := isOpen_ker_relativeLeviHalfModulus T B S
  have hχinv := isOpen_ker_inv hχ
  have hJinv := (isAdmissible_twist_iff (χS)⁻¹ J hχinv).mpr hJ
  have hρ := isAdmissible_of_equiv j hJinv
  obtain ⟨hP, dP, hsum, hdP⟩ := hgeom μ σ k hk hσ A₀ c₀ e he hρ
  have htransport : twistedDistribution μ (twist (χS)⁻¹ J) hJinv aJ.toLinearMap =
      twistedDistribution μ ρ hρ d := by
    refine twistedDistribution_eq_of_equivariant μ _ hJinv _ hρ _ _ j.toLinearEquiv
      (fun m x => j.toIntertwiningMap.isIntertwining _ _ m x) ?_
    apply relativeJacquetNormalizedCongr_entrywise T B S hS τ σ A e e₀
    intro f
    change e₀ (A f) = e₀ (A (e₀.symm (e₀ f)))
    rw [e₀.symm_apply_apply]
  let U := characterTwistDistribution (χS) hχ
  have hcancel : U (twistedDistribution μ (twist (χS)⁻¹ J) hJinv aJ.toLinearMap) =
      twistedDistribution μ J hJ aJ.toLinearMap := by
    rw [twistedDistribution_twist_eq_comp μ J hJ aJ.toLinearMap (χS)⁻¹ hχinv hJinv]
    apply LinearMap.ext
    intro f
    change twistedDistribution μ J hJ aJ.toLinearMap
      (characterMultiplyTest (χS)⁻¹ hχinv (characterMultiplyTest (χS) hχ f)) = _
    congr 1
    ext m
    rw [characterMultiplyTest_apply, characterMultiplyTest_apply, ← mul_assoc]
    change ((((χS m)⁻¹ : ℂˣ) : ℂ) * (χS m : ℂ)) * f m = f m
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  refine ⟨hP, dP, ?_, hdP⟩
  change twistedDistribution μ J hJ aJ.toLinearMap =
    ∑ i, U (twistedDistribution μ (P i) (hP i) (dP i))
  rw [← map_sum, ← hsum, ← htransport, hcancel]

end Langlands.BaseChange.TwistedLeviPaleyWiener
