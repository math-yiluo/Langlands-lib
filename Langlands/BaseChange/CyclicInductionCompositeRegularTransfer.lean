import Langlands.BaseChange.CyclicInductionAlgebraFactorCovariance
import Langlands.BaseChange.CyclicInductionCompositeConstantTermMatching
import Langlands.BaseChange.CyclicInductionPadicCompositeUnitMatching
import Langlands.BaseChange.CyclicInductionRegularTransferProof
import Langlands.Representation.RankinSelberg.Measures
import Langlands.TraceFormula.CyclicInductionLocalMatching

/-!
# Transfer of regular tests to a cyclic product algebra

Apply field transfer to the lower test in coordinates adapted to the
product algebra. A normalized parabolic constant term of the field
transfer gives the required Schwartz–Bruhat test on the product.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands Langlands.TraceFormula
open Langlands.RankinSelberg ParabolicConstantTerm

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

universe u v w

/-- Let a cyclic algebra be a product of `p+1` copies of a cyclic field extension of
degree `q`, with the cyclic action given by a shift and a wrap. A regularly supported
lower test has a matching Schwartz–Bruhat upper test, for the Haar measure on the
upper group carried to the normalized Levi Haar measure. -/
def CyclicInductionCompositeRegularTransferStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [CommRing E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
    (D : Type w) [Field D] [ValuativeRel D] [TopologicalSpace D] [IsNonarchimedeanLocalField D]
    [Algebra F D] [FiniteDimensional F D] [IsModuleTopology F D]
    (m p q : ℕ) (hm : 0 < m) (σ : E ≃ₐ[F] E) (τ : D ≃ₐ[F] D),
    IsCyclicAlgebra σ ((p + 1) * q) → IsCyclicAlgebra τ q →
    ∀ (c : E ≃ₐ[F] (Fin (p + 1) → D)), Continuous c → Continuous c.symm →
    (∀ (x : E) (i : Fin p), c (σ x) i.castSucc = c x i.succ) →
    (∀ x : E, c (σ x) (Fin.last p) = τ (c x 0)) →
    ∀ (b : Module.Basis (Fin ((p + 1) * q)) F E)
      (κ : Fˣ →* Circle), κ.ker = LocalClassField.normSubgroup F D →
    ∀ (e₀ : E), c e₀ 0 ≠ 0 → σ e₀ = (-1) ^ (m * ((p + 1) * q - 1)) * e₀ →
    let B := cyclicInductionSplitBlockShape m (p + 1) hm
    letI : MeasurableSpace (GeneralLinear (m * ((p + 1) * q)) F) := borel _
    haveI : BorelSpace (GeneralLinear (m * ((p + 1) * q)) F) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear m E) := borel _
    haveI : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
    letI : MeasurableSpace (B.Levi D) := borel _
    haveI : BorelSpace (B.Levi D) := ⟨rfl⟩
    ∀ (μG : Measure (GeneralLinear (m * ((p + 1) * q)) F)) [μG.IsHaarMeasure]
      (μH : Measure (GeneralLinear m E)),
      μH.map (compositeBlockEquiv hm c) = orbitalDescentLeviHaar D B →
    ∀ φ : SchwartzBruhat (GeneralLinear (m * ((p + 1) * q)) F), IsRegularSupported ⇑φ →
      ∃ f : SchwartzBruhat (GeneralLinear m E),
        AreWeightedTransferMatching (algebraRestrictionEmbedding b m) (κ.comp GeneralLinear.determinant)
          (algebraInductionTransferFactor (LocalField.residueNormalizedAbsoluteValue F).toMonoidHom
            b κ σ e₀) μG μH ⇑φ ⇑f

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transport the lower test along the single conjugacy of block restriction
embeddings. Use field transfer and take its normalized constant term. -/
theorem cyclicInductionCompositeRegularTransfer :
    CyclicInductionCompositeRegularTransferStatement.{u, v, w} := by
  intro F _ _ _ _ _ E _ _ _ _ D _ _ _ _ _ _ _ m p q hm σ τ hσ hτ
    c hc hc' hshift hwrap b κ hκ e₀ he₀ hEig B
  let : MeasurableSpace (GeneralLinear (m * ((p + 1) * q)) F) := borel _
  let : MeasurableSpace (GeneralLinear (m * (p + 1) * q) F) := borel _
  let : MeasurableSpace (GeneralLinear (m * (p + 1)) D) := borel _
  let : MeasurableSpace (GeneralLinear m E) := borel _
  let : MeasurableSpace (B.Levi D) := borel _
  have : BorelSpace (GeneralLinear (m * ((p + 1) * q)) F) := ⟨rfl⟩
  have : BorelSpace (GeneralLinear (m * (p + 1) * q) F) := ⟨rfl⟩
  have : BorelSpace (GeneralLinear (m * (p + 1)) D) := ⟨rfl⟩
  have : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
  have : BorelSpace (B.Levi D) := ⟨rfl⟩
  intro μG _ μH hμH φ hreg
  let b' : Module.Basis (Fin q) F D := (Module.finBasis F D).reindex (finCongr hτ.2.1)
  obtain ⟨x, hx⟩ := exists_conj_algebraRestrictionEmbedding_composite hm c b b'
    (Nat.mul_assoc m (p + 1) q)
  let eG := conjReindexContinuous (Nat.mul_assoc m (p + 1) q) x
  let eH := compositeBlockContinuousEquiv hm c hc hc'
  let μG' := μG.map eG.symm
  have := eG.symm.isHaarMeasure_map μG
  let φ' := Hecke.TestFunction.pullback eG.toHomeomorph φ
  have hφ' : IsRegularSupported ⇑φ' := by
    intro g hg
    have hs := hreg _ hg
    change IsRegularSemisimple (x * GeneralLinear.reindex (finCongr (Nat.mul_assoc m (p + 1) q)) g * x⁻¹) at hs
    have hs' := (isRegularSemisimple_conj_iff x⁻¹ _).mp (by simpa only [inv_inv] using hs)
    change (Matrix.reindex (finCongr (Nat.mul_assoc m (p + 1) q))
      (finCongr (Nat.mul_assoc m (p + 1) q)) g.val).charpoly.Separable at hs'
    rwa [Matrix.charpoly_reindex] at hs'
  let U : OpenSubgroup (GeneralLinear (m * (p + 1)) D) :=
    ⟨standardMaximalCompact D _, isOpen_standardMaximalCompact D _⟩
  let μD := normalizedCompactOpenHaar U (isCompact_standardMaximalCompact D _)
  have : μD.IsHaarMeasure := normalizedCompactOpenHaar_isHaar U (isCompact_standardMaximalCompact D _)
  have hμD : μD (TwistedVanDijk.integralGL D (m * (p + 1))) = 1 :=
    normalizedCompactOpenHaar_self U (isCompact_standardMaximalCompact D _)
  have hEig' := compositeCoordinate_eigen hτ.pos c hshift hwrap e₀ hEig
  obtain ⟨f', _, hmatch⟩ := (cyclicInductionRegularTransfer F D τ q (m * (p + 1)) hτ
    κ hκ b' (c e₀ 0) he₀ hEig' μG' μD).1 φ' hφ'
  have hmatch' : AreWeightedTransferMatching (algebraRestrictionEmbedding b' (m * (p + 1)))
      (κ.comp GeneralLinear.determinant)
      (algebraInductionTransferFactor (LocalField.residueNormalizedAbsoluteValue F).toMonoidHom
        b' κ τ (c e₀ 0)) μG' μD ⇑φ' ⇑f' := by
    have hfactor :
        algebraInductionTransferFactor (m := m * (p + 1)) (LocalField.residueNormalizedAbsoluteValue F).toMonoidHom
          b' κ τ (c e₀ 0) = inductionTransferFactor b' κ τ (c e₀ 0) := by
      funext g
      exact algebraInductionTransferFactor_eq_inductionTransferFactor b' κ τ (c e₀ 0) g
    rwa [hfactor, algebraRestrictionEmbedding_eq_restrictionEmbedding,
      areWeightedTransferMatching_iff_areKappaMatching]
  have hω (g : GeneralLinear (m * (p + 1) * q) F) :
      (κ.comp GeneralLinear.determinant) g = (κ.comp GeneralLinear.determinant) (eG g) := by
    change κ (GeneralLinear.determinant g) = κ (GeneralLinear.determinant (eG g))
    have hdet (z : GeneralLinear (m * (p + 1) * q) F) :
        GeneralLinear.determinant (GeneralLinear.reindex (finCongr (Nat.mul_assoc m (p + 1) q)) z) =
          GeneralLinear.determinant z := by
      apply Units.ext
      exact Matrix.det_reindex_self _ _
    apply congrArg κ
    rw [conjReindexContinuous_apply, map_mul, map_mul, map_inv, hdet,
      mul_comm (GeneralLinear.determinant x), mul_inv_cancel_right]
  let f := Hecke.TestFunction.pullback eH.toHomeomorph (normalizedParabolicConstantTerm D B f')
  refine ⟨f, ?_⟩
  have h :=
    areWeightedTransferMatching_compositeConstantTerm hm hσ hτ c hc hc' hshift hwrap b b'
      κ (fun a ha => map_eq_one_of_ker_eq_normSubgroup κ hκ a ha) e₀ hEig x hx
      (κ.comp GeneralLinear.determinant) (κ.comp GeneralLinear.determinant) hω
      μG μG' (map_symm_map eG μG).symm μH hμH μD hμD φ φ' (fun _ => rfl) f' hmatch'
  have hf : ⇑f = normalizedParabolicConstantTerm D B f' ∘ compositeBlockEquiv hm c := by
    funext g
    exact congrArg (normalizedParabolicConstantTerm D B f') (compositeBlockContinuousEquiv_apply hm c hc hc' g)
  rw [hf]
  exact h

end Langlands.BaseChange
