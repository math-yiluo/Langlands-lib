import Langlands.Representation.RealReductive.CoefficientAsymptoticsProof
import Langlands.Representation.RealReductive.DiscreteSeriesFromFaceCoefficient
import Langlands.Representation.RealReductive.FaceRayCompactCoefficientRelations
import Langlands.Representation.RealReductive.FaceRayHighestCoefficientMap
import Langlands.Representation.RealReductive.FaceRayTransverseDecay
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.LanglandsClassification.IrreducibleGKInfinitesimalCharacter
import Langlands.Representation.RealReductive.LanglandsDecompositionProof
import Langlands.Representation.RealReductive.MinimalParabolicPairExistence
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesInducingCharacter
import Langlands.Representation.RealReductive.SphericalXiReflection
import Langlands.Representation.RealReductive.TemperedCommonFaceData
import Langlands.Representation.RealReductive.TemperedDiscreteSeriesEmbeddingStatement
import Langlands.Representation.RealReductive.ZeroLeviVanishingCriterion

/-! # The tempered embedding from coefficient asymptotics and discrete series -/

noncomputable section

open MeasureTheory Measure
open scoped InnerProductSpace TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

open CoefficientExpansion

universe u v w

/-- The tempered embedding follows from either the discrete-series
criterion or the two cusp-form results detecting compact Cartans. -/
def TemperedDiscreteSeriesEmbeddingReductionStatement : Prop :=
  (∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (M : Type v) [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    (S : RealReductiveGroup 𝔸 M) (hS : S.IsInnerType),
      (∀ [MeasurableSpace S.zeroGroup] [BorelSpace S.zeroGroup],
        DiscreteSeriesExistenceStatement.{u, v, w} S) ∨
      (DiscreteCoefficientCuspidalityStatement.{u, v, w} (S.zeroReductive hS) ∧
        CuspidalVanishingStatement (S.zeroReductive hS))) →
  TemperedDiscreteSeriesEmbeddingStatement.{u, v, w}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- For an inner-type group and a chosen minimal pair, the inducing parabolic
can be taken opposite to a standard face of that pair. The discrete-series
criterion is used only on the zero Levi of this face. -/
theorem temperedDiscreteSeriesEmbeddingAt
    (hExist : ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (M : Type v) [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    (S : RealReductiveGroup 𝔸 M) (hS : S.IsInnerType),
      (∀ [MeasurableSpace S.zeroGroup] [BorelSpace S.zeroGroup],
        DiscreteSeriesExistenceStatement.{u, v, w} S) ∨
      (DiscreteCoefficientCuspidalityStatement.{u, v, w} (S.zeroReductive hS) ∧
        CuspidalVanishingStatement (S.zeroReductive hS)))
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R) (hmin : P₀.IsMinimal)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] (μ : Measure R.zeroGroup)
    [μ.IsHaarMeasure] (π : HilbertRepresentation.{v, w} G) (hR : R.IsInnerType)
    (hirr : π.IsIrreducible) (hu : π.IsUnitary) (htemp : IsTempered R π μ) :
    ∃ (P : ParabolicPair R) (_ : P₀.StandardFace P)
      (σ : HilbertRepresentation.{v, w} P.opposite.zeroLeviSubgroup) (ν : P.opposite.ComplexDual),
      P.opposite.IsCuspidal ∧ P.opposite.zeroLevi.IsIrreducibleDiscreteSeries σ ∧
      σ.IsUnitary ∧ (∀ a : P.opposite.splitPart, (ν a).re = 0) ∧
      let induced := P.opposite.normalizedInduction σ ν
      ∃ e : π.Space →ₗᵢ[ℂ] induced.Space, ∀ g x, e (π.action g x) = induced.action g (e x) := by
  have hAsym := coefficientAsymptotics.{u, v}
  have ha := R.isAdmissible_of_isIrreducible_isUnitary π hirr hu
  obtain ⟨H₀, hH₀, E, hle, hstrict, x, y₀, hne⟩ :=
    temperedCommonFaceData P₀ hAsym hR hmin μ inferInstance π hirr hu htemp
  let P := P₀.chamberPointParabolic hmin H₀
  let h := P₀.chamberPointStandardFace hmin hH₀
  let Q := P₀.zeroLeviMinimalPair P hmin h.splitPart_le
  have hQ : Q.IsMinimal := P₀.zeroLeviMinimalPair_isMinimal P hmin h.splitPart_le
  obtain ⟨H, hH, ν, d, k₁, L, hν, hL, ⟨y, m, hy⟩, hCL, _, hLD, hSplit, hNil, S, shift, weight, hlim⟩ :=
    faceRayHighestCoefficientMap hmin hH₀ π hirr hu ha E x y₀ hne
  obtain ⟨hcov, hK, hleft, hKb⟩ := faceRayCompactCoefficientRelations P π hu x shift weight L hlim
    |>.imp_right (fun hs => hs k₁)
  let V := harishChandraSpace R π.toFrechet
  let F : V →ₗ[ℂ] P.zeroLeviSubgroup → ℂ :=
    { toFun := fun y m => L y (k₁, m, 1)
      map_add' := fun y z => by
        funext m
        simp only [map_add, Pi.add_apply]
      map_smul' := fun c y => by
        funext m
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply] }
  have hF : F ≠ 0 := fun h => hy (congrFun (DFunLike.congr_fun h y) m)
  let D := harishChandraLieAction R π.toFrechet
  let X : GKModule.{u, v, w} R :=
    { Space := V
      compactAction := harishChandraKAction R π.toFrechet
      lieAction := D
      compatible := isGKModule_harishChandra R π.toFrechet }
  have hX : X.IsIrreducible := isIrreducibleGKModule_of_isHarishChandraModuleOf (R := R) (H := π)
    ha hirr (isHarishChandraModuleOf_harishChandra R π.toFrechet)
  obtain ⟨χ, hχ⟩ := X.irreducibleGKInfinitesimalCharacter hR hX
  let P' := P.opposite
  let M := P'.zeroLevi
  have hM : M.IsInnerType := P'.zeroLevi_isInnerType_of_leviGroup (langlandsDecomposition 𝔸 G R P' hR).2.2.1
  let _ := M.locallyCompactSpace
  let _ := M.secondCountableTopology
  let _ := M.t2Space
  let _ : MeasurableSpace P'.zeroLeviSubgroup := borel P'.zeroLeviSubgroup
  let _ : BorelSpace P'.zeroLeviSubgroup := ⟨rfl⟩
  let μM : Measure P'.zeroLeviSubgroup := haar
  let _ : μM.IsMulRightInvariant := M.isMulRightInvariant_haar μM
  have hMod := M.modularCharacter_eq_one hM
  let _ : μM.IsInvInvariant := ⟨by
    simpa only [hMod, ENNReal.coe_one, withDensity_const, one_smul] using
      (Langlands.Haar.haarInversionDensity P'.zeroLeviSubgroup μM).1⟩
  have hD (X₀ : M.lieAlgebra) (a : V) (m₀ : P'.zeroLeviSubgroup) :
      HasDerivAt (fun t : ℝ => F a (m₀ * M.exp (t • X₀)))
        (F (D ((1 : ℂ) ⊗ₜ[ℝ] P'.zeroLeviLieMap zeroLeviLieAlgebra X₀) a) m₀) 0 := by
    dsimp only [D]
    rw [harishChandraLieAction_tmul, one_smul]
    exact hLD a k₁ m₀ X₀
  have hS (X₀ : P'.splitPart) (a : V) :
      F (D ((1 : ℂ) ⊗ₜ[ℝ] P'.splitLieMap X₀) a) =
        (ν X₀ + (P'.rho X₀ : ℂ)) • F a := by
    dsimp only [D]
    rw [harishChandraLieAction_tmul, one_smul]
    funext m₀
    change L (harishChandraRealDerivative R π.toFrechet (P.splitLieMap X₀) a) (k₁, m₀, 1) =
      (ν X₀ + (P.opposite.rho X₀ : ℂ)) * L a (k₁, m₀, 1)
    rw [hSplit, P.opposite_rho, LinearMap.neg_apply, Complex.ofReal_neg, sub_eq_add_neg]
    rfl
  have hN (X₀ : R.lieAlgebra) (hX₀ : (X₀ : 𝔸) ∈ P'.nilradical) (a : V) :
      F (D ((1 : ℂ) ⊗ₜ[ℝ] X₀) a) = 0 := by
    dsimp only [D]
    rw [harishChandraLieAction_tmul, one_smul]
    exact funext fun m₀ => hNil a k₁ m₀ X₀ (P.opposite_nilradical ▸ hX₀)
  have htrans (a : V) : IsKBifiniteFunction M (F a) ∧
      ∃ (E' : CoefficientExpansion Q (M.maximalCompact × M.maximalCompact)) (lam : Module.Dual ℝ Q.splitPart),
        E'.IsChamberExpansion (F a) ∧ (∀ T ∈ Q.closedPositiveChamber, T ≠ 0 → lam T < 0) ∧
        ∀ ξ ∈ E'.exponents, ∀ T ∈ Q.openPositiveChamber, (ξ T).re ≤ lam T := by
    let f (g : G) := @inner ℂ π.Space _ x.val (π.action g a.val)
    have hfaceCov (l r : P.zeroLevi.maximalCompact) (m₀ : P.zeroLeviSubgroup) :
        ((E x a).face.rayPolynomial ν (k₁ * P.zeroLeviCompactMap l, m₀, P.zeroLeviCompactMap r * 1) H).coeff d =
          ((E x a).face.rayPolynomial ν (k₁, (l : P.zeroLeviSubgroup) * m₀ * r, 1) H).coeff d := by
      rw [← hL, ← hL]
      exact hcov a k₁ 1 l r m₀
    obtain ⟨E', lam, hCh, hlam, hmajorant⟩ :=
      faceRayTransverseDecay P₀ hmin hH₀ f (E x a).chamber (E x a).face
        (E x a).isChamberExpansion (E x a).chamberFinite (E x a).isRegrouping
        (fun ξ hξ => hle x a ξ hξ.1 H₀ hH₀) (fun ξ hξ => hstrict x a ξ hξ.1)
        H hH ν hν d k₁ 1 hfaceCov
    have he : F a = fun m₀ => ((E x a).face.rayPolynomial ν (k₁, m₀, 1) H).coeff d :=
      funext fun m₀ => hL a (k₁, m₀, 1)
    exact ⟨hKb a, E', lam, he.symm ▸ hCh, hlam,
      fun ξ hξ T hT => hmajorant ξ hξ T (fun α hα => (hT α hα).le)⟩
  have hExistM : ∀ [MeasurableSpace M.zeroGroup] [BorelSpace M.zeroGroup],
      DiscreteSeriesExistenceStatement.{u, v, w} M := by
    rcases hExist 𝔸 P'.zeroLeviSubgroup M hM with hex | ⟨hc, hv⟩
    · exact hex
    let _ := moduleNormedRing 𝔸
    let _ := moduleNormedAlgebra 𝔸
    let _ := M.expChartedSpace
    let step (Z : M.lieAlgebra) (a : V) :=
      D ((1 : ℂ) ⊗ₜ[ℝ] P'.zeroLeviLieMap zeroLeviLieAlgebra Z) a
    have hs (a : V) : F a ∈ M.smoothScalarFunctions :=
      M.contMDiff_of_hasDerivAt_exp (fun b => F b) step (fun b => hCL b k₁ 1)
        (fun b Z g => hD Z b g) a
    let U := F.codRestrict M.smoothScalarFunctions hs
    obtain ⟨A, hA, hz⟩ := P'.parabolicCoefficientCentralEquations zeroLeviLieAlgebra
      ν D χ hχ U hD (fun Z hZ a => Subtype.ext (hN Z hZ a)) (fun Z a => Subtype.ext (hS Z a))
    have hcenter := P'.parabolicCoefficientCenterFinite zeroLeviLieAlgebra ν D χ hχ F hs hD hN hS
    obtain ⟨n, k, c, hl⟩ := hleft
    obtain ⟨hbi, E', lam, hE, hneg, hbound⟩ := htrans y
    have hmem : U y ∈ M.centralRegularSmoothSpace μM A k c := by
      refine (M.mem_centralRegularSmoothSpace μM A k c (U y)).mpr ⟨?_, fun z h => hz z h y, ?_⟩
      · exact zeroLeviExpansionSquareIntegrability (P := P') hAsym hM Q hQ (F y)
          (hcenter y) hbi E' hE lam hneg hbound μM inferInstance
      · intro l
        apply Subtype.ext
        funext g
        simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
          smul_eq_mul, M.smoothScalarBiTranslate_apply, mul_one]
        exact hl l y g
    intro _ _
    exact P'.zeroLeviVanishingCriterion hM hc hv μM Q hQ A hA k c
      ⟨⟨U y, hmem⟩, fun h => hy (congrFun (congrArg (fun f => f.val.val) h) m)⟩
  obtain ⟨δ, hCuspidal, hδ, hUδ, e, he⟩ :=
    P'.discreteSeriesFromFaceCoefficient hAsym hR hM hExistM μM π hirr hu Q hQ ν hν χ hχ F hF
      (fun a => hCL a k₁ 1) hK hD hS hN hleft htrans
  exact ⟨P, h, δ, ν, hCuspidal, hδ, hUδ, hν, e, he⟩

theorem temperedDiscreteSeriesEmbeddingReduction :
    TemperedDiscreteSeriesEmbeddingReductionStatement.{u, v, w} := by
  intro hExist 𝔸 _ _ _ _ _ G _ _ _ R _ _ μ _ π hconn hirr hu htemp
  have hR := connectedRealPointsInnerType 𝔸 G R hconn
  obtain ⟨P₀, hmin⟩ := exists_minimalParabolicPair R
  obtain ⟨P, _, δ, ν, h⟩ :=
    temperedDiscreteSeriesEmbeddingAt hExist P₀ hmin μ π hR hirr hu htemp
  exact ⟨P.opposite, δ, ν, h⟩

end Langlands.RealReductive
