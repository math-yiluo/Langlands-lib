import Langlands.Representation.RealReductive.FaceRayLineSamplingDerivative
import Langlands.Representation.RealReductive.FaceRayZeroLeviRegularity

/-! # Derivative limits for face sampling at regular zero Levi points -/

set_option autoImplicit false

noncomputable section

open Filter Module
open scoped ContDiff Manifold Topology

namespace Langlands.RealReductive.CoefficientExpansion

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R}

/-- In the complementary split coordinates the zero Levi exponential agrees with
the ambient minimal split exponential. -/
theorem coe_zeroLeviSplitPartExp (hmin : P₀.IsMinimal) (h : P₀.StandardFace P)
    (U : (P₀.zeroLeviMinimalPair P hmin h.splitPart_le).splitPart) :
    let Q := P₀.zeroLeviMinimalPair P hmin h.splitPart_le
    (P₀.splitPartExp (zeroLeviSplitInclusion hmin h U) : G) =
      (((Q.splitPartExp U : P.zeroLeviSubgroup) : G)) := by
  intro Q
  apply R.toUnits_injective
  rw [← P.zeroLevi_toUnits_apply, P₀.coe_splitPartExp, Q.coe_splitPartExp,
    R.toUnits_exp, P.zeroLevi.toUnits_exp]
  rfl

private theorem deriv_affineLine {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → ℂ} {U Y : X} (hg : DifferentiableAt ℝ g U) :
    deriv (fun t : ℝ => g (U + t • Y)) 0 = fderiv ℝ g U Y := by
  have hl := ((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add U
  have hd : HasFDerivAt g (fderiv ℝ g U) (U + (0 : ℝ) • Y) := by
    simpa only [zero_smul, add_zero] using hg.hasFDerivAt
  simpa only [one_smul, id_eq, Function.comp_def] using (hd.comp_hasDerivAt 0 hl).deriv

/-- Regrouped expansions for the line derivatives on bases of the compact
translate space and complementary split space, including the zero direction. -/
def HasComplementarySplitDerivativeExpansions
    (hmin : P₀.IsMinimal) (h : P₀.StandardFace P) (f : G → ℂ) (H : P.splitPart)
    (B : Set P.ComplexDual) : Prop :=
  let Q := P₀.zeroLeviMinimalPair P hmin h.splitPart_le
  let V := compactTranslateSpace R f
  let ι := Fin (finrank ℂ V)
  let κ := Fin (finrank ℝ Q.splitPart)
  ∃ (b : Basis ι ℂ V) (k : ι → R.maximalCompact × R.maximalCompact)
    (e : Basis κ ℝ Q.splitPart),
    (∀ j a, (b j : G → ℂ) a = f (((k j).1 : G) * a * ((k j).2 : G))) ∧
    ∀ (j : ι) (q : Option κ),
      let k₁ := (k j).1
      let k₂ := (k j).2
      let Y := q.elim 0 e
      ∃ (F₀ : CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact))
        (F : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact))
        (g : G → ℂ),
        F₀.IsChamberExpansion g ∧ F₀.HasFiniteLeadingExponents ∧ F.IsRegrouping h F₀ ∧
        F.IsFaceExpansion g ∧ F.HasFiniteLeadingExponents ∧
        (∀ ν ∈ F.leadingExponents, (ν H).re ≤ 0) ∧ F.neutralExponents H ⊆ B ∧
        ∀ (U : Q.splitPart),
          let a (t : ℝ) := (k₁, (Q.splitPartExp (U + t • Y) : P.zeroLeviSubgroup), k₂)
          let s : Set ℝ := {t | U + t • Y ∈ Q.openPositiveChamber}
          (∀ r : ℝ, ContinuousOn (fun t => normalizedFaceValue g (a t) H r) s) ∧
          ∀ (r t : ℝ), t ∈ s →
            HasDerivAt (fun z => normalizedFaceValue f (a z) H r) (normalizedFaceValue g (a t) H r) t

/-- Under compatible expansions of the complementary split derivatives, the
normalized samples converge together with each directional derivative at open
split points of the zero Levi. -/
def FaceRayZeroLeviDerivativeLimitStatement : Prop :=
  letI := moduleNormedRing 𝔸
  letI := moduleNormedAlgebra 𝔸
  letI := R.expChartedSpace
  ∀ (hmin : P₀.IsMinimal) (h : P₀.StandardFace P)
    (E₀ : CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact))
    (E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact))
    (f : G → ℂ), E₀.IsChamberExpansion f → E₀.HasFiniteLeadingExponents →
    E.IsRegrouping h E₀ → E.IsFaceExpansion f → E.HasFiniteLeadingExponents →
    IsKBifiniteFunction R f → ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f →
    ∀ (H : P.splitPart), H ∈ P.openPositiveChamber → P₀.rho (h.inclusion H) = P.rho H →
      let Q := P₀.zeroLeviMinimalPair P hmin h.splitPart_le
      let i := zeroLeviSplitInclusion hmin h
      (∀ U : Q.splitPart, P₀.rho (i U) = Q.rho U) →
      (∀ U ∈ Q.openPositiveChamber,
        ∀ᶠ r : ℝ in atTop, h.inclusion (r • H) + i U ∈ P₀.openPositiveChamber) →
      ∀ {B : Set P.ComplexDual}, B.Finite → (∀ ν ∈ B, (ν H).re = 0) →
        Set.InjOn (fun ν : P.ComplexDual => ν H) B →
        (∀ ν ∈ E.leadingExponents, (ν H).re ≤ 0) → E.neutralExponents H ⊆ B →
        HasComplementarySplitDerivativeExpansions hmin h f H B →
        ∀ (μ : B) (d : ℕ),
          (∀ a, ∀ ν ∈ E.neutralExponents H, (E.rayPolynomial ν a H).natDegree ≤ d) →
          ∃ (S : Finset ℝ) (weight : S → ℂ)
            (L : compactTranslateSpace R f →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ)),
            RecoversFaceRayCoefficients H B μ weight ∧
            (∀ (k₁ k₂ : R.maximalCompact) (m : P.zeroLeviSubgroup),
              L ⟨biTranslate (k₁ : G) (k₂ : G) f,
                  biTranslate_mem_compactTranslateSpace f (k₁, k₂) (mem_compactTranslateSpace f)⟩ m =
                (E.rayPolynomial μ.val (k₁, m, k₂) H).coeff d) ∧
            ∀ w U, U ∈ Q.openPositiveChamber →
              let value (A : compactTranslateSpace R f →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ))
                  (X : P.zeroLevi.lieAlgebra) :=
                A w ((Q.splitPartExp U : P.zeroLeviSubgroup) * P.zeroLevi.exp X)
              ContDiffAt ℝ 1 (value L) 0 ∧
              (∀ t, ContDiffAt ℝ 1 (value (normalizedFaceSample f H μ.val d weight t)) 0) ∧
              Tendsto (fun t => value (normalizedFaceSample f H μ.val d weight t) 0) atTop
                (𝓝 (value L 0)) ∧
              ∀ X, Tendsto
                (fun t => fderiv ℝ (value (normalizedFaceSample f H μ.val d weight t)) 0 X)
                atTop (𝓝 (fderiv ℝ (value L) 0 X))

set_option maxHeartbeats 900000 in
theorem faceRayZeroLeviDerivativeLimit :
    FaceRayZeroLeviDerivativeLimitStatement (P₀ := P₀) (P := P) := by
  classical
  let _ := moduleNormedRing 𝔸
  let _ := moduleNormedAlgebra 𝔸
  let _ := R.expChartedSpace
  let _ := R.lieGroup ∞
  intro hmin h E₀ E f hch hfin₀ hreg hface hfin hK hf H hH hρ Q i hρM hopen
    B hB hre hsep hle hsub hdiff μ d hd
  obtain ⟨L, _, hequiv, hL, hsplit, hregular⟩ := faceRayZeroLeviRegularity hmin h E₀ E f
    hch hfin₀ hreg hface hfin hK hf H hH hρ hρM hopen hB hre hsep hle hsub μ d hd
  obtain ⟨S, weight, hrecover, hsample⟩ := faceRayLineSamplingDerivative (P₀ := P₀) H hH hB hre hsep μ
  let A (t : ℝ) := normalizedFaceSample f H μ.val d weight t
  let V := compactTranslateSpace R f
  let eval (C : V →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ)) (w : V) (T : Q.splitPart) :=
    C w (Q.splitPartExp T : P.zeroLeviSubgroup)
  have hExp : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ R.exp := by
    let _ := moduleNormedRing_completeSpace 𝔸
    let _ := R.rangeChartedSpace
    exact (R.contMDiff_rangeEquiv_and_symm ∞).2.comp R.isExpLieAlgebra.contMDiff_expG
  have hQExp : ContMDiff 𝓘(ℝ, Q.splitPart) 𝓘(ℝ, R.lieAlgebra) ∞
      (fun T => (((Q.splitPartExp T : P.zeroLeviSubgroup) : G))) := by
    let e := P₀.splitLieMap.comp i
    have he (T : Q.splitPart) :
        R.exp (e T) = (((Q.splitPartExp T : P.zeroLeviSubgroup) : G)) := by
      rw [← coe_zeroLeviSplitPartExp hmin h T, P₀.coe_splitPartExp]
      rfl
    simp_rw [← he]
    exact hExp.comp e.toContinuousLinearMap.contDiff.contMDiff
  have hAcont (t : ℝ) (w : V) : ContDiff ℝ ∞ (eval (A t) w) := by
    have hw := contMDiff_of_mem_compactTranslateSpace f hf w.property
    have hterm (j : S) : ContDiff ℝ ∞ (fun T =>
        (w : G → ℂ) ((P.splitPartExp ((t + j.val) • H) : G) * (Q.splitPartExp T : P.zeroLeviSubgroup))) :=
      (hw.comp (contMDiff_const.mul hQExp)).contDiff
    exact ContDiff.sum fun j _ => contDiff_const.mul (hterm j)
  have hAdiff (t : ℝ) (w : V) (U : Q.splitPart) : DifferentiableAt ℝ (eval (A t) w) U :=
    (hAcont t w).contDiffAt.differentiableAt (by simp)
  have hLdiff (w : V) {U : Q.splitPart} (hU : U ∈ Q.openPositiveChamber) :
      DifferentiableAt ℝ (eval L w) U :=
    ((hsplit w).contDiffAt (Q.isOpen_openPositiveChamber.mem_nhds hU)).differentiableAt_one
  obtain ⟨b, k, e, hk, hexp⟩ := hdiff
  have hb (j : Fin (finrank ℂ V)) (q : Option (Fin (finrank ℝ Q.splitPart)))
      (U : Q.splitPart) (hU : U ∈ Q.openPositiveChamber) :
      let Y := q.elim 0 e
      Tendsto (fun t => eval (A t) (b j) U) atTop (𝓝 (eval L (b j) U)) ∧
        Tendsto (fun t => fderiv ℝ (eval (A t) (b j)) U Y) atTop
          (𝓝 (fderiv ℝ (eval L (b j)) U Y)) := by
    intro Y
    obtain ⟨F₀, F, g, hgch, hgfin₀, hgreg, hgface, hgfin, hgle, hgsub, hgdiff⟩ :=
      hexp j q
    let G₀ : Bool → CoefficientExpansion P₀ _ := fun | false => E₀ | true => F₀
    let G' : Bool → CoefficientExpansion P _ := fun | false => E | true => F
    let f' : Bool → G → ℂ := fun | false => f | true => g
    have hG (a : Bool) : (G₀ a).IsChamberExpansion (f' a) ∧
        (G₀ a).HasFiniteLeadingExponents ∧ (G' a).IsRegrouping h (G₀ a) ∧
        (G' a).IsFaceExpansion (f' a) ∧ (G' a).HasFiniteLeadingExponents := by
      cases a
      · exact ⟨hch, hfin₀, hreg, hface, hfin⟩
      · exact ⟨hgch, hgfin₀, hgreg, hgface, hgfin⟩
    have hle' : ∀ a ν, ν ∈ (G' a).leadingExponents → (ν H).re ≤ 0 := by
      intro a
      cases a
      · exact hle
      · exact hgle
    have hsub' : ∀ a, (G' a).neutralExponents H ⊆ B := by
      intro a
      cases a
      · exact hsub
      · exact hgsub
    let m (t : ℝ) : P.zeroLeviSubgroup := Q.splitPartExp (U + t • Y)
    let s : Set ℝ := {t | U + t • Y ∈ Q.openPositiveChamber}
    have hs : IsOpen s := Q.isOpen_openPositiveChamber.preimage
      (continuous_const.add (continuous_id.smul continuous_const))
    have hzero : (0 : ℝ) ∈ s := by
      change U + (0 : ℝ) • Y ∈ Q.openPositiveChamber
      simpa only [zero_smul, add_zero] using hU
    have hline (t : ℝ) (ht : t ∈ s) :
        P.splitProj ((i U + t • i Y : P₀.splitPart) : 𝔸) = 0 ∧
        (m t : G) = (P₀.splitPartExp (i U + t • i Y) : G) ∧
        (∀ᶠ r : ℝ in atTop, h.inclusion (r • H) + (i U + t • i Y) ∈ P₀.openPositiveChamber) := by
      rw [← map_smul, ← map_add]
      exact ⟨LinearMap.mem_ker.mp (U + t • Y).property.2,
        (coe_zeroLeviSplitPartExp hmin h (U + t • Y)).symm, hopen (U + t • Y) ht⟩
    obtain ⟨hcv, hcd⟩ := hsample h G₀ G' f' hG hρ hle' hsub' (i U) (i Y) (k j).1 (k j).2
      m s hs hline (hgdiff U).1 (hgdiff U).2 d (fun t _ => hd ((k j).1, m t, (k j).2))
    let w : V :=
      ⟨biTranslate ((k j).1 : G) ((k j).2 : G) f,
        biTranslate_mem_compactTranslateSpace f (k j) (mem_compactTranslateSpace f)⟩
    have hw : w = b j := (Subtype.ext (funext (hk j))).symm
    have hcoeff (t : ℝ) :
        ((E.rayPolynomial μ.val ((k j).1, m t, (k j).2) H).coeff d) =
          eval L (b j) (U + t • Y) := by
      rw [← hw]
      exact (hL (k j).1 (k j).2 (m t)).symm
    constructor
    · have hlim := hcv 0 hzero
      change Tendsto (fun r => eval (A r) w (U + (0 : ℝ) • Y)) atTop
        (𝓝 ((E.rayPolynomial μ.val ((k j).1, m 0, (k j).2) H).coeff d)) at hlim
      simpa only [hcoeff, hw, zero_smul, add_zero] using hlim
    · have hlim := hcd 0 hzero
      change Tendsto (fun r => deriv (fun t => eval (A r) w (U + t • Y)) 0) atTop
        (𝓝 (deriv (fun t => ((E.rayPolynomial μ.val ((k j).1, m t, (k j).2) H).coeff d)) 0))
        at hlim
      simpa only [hw, hcoeff, deriv_affineLine (hAdiff _ _ _), deriv_affineLine (hLdiff _ hU)]
        using hlim
  have heval (C : V →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ)) (w : V) (T : Q.splitPart) :
      ∑ j, b.repr w j • eval C (b j) T = eval C w T := by
    simpa only [eval, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply] using
      congrArg (fun w' => eval C w' T) (b.sum_repr w)
  have hFDeriv (C : V →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ)) (w : V) (U Y : Q.splitPart)
      (hc : ∀ w', DifferentiableAt ℝ (eval C w') U) :
      ∑ j, b.repr w j • fderiv ℝ (eval C (b j)) U Y = fderiv ℝ (eval C w) U Y := by
    have hs := HasFDerivAt.sum (u := Finset.univ) fun j _ =>
      (hc (b j)).hasFDerivAt.const_smul (b.repr w j)
    have heq : eval C w =ᶠ[𝓝 U] ∑ j, b.repr w j • eval C (b j) :=
      Eventually.of_forall fun T => by
        simpa only [Finset.sum_apply, Pi.smul_apply] using (heval C w T).symm
    rw [(hs.congr_of_eventuallyEq heq).fderiv]
    simp only [sum_apply, smul_apply]
  have hEvalLim (w : V) (U : Q.splitPart) (hU : U ∈ Q.openPositiveChamber) :
      Tendsto (fun t => eval (A t) w U) atTop (𝓝 (eval L w U)) := by
    rw [← heval L w U]
    exact (tendsto_finsetSum Finset.univ fun j _ =>
      ((hb j none U hU).1).const_smul (b.repr w j)).congr (fun t => heval (A t) w U)
  have hBasisDeriv (w : V) (U : Q.splitPart) (hU : U ∈ Q.openPositiveChamber)
      (q : Fin (finrank ℝ Q.splitPart)) :
      Tendsto (fun t => fderiv ℝ (eval (A t) w) U (e q)) atTop (𝓝 (fderiv ℝ (eval L w) U (e q))) := by
    rw [← hFDeriv L w U (e q) (fun w' => hLdiff w' hU)]
    exact (tendsto_finsetSum Finset.univ fun j _ =>
      ((hb j (some q) U hU).2).const_smul (b.repr w j)).congr
        (fun t => hFDeriv (A t) w U (e q) (hAdiff t · U))
  have hDerivLim (w : V) (U Y : Q.splitPart) (hU : U ∈ Q.openPositiveChamber) :
      Tendsto (fun t => fderiv ℝ (eval (A t) w) U Y) atTop (𝓝 (fderiv ℝ (eval L w) U Y)) := by
    have hsum (C : V →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ)) :
        ∑ q, e.repr Y q • fderiv ℝ (eval C w) U (e q) = fderiv ℝ (eval C w) U Y := by
      simpa only [map_sum, map_smul] using congrArg (fderiv ℝ (eval C w) U) (e.sum_repr Y)
    rw [← hsum L]
    exact (tendsto_finsetSum Finset.univ fun q _ =>
      (hBasisDeriv w U hU q).const_smul (e.repr Y q)).congr (fun t => hsum (A t))
  have hQmin := P₀.zeroLeviMinimalPair_isMinimal P hmin h.splitPart_le
  refine ⟨S, weight, L, hrecover, hL, fun w U hU => ⟨hregular w U hU, ?_, ?_, ?_⟩⟩
  · intro t
    exact ParabolicPair.zeroLeviCompactSplitCOne zeroLeviLieAlgebra P Q hQmin f hK hf (A t)
      (normalizedFaceSample_equivariant f H μ.val d weight t)
      (fun v => ((hAcont t v).of_le (by simp)).contDiffOn) w U hU
  · simpa only [RealReductiveGroup.exp_zero, mul_one] using hEvalLim w U hU
  · exact ParabolicPair.zeroLeviCompactSplitDerivativeLimit zeroLeviLieAlgebra P Q
      hQmin f hK hf L A hequiv
      (fun t => normalizedFaceSample_equivariant f H μ.val d weight t) U hU (fun v => hLdiff v hU)
      (fun t v => hAdiff t v U) (fun v => hEvalLim v U hU) (fun v Y => hDerivLim v U Y hU) w

end Langlands.RealReductive.CoefficientExpansion
