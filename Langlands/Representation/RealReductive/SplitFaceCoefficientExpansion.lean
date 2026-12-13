import Langlands.Representation.RealReductive.StandardFaceLogarithmicCoordinates
import Langlands.Representation.RealReductive.CoefficientFaceLogarithmicExpansion
import Langlands.Representation.RealReductive.CoefficientLogarithmicTerms

/-! # Face expansions at split offsets -/

noncomputable section

open Set MvPolynomial Langlands.Analysis
open scoped Classical

namespace Langlands.RealReductive

universe u v x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R}

namespace CoefficientExpansion

variable {ι : Type x} [Fintype ι] (J : P.splitPart ≃ₗ[ℝ] (ι → ℝ)) (T : P.splitPart)

local notation "Polys" => MvPolynomial (Fin (Module.finrank ℝ P.splitPart)) ℂ
local notation "coord[" H "]" => (fun i => (Module.Basis.repr (Module.finBasis ℝ P.splitPart) H i : ℂ))

private def translatedCoordinate (i : ι) : Polys :=
  linearPolynomial (P := P) (Complex.ofRealCLM.toLinearMap.comp
    ((LinearMap.proj i).comp J.toLinearMap)) + C (J T i : ℂ)

omit [Fintype ι] in
private theorem eval_translatedCoordinate (H : P.splitPart) (i : ι) :
    eval (coord[H]) (translatedCoordinate J T i) = (J (H + T) i : ℂ) := by
  rw [translatedCoordinate, map_add, eval_C, map_add, Pi.add_apply,
    Complex.ofReal_add]
  exact congrArg (· + (J T i : ℂ)) (eval_linearPolynomial (P := P)
    (Complex.ofRealCLM.toLinearMap.comp ((LinearMap.proj i).comp J.toLinearMap)) H)

omit [Fintype ι] in
private theorem totalDegree_translatedCoordinate_le (i : ι) :
    (translatedCoordinate J T i).totalDegree ≤ 1 :=
  (totalDegree_add _ _).trans (max_le (totalDegree_linearPolynomial_le _) (by simp))

/-- Write a logarithmic polynomial family in the split basis, translating the
argument by `T` and absorbing the constant exponential factor. -/
def translatedLogarithmicExpansion (p : (ι → ℂ) → MvPolynomial ι ℂ)
    (d : ℕ) (hd : ∀ θ, (p θ).totalDegree ≤ d) : CoefficientExpansion P Unit where
  polynomial μ _ := Complex.exp (μ T - (P.rho T : ℂ)) • bind₁ (translatedCoordinate J T)
    (p (affineLogarithmicWeightEquiv J μ))
  degreeBound := d
  totalDegree_le μ _ := by
    refine (totalDegree_smul_le _ _).trans ?_
    change ((p (affineLogarithmicWeightEquiv J μ)).eval₂ C (translatedCoordinate J T)).totalDegree ≤ d
    rw [eval₂_eq]
    apply totalDegree_finsetSum_le
    intro m hm
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    apply (totalDegree_finsetProd _ _).trans
    refine le_trans (b := ∑ i ∈ m.support, m i) ?_ ((le_totalDegree hm).trans (hd _))
    apply Finset.sum_le_sum
    intro i _
    exact (totalDegree_pow _ _).trans (by
      simpa only [mul_one] using Nat.mul_le_mul_left (m i) (totalDegree_translatedCoordinate_le J T i))

theorem term_translatedLogarithmicExpansion (p : (ι → ℂ) → MvPolynomial ι ℂ)
    (d : ℕ) (hd : ∀ θ, (p θ).totalDegree ≤ d) (μ : P.ComplexDual) (H : P.splitPart) :
    (translatedLogarithmicExpansion J T p d hd).term μ () H =
      logarithmicPolynomialTerm (p (affineLogarithmicWeightEquiv J μ))
        (affineLogarithmicWeightEquiv J μ) (J (H + T)) := by
  have hev (q : MvPolynomial ι ℂ) : eval (coord[H]) (bind₁ (translatedCoordinate J T) q) =
      eval (fun i => (J (H + T) i : ℂ)) q := by
    change (aeval _) (bind₁ _ _) = _
    rw [aeval_bind₁]
    change eval (fun i => eval (coord[H]) (translatedCoordinate J T i)) q = _
    simp only [eval_translatedCoordinate]
  rw [term, coefficient, translatedLogarithmicExpansion]
  simp only [smul_eq_C_mul, map_mul, eval_C, hev, logarithmicPolynomialTerm,
    affineLogarithmicWeightEquiv_apply, logarithmicExponentEvaluation_affineLogarithmicWeight,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [map_add, Complex.ofReal_add]
  ring

end CoefficientExpansion

namespace ParabolicPair.StandardFace

open CoefficientExpansion

variable (h : P₀.StandardFace P) (hmin : P₀.IsMinimal)
  {I : Type u} [Fintype I] (e : Module.Basis I ℝ P₀.centralSplitRange)

local notation "Δ" => P₀.simpleRestrictedRoots
local notation "S" => h.activeSimpleRoots
local notation "Comp" => (Sᶜ : Set Δ)
local notation "Joint" => I ⊕ S
local notation "L" => P₀.chamberLogarithmicCoordinates hmin e
local notation "D" => P₀.chamberFaceJointDirection S L
local notation "J" => h.jointLogarithmicCoordinates hmin e
local notation "K" => R.maximalCompact × R.maximalCompact
local notation "point[" k "," H "]" => ((k.1 : G) * (P₀.splitPartExp H : G) * (k.2 : G))

private theorem exists_jointThreshold (T : P.splitPart) (r : S → ℝ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ H : P.splitPart, (∀ α ∈ P.positiveRoots, b < α H) →
      ∀ i : S, J (H + T) (Sum.inr i) < r i := by
  obtain ⟨b, hb⟩ := (Set.finite_range (fun i : S => -r i - h.restrictRoot i.val T)).bddAbove
  refine ⟨max 0 b, le_max_left _ _, fun H hH i => ?_⟩
  rw [h.jointLogarithmicCoordinates_inr hmin e, map_add]
  have hi : -r i - h.restrictRoot i.val T ≤ b := hb (mem_range_self i)
  have hj := (le_max_right 0 b).trans_lt (hH _ (h.restrictRoot_activeSimpleRoot_mem_positiveRoots i))
  linarith

include hmin e in
set_option maxHeartbeats 1000000 in
/-- On a split translate whose complementary simple roots are nonnegative,
there is an absolute expansion deep in the face. For strictly positive
complementary roots, the fibers are exact at every face argument. -/
theorem exists_splitFaceCoefficientExpansion {f : G → ℂ}
    (hR : R.IsInnerType) (hz : IsEnvelopingCenterFiniteFunction R f)
    (hK : IsKBifiniteFunction R f) {E₀ : CoefficientExpansion P₀ K}
    (hE₀ : E₀.IsChamberExpansion f) (hlead : E₀.HasFiniteLeadingExponents)
    (k : K) (T : P₀.splitPart) (hT : ∀ j : Comp, 0 ≤ j.val.val T) :
    ∃ E : CoefficientExpansion P Unit, E.degreeBound = E₀.degreeBound ∧
      E.exponents ⊆ h.restrictExponent '' E₀.exponents ∧
      ((∀ j : Comp, 0 < j.val.val T) → ∀ H μ,
        HasSum (fun ν : {ν // h.restrictExponent ν = μ} =>
          E₀.term ν.val k (h.inclusion H + T)) (E.term μ () H)) ∧
      ∃ b : ℝ, 0 ≤ b ∧ ∀ H : P.splitPart, (∀ α ∈ P.positiveRoots, b < α H) →
        Summable (fun μ => ‖E.term μ () H‖) ∧
        HasSum (fun μ => E.term μ () H) (f (point[k, h.inclusion H + T])) := by
  let y (j : Comp) := L T (Sum.inr j.val)
  have hy (j : Comp) : y j ≤ 0 := by
    rw [show y j = -j.val.val T from P₀.chamberLogarithmicCoordinates_inr hmin e T j.val]
    exact neg_nonpos.mpr (hT j)
  obtain ⟨r, p, _, hd, hs, hfiber, hsum⟩ :=
    P₀.exists_coefficientFaceLogarithmicExpansion S hmin e hR hz hK hE₀ hlead k y hy
  let U := (J).symm (h.jointLogarithmicProjection hmin e T)
  let W := affineLogarithmicWeightEquiv J
  let E := translatedLogarithmicExpansion J U p E₀.degreeBound hd
  let x (H : P.splitPart) := J (H + U)
  have hx (H : P.splitPart) : D (x H) + P₀.chamberFaceOffset S L y = h.inclusion H + T := by
    unfold x U
    rw [map_add, LinearEquiv.apply_symm_apply, map_add, add_assoc,
      h.jointLogarithmicProjection_add_offset hmin e,
      ← h.inclusion_jointLogarithmicCoordinates_symm hmin e, LinearEquiv.symm_apply_apply]
  have hw (ν : P₀.ComplexDual) : affineLogarithmicWeight D ν = W (h.restrictExponent ν) :=
    h.affineLogarithmicWeight_chamberFaceJointDirection hmin e ν
  -- Align the finite enumeration for an arbitrary subset with that for the active roots.
  let jointEnum : Fintype Joint := inferInstance
  have heFT (ft : Fintype Joint) : @logarithmicPolynomialTerm Joint ft =
      @logarithmicPolynomialTerm Joint jointEnum :=
    congrArg (@logarithmicPolynomialTerm Joint) (Subsingleton.elim _ _)
  rw [heFT] at hsum hfiber
  let term' (H : P.splitPart) (θ : Joint → ℂ) := logarithmicPolynomialTerm (p θ) θ (x H)
  have he (H : P.splitPart) (μ : P.ComplexDual) : E.term μ () H = term' H (W μ) :=
    term_translatedLogarithmicExpansion J U p E₀.degreeBound hd μ H
  refine ⟨E, rfl, ?_, ?_, ?_⟩
  · rintro μ ⟨⟨⟩, H, hn⟩
    have hp : p (W μ) ≠ 0 := by
      intro hp
      have ht : E.term μ () H ≠ 0 := mul_ne_zero hn (Complex.exp_ne_zero _)
      apply ht
      rw [he]
      simp only [term', hp, logarithmicPolynomialTerm, map_zero, zero_mul]
    obtain ⟨ν, hν, heq⟩ := hs hp
    exact ⟨ν, hν, W.injective ((hw ν).symm.trans heq)⟩
  · intro ht H μ
    have hy' (j : Comp) : y j < 0 := by
      rw [show y j = -j.val.val T from P₀.chamberLogarithmicCoordinates_inr hmin e T j.val]
      exact neg_neg_of_pos (ht j)
    have hi (ν : P₀.ComplexDual) : affineLogarithmicWeight D ν = W μ ↔ h.restrictExponent ν = μ := by
      rw [hw, W.injective.eq_iff]
    let A : {ν // h.restrictExponent ν = μ} ≃ {ν // affineLogarithmicWeight D ν = W μ} :=
      { toFun := fun ν => ⟨ν.val, (hi ν.val).mpr ν.property⟩
        invFun := fun ν => ⟨ν.val, (hi ν.val).mp ν.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hf := hfiber hy' (W μ) (x H)
    rw [hx] at hf
    rw [he]
    exact A.hasSum_iff.mpr hf
  · obtain ⟨b, hb, hdeep⟩ := h.exists_jointThreshold hmin e U r
    refine ⟨b, hb, fun H hH => ?_⟩
    obtain ⟨ha, hv⟩ := hsum (x H) (hdeep H hH)
    rw [hx] at hv
    simp only [he]
    exact ⟨((W.hasSum_iff (f := fun θ => ‖term' H θ‖)).mpr ha.hasSum).summable,
      (W.hasSum_iff (f := term' H)).mpr hv⟩

end ParabolicPair.StandardFace
end Langlands.RealReductive
