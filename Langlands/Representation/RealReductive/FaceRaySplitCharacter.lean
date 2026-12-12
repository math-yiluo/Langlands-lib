import Langlands.Analysis.AffineLineHighestCoefficient
import Langlands.Analysis.PointwiseDerivativeLimitOn
import Langlands.Representation.RealReductive.AffineFaceRaySampling
import Langlands.Representation.RealReductive.SplitLineCoefficientDerivative

/-! # The split derivative of a highest face coefficient -/

open Filter Polynomial
open scoped InnerProductSpace Topology

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

private abbrev FaceParameters (P : ParabolicPair R) :=
  R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact

private noncomputable def splitCoordinate
    (T : P.splitPart) (i : Fin (Module.finrank ℝ P.splitPart)) : ℂ :=
  (Module.finBasis ℝ P.splitPart).repr T i

private theorem continuous_affineRayPolynomial_coeff (E : CoefficientExpansion P (FaceParameters P))
    (ν : P.ComplexDual) (a : FaceParameters P) (X H : P.splitPart) (d : ℕ) :
    Continuous (fun s : ℝ => (E.affineRayPolynomial ν a (s • X) H).coeff d) := by
  let l (i : Fin (Module.finrank ℝ P.splitPart)) : MvPolynomial Unit ℂ :=
    MvPolynomial.C (splitCoordinate X i) * MvPolynomial.X ()
  have hl (i : Fin (Module.finrank ℝ P.splitPart)) : (l i).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  obtain ⟨q, _, hq⟩ :=
    Langlands.Analysis.affineLineCoefficientPolynomial (E.polynomial ν a) l
      (splitCoordinate H) d hl
  have h (s : ℝ) :
      q.eval (fun _ => (s : ℂ)) = (E.affineRayPolynomial ν a (s • X) H).coeff d := by
    rw [hq]
    have hcoord (i : Fin (Module.finrank ℝ P.splitPart)) :
        (l i).eval (fun _ => (s : ℂ)) = splitCoordinate (s • X) i := by
      simp only [l, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        splitCoordinate, map_smul, Finsupp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      exact mul_comm _ _
    simp only [hcoord]
    rfl
  simp_rw [← h]
  exact (MvPolynomial.continuous_eval q).comp (continuous_pi fun _ => Complex.continuous_ofReal)

private theorem highest_affineRayPolynomial_coeff (E : CoefficientExpansion P (FaceParameters P))
    (ν : P.ComplexDual) (a : FaceParameters P) (T H : P.splitPart) (d : ℕ)
    (hd : (E.polynomial ν a).totalDegree ≤ d) :
    (E.affineRayPolynomial ν a T H).natDegree ≤ d ∧
      (E.affineRayPolynomial ν a T H).coeff d =
        (E.affineRayPolynomial ν a 0 H).coeff d := by
  obtain ⟨h, hc⟩ := Langlands.Analysis.affineLineHighestCoefficient (E.polynomial ν a)
    (splitCoordinate T) (splitCoordinate H) d hd
  exact ⟨h, hc (splitCoordinate 0)⟩

private theorem affineRayPolynomial_eq_zero_of_inactive
    (E : CoefficientExpansion P (FaceParameters P)) {ν : P.ComplexDual} (hν : ν ∉ E.exponents)
    (a : FaceParameters P) (T H : P.splitPart) :
    E.affineRayPolynomial ν a T H = 0 := by
  refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.infinite_range_of_injective
    Complex.ofReal_injective).mono ?_)
  rintro _ ⟨t, rfl⟩
  change (E.affineRayPolynomial ν a T H).eval (t : ℂ) = 0
  rw [E.eval_affineRayPolynomial]
  by_contra hn
  exact hν ⟨a, T + t • H, hn⟩

/-- In a split direction, extraction at the highest total neutral degree
intertwines differentiation with the shifted neutral character. -/
def FaceRaySplitCharacterStatement : Prop :=
  ∀ (E : Bool → CoefficientExpansion P (FaceParameters P)) (f : Bool → G → ℂ),
    (∀ i, (E i).IsFaceExpansion (f i)) → (∀ i, (E i).HasFiniteLeadingExponents) →
    ∀ (H : P.splitPart), H ∈ P.openPositiveChamber →
      ∀ {B : Set P.ComplexDual}, B.Finite → (∀ ν ∈ B, (ν H).re = 0) →
        Set.InjOn (fun ν : P.ComplexDual => ν H) B →
        (∀ i ν, ν ∈ (E i).leadingExponents → (ν H).re ≤ 0) →
        (∀ i, (E i).neutralExponents H ⊆ B) →
        ∀ (a : FaceParameters P) (X : P.splitPart),
          (∀ r s : ℝ, HasDerivAt (fun z : ℝ => normalizedAffineFaceValue (f false) a (z • X) H r)
            (normalizedAffineFaceValue (f true) a (s • X) H r) s) →
          (∀ r : ℝ, Continuous (fun s : ℝ => normalizedAffineFaceValue (f true) a (s • X) H r)) →
          ∀ d : ℕ, (∀ ν ∈ (E false).neutralExponents H, ((E false).polynomial ν a).totalDegree ≤ d) →
          (∀ s : ℝ, ∀ ν ∈ (E true).neutralExponents H,
            ((E true).affineRayPolynomial ν a (s • X) H).natDegree ≤ d) ∧
          ∀ μ : B, ((E true).affineRayPolynomial μ.val a 0 H).coeff d =
            (μ.val X - (P.rho X : ℂ)) * ((E false).affineRayPolynomial μ.val a 0 H).coeff d

set_option maxHeartbeats 800000 in
theorem faceRaySplitCharacter : FaceRaySplitCharacterStatement (P := P) := by
  classical
  intro E f hface hfin H hH B hB hre hsep hle hsub a X hdiff hcont d hd
  let Bound (i : Bool) (D : ℕ) := ∀ (s : ℝ) (ν : P.ComplexDual),
    ν ∈ (E i).neutralExponents H → ((E i).affineRayPolynomial ν a (s • X) H).natDegree ≤ D
  have hbase : Bound false d := fun s ν hν =>
    (highest_affineRayPolynomial_coeff (E false) ν a (s • X) H d (hd ν hν)).1
  have hcoeff (D : ℕ) (hD : d ≤ D) (μ : B) (s : ℝ) :
      ((E false).affineRayPolynomial μ.val a (s • X) H).coeff D =
        ((E false).affineRayPolynomial μ.val a 0 H).coeff D := by
    by_cases hμ : μ.val ∈ (E false).exponents
    · exact (highest_affineRayPolynomial_coeff (E false) μ.val a (s • X) H D
        ((hd μ.val ⟨hμ, hre μ.val μ.property⟩).trans hD)).2
    · rw [affineRayPolynomial_eq_zero_of_inactive (E false) hμ,
        affineRayPolynomial_eq_zero_of_inactive (E false) hμ]
  have compare (D : ℕ) (hD : d ≤ D) (hbound : Bound true D) (μ : B) (s : ℝ) :
      Complex.exp (μ.val (s • X) - (P.rho (s • X) : ℂ)) *
          ((E true).affineRayPolynomial μ.val a (s • X) H).coeff D =
        (μ.val X - (P.rho X : ℂ)) *
          (Complex.exp (μ.val (s • X) - (P.rho (s • X) : ℂ)) *
            ((E false).affineRayPolynomial μ.val a 0 H).coeff D) := by
    obtain ⟨S, w, hsample⟩ := affineFaceRaySampling H hH hB hre hsep μ
    let c (i : Bool) (x : ℝ) := Complex.exp (μ.val (x • X) - (P.rho (x • X) : ℂ)) *
      ((E i).affineRayPolynomial μ.val a (x • X) H).coeff D
    let F (i : Bool) (n : ℕ) (x : ℝ) :=
      Complex.exp (-μ.val H * (n : ℂ)) *
        ∑ j : S, w j * (normalizedAffineFaceValue (f i) a (x • X) H ((n : ℝ) + j.val) /
          (↑((n : ℝ) + j.val) : ℂ) ^ D)
    let character := μ.val X - (P.rho X : ℂ)
    have hexp (x : ℝ) :
        μ.val (x • X) - (P.rho (x • X) : ℂ) = (x : ℂ) * character := by
      simp only [character, map_smul, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul, mul_sub]
    have hc (x : ℝ) : c false x = Complex.exp ((x : ℂ) * character) *
        ((E false).affineRayPolynomial μ.val a 0 H).coeff D := by
      dsimp only [c]
      rw [hexp, hcoeff D hD]
    have hCF₁ (n : ℕ) : Continuous (F true n) := by
      apply Continuous.const_mul
      exact continuous_finsetSum _ fun j _ => ((hcont ((n : ℝ) + j.val)).div_const _).const_mul _
    have hder (n : ℕ) (x : ℝ) : HasDerivAt (F false n) (F true n x) x := by
      apply HasDerivAt.const_mul
      apply HasDerivAt.fun_sum
      intro j _
      exact ((hdiff ((n : ℝ) + j.val) x).div_const _).const_mul _
    have hCF (n : ℕ) : ContDiff ℝ 1 (F false n) := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun x => (hder n x).differentiableAt, ?_⟩
      rw [funext fun x => (hder n x).deriv]
      exact hCF₁ n
    have hCc : ContDiff ℝ 1 (c false) := by
      rw [funext hc]
      exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp.mul contDiff_const
    have hCc₁ : Continuous (c true) := by
      simp only [c, hexp]
      exact (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
        (continuous_affineRayPolynomial_coeff (E true) μ.val a X H D)
    have hlim (i : Bool) (hi : Bound i D) (x : ℝ) :
        Tendsto (fun n : ℕ => F i n x) atTop (𝓝 (c i x)) := by
      have h := hsample (E i) (f i) (hface i) (hfin i) (hle i) (hsub i) a (x • X) D (hi x)
      simpa only [Function.comp_def, F, c, Complex.ofReal_natCast] using
        h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hcder := Langlands.Analysis.pointwiseDerivativeLimitOn Set.univ isOpen_univ
      (F false) (c false) (c true) (fun n => (hCF n).contDiffOn) hCc.contDiffOn hCc₁.continuousOn
      (fun x _ => hlim false (fun y ν hν => (hbase y ν hν).trans hD) x)
      (fun x _ => by simpa only [(hder _ x).deriv] using hlim true hbound x)
      s (Set.mem_univ _)
    have hcder' := ((hasDerivAt_mul_const (x := (s : ℂ)) character).cexp.comp_ofReal
      (z := s)).mul_const (((E false).affineRayPolynomial μ.val a 0 H).coeff D)
    have heq := hcder.unique (hcder'.congr_of_eventuallyEq (Eventually.of_forall hc))
    simpa only [c, hexp, character, mul_assoc, mul_comm, mul_left_comm] using heq
  have lower (D : ℕ) (hD : d ≤ D) : Bound true D → Bound true d := by
    induction D, hD using Nat.le_induction with
    | base => exact id
    | succ N hN ih =>
      intro hbound
      apply ih
      intro s ν hν
      let μ : B := ⟨ν, hsub true hν⟩
      have hzero : ((E false).affineRayPolynomial ν a 0 H).coeff (N + 1) = 0 := by
        by_cases hμ : ν ∈ (E false).exponents
        · exact coeff_eq_zero_of_natDegree_lt
            ((highest_affineRayPolynomial_coeff (E false) ν a 0 H d
              (hd ν ⟨hμ, hre ν μ.property⟩)).1.trans_lt (Nat.lt_succ_of_le hN))
        · rw [affineRayPolynomial_eq_zero_of_inactive (E false) hμ, coeff_zero]
      have htop := compare (N + 1) (hN.trans (Nat.le_succ N)) hbound μ s
      change _ * ((E true).affineRayPolynomial ν a (s • X) H).coeff (N + 1) = _ at htop
      simp only [μ, hzero, mul_zero] at htop
      have htop' := (mul_eq_zero.mp htop).resolve_left (Complex.exp_ne_zero _)
      refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rcases eq_or_lt_of_le (Nat.succ_le_iff.mpr hk) with heq | hlt
      · exact heq ▸ htop'
      · exact coeff_eq_zero_of_natDegree_lt ((hbound s ν hν).trans_lt hlt)
  have hbounded : Bound true d :=
    lower (max d (E true).degreeBound) (le_max_left _ _)
      (fun s ν _ => ((E true).natDegree_affineRayPolynomial_le ν a (s • X) H).trans (le_max_right _ _))
  exact ⟨hbounded, fun μ => by simpa using compare d le_rfl hbounded μ 0⟩

/-- The derivative hypothesis for split-character extraction at the
identity compact factors follows from the matrix coefficient derivative. -/
theorem hasDerivAt_normalizedAffineFaceCoefficient
    (π : HilbertRepresentation.{v, w} G) (x : π.Space)
    (y : harishChandraSpace R π.toFrechet) (m : P.zeroLeviSubgroup) (X H : P.splitPart) (r s : ℝ) :
    HasDerivAt
      (fun z : ℝ => normalizedAffineFaceValue (fun g => ⟪x, π.action g y.val⟫_ℂ)
        (1, m, 1) (z • X) H r)
      (normalizedAffineFaceValue (fun g =>
        ⟪x, π.action g (harishChandraRealDerivative R π.toFrechet (Submodule.inclusion P.splitPart_le X) y).val⟫_ℂ)
        (1, m, 1) (s • X) H r) s := by
  have hcomm (T : P.splitPart) : (m : G) * (P.splitPartExp T : G) =
      (P.splitPartExp T : G) * (m : G) :=
    congrArg Subtype.val (P.commute_splitPartExp ⟨m, m.property.1⟩ T).eq
  simpa only [normalizedAffineFaceValue, Subgroup.coe_one, one_mul, mul_one, add_comm _ (r • H),
    ← hcomm] using (splitLineCoefficientDerivative P π (m : G) (r • H) X x y s).const_mul
      (Complex.exp (↑(P.rho H * r) : ℂ))

/-- Every fixed affine sample of a matrix coefficient is continuous in the
split offset. -/
theorem continuous_normalizedAffineFaceCoefficient (π : HilbertRepresentation.{v, w} G)
    (x y : π.Space) (a : R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact)
    (X H : P.splitPart) (r : ℝ) :
    Continuous (fun s : ℝ => normalizedAffineFaceValue (fun g => ⟪x, π.action g y⟫_ℂ)
      a (s • X) H r) := by
  let _ := moduleNormedRing 𝔸
  let _ := moduleNormedAlgebra 𝔸
  refine Continuous.const_mul ?_ _
  refine continuous_const.inner (π.continuous_action.comp (Continuous.prodMk ?_ continuous_const))
  have hsplit : Continuous (fun s : ℝ => (P.splitPartExp (s • X + r • H) : G)) :=
    (continuous_subtype_val.comp P.continuous_splitPartExp).comp
      ((continuous_id.smul continuous_const).add continuous_const)
  exact ((continuous_const.mul hsplit).mul continuous_const).mul continuous_const

end Langlands.RealReductive.CoefficientExpansion
