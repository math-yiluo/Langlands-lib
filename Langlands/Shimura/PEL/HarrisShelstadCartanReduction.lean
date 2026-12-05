import Langlands.Shimura.PEL.HarrisShelstadEllipticLimit
import Langlands.Shimura.PEL.HarrisNonEllipticDeformation
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerSign
import Langlands.Shimura.Unitary.SignatureEllipticEigenbasis
import Langlands.Combinatorics.FiniteOccurrenceMatching
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Topology.Sequences

/-! # Reduction of the Harris elliptic limit to diagonal points -/

noncomputable section

open Algebra NumberField Filter MeasureTheory MeasureTheory.Measure
open scoped Classical TensorProduct Topology

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "I" => (E →+* ℝ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "V" => (I → M)
local notation "B" => (ℝ ⊗[ℚ] A)

private abbrev toSplitComplex : G →* ((I → Mˣ) × ℂˣ) :=
  (C.scalarGroupSplitting D.totallyRealBasis ℂ).toMonoidHom.comp
    (AlgebraInvolution.pointsMap σ ((Algebra.ofId ℝ ℂ).restrictScalars ℚ))

private theorem toSplitComplex_matrix (g : G) (τ : I) :
    ((toSplitComplex D C g).1 τ : M) = pointMatrices D C g τ := by
  let j := (Algebra.ofId ℝ ℂ).restrictScalars ℚ
  have h (x : B) :
      (C.scalarMatrixEquiv D.totallyRealBasis ℂ (AlgebraInvolution.changeCoefficients j x) τ).1 =
        D.realMatrixEquiv C x τ := by
    induction x using TensorProduct.inductionOn with
    | tmul r a =>
      rw [AlgebraInvolution.changeCoefficients_tmul, C.scalarMatrixEquiv_tmul]
      have hr : r ⊗ₜ[ℚ] a = r • ((1 : ℝ) ⊗ₜ[ℚ] a) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hr, map_smul]
      change (r : ℂ) • (C.evaluation a τ).map (algebraMap ℂ ℂ) =
        r • C.realMatrixEquiv D.totallyRealBasis ((1 : ℝ) ⊗ₜ[ℚ] a) τ
      rw [C.realMatrixEquiv_one_tmul]
      ext i k
      simp [Matrix.smul_apply, Complex.real_smul]
    | add x y hx hy =>
      simp only [map_add, Pi.add_apply, Prod.fst_add, hx, hy]
  exact h g.realElement

private theorem isStablyConjugate_of_matrices {g h : G}
    (hν : multiplier σ g = multiplier σ h)
    (hconj : ∀ τ : I, ∃ U : Mˣ,
      U.val * pointMatrices D C g τ = pointMatrices D C h τ * U.val) :
    IsStablyConjugate D g h := by
  choose U hU using hconj
  have hs : IsConj (toSplitComplex D C g) (toSplitComplex D C h) := by
    refine isConj_iff.mpr ⟨(U, 1), mul_inv_eq_iff_eq_mul.mpr ?_⟩
    apply Prod.ext
    · funext τ
      apply Units.ext
      simpa only [Prod.fst_mul, Pi.mul_apply, Units.val_mul, toSplitComplex_matrix] using hU τ
    · change 1 * (toSplitComplex D C g).2 = (toSplitComplex D C h).2 * 1
      rw [one_mul, mul_one]
      exact congrArg (Units.map ((Algebra.ofId ℝ ℂ).toMonoidHom)) hν
  let e : AlgebraInvolution.Points σ ℂ ≃* ((I → Mˣ) × ℂˣ) :=
    C.scalarGroupSplitting D.totallyRealBasis ℂ
  have hback := e.symm.toMonoidHom.map_isConj hs
  change IsConj
    (e.symm (e (AlgebraInvolution.pointsMap σ ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) g)))
    (e.symm (e (AlgebraInvolution.pointsMap σ ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) h))) at hback
  change IsConj (AlgebraInvolution.pointsMap σ ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) g)
    (AlgebraInvolution.pointsMap σ ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) h)
  simpa only [MulEquiv.symm_apply_apply] using hback

private def diagonalPoint (c : ℝˣ) (d : I → Fin n → ℂ)
    (hd : ∀ τ j, Complex.normSq (d τ j) = (c : ℝ)) : G := by
  let x : Vˣ := MulEquiv.piUnits.symm fun τ =>
    GroupScheme.GeneralLinear.diagonalMatrixUnits ℂ fun j =>
      Units.mk0 (d τ j) (fun h => c.ne_zero (by rw [← hd τ j, h, map_zero]))
  let e := D.realMatrixEquiv C
  let y : Bˣ := Units.map e.symm.toMonoidHom x
  have hy : e (y : B) = fun τ => Matrix.diagonal (d τ) := by
    rw [show (y : B) = e.symm x.val from rfl, e.apply_symm_apply]
    funext τ
    exact GroupScheme.GeneralLinear.diagonalMatrixUnits_val _
  refine ⟨(y, c), ?_⟩
  apply ((AlgebraInvolution.baseChange σ ℝ).mem_similitudes_iff (y, c)).mpr
  apply e.injective
  rw [map_mul, D.realMatrixEquiv_involution C, hy, e.commutes]
  funext τ
  change Matrix.diagonal (d τ) * signatureAdjoint n _ (Matrix.diagonal (d τ)) =
    algebraMap ℝ M (c : ℝ)
  rw [signatureAdjoint_diagonal, Matrix.diagonal_mul_diagonal]
  simp only [Complex.star_def, Complex.mul_conj, hd]
  rfl

private theorem diagonalPoint_multiplier (c : ℝˣ) (d : I → Fin n → ℂ)
    (hd : ∀ τ j, Complex.normSq (d τ j) = (c : ℝ)) :
    multiplier σ (diagonalPoint D C c d hd) = c := rfl

private theorem diagonalPoint_matrix (c : ℝˣ) (d : I → Fin n → ℂ)
    (hd : ∀ τ j, Complex.normSq (d τ j) = (c : ℝ)) (τ : I) :
    pointMatrices D C (diagonalPoint D C c d hd) τ = Matrix.diagonal (d τ) := by
  unfold pointMatrices diagonalPoint
  change (D.realMatrixEquiv C) ((D.realMatrixEquiv C).symm _) τ = _
  rw [AlgEquiv.apply_symm_apply]
  exact GroupScheme.GeneralLinear.diagonalMatrixUnits_val _

private theorem exists_diagonal_stablyConjugate {g : G} (hss : IsSemisimple D C g)
    (he : IsElliptic D C g) : ∃ (d : I → Fin n → ℂ)
      (hd : ∀ τ j, Complex.normSq (d τ j) = (multiplier σ g : ℝ)),
      IsStablyConjugate D g (diagonalPoint D C (multiplier σ g) d hd) := by
  choose U d hU using fun τ => exists_unit_mul_eq_diagonal_of_isSemisimple _ (hss τ)
  have hd : ∀ τ j, Complex.normSq (d τ j) = (multiplier σ g : ℝ) := by
    intro τ j
    apply he τ
    rw [charpoly_roots_eq_of_mul_eq_diagonal _ (U τ) _ (hU τ)]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ j)
  refine ⟨d, hd, ?_⟩
  apply IsConj.symm
  refine isStablyConjugate_of_matrices D C rfl (fun τ => ⟨U τ, ?_⟩)
  simpa only [diagonalPoint_matrix] using (hU τ).symm

private abbrev diagonalParameters (c : ℝˣ) : Set (I → Fin n → ℂ) :=
  {d | ∀ τ j, Complex.normSq (d τ j) = (c : ℝ)}

omit [NumberField E] [IsTotallyReal E] in
private theorem isCompact_diagonalParameters (c : ℝˣ) :
    IsCompact (diagonalParameters (E := E) (n := n) c) := by
  have hs : IsCompact {z : ℂ | Complex.normSq z = (c : ℝ)} := by
    have hcont : Continuous Complex.normSq := by
      change Continuous (fun z : ℂ => Complex.normSq z)
      simp only [Complex.normSq_eq_norm_sq]
      exact continuous_norm.pow 2
    refine (isCompact_closedBall (0 : ℂ) (Real.sqrt (c : ℝ))).of_isClosed_subset
      (isClosed_eq hcont continuous_const) ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, ← hz, Complex.normSq_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  have h := isCompact_univ_pi (fun _ : I => isCompact_univ_pi (fun _ : Fin n => hs))
  convert h using 1
  ext d
  simp [diagonalParameters, Set.mem_pi]

private theorem pointMatrices_diagonalPoint_inv (c : ℝˣ) (d : I → Fin n → ℂ)
    (hd : d ∈ diagonalParameters c) (τ : I) :
    pointMatrices D C (diagonalPoint D C c d hd)⁻¹ τ =
      Matrix.diagonal (fun j => (d τ j)⁻¹) := by
  unfold pointMatrices diagonalPoint
  change (D.realMatrixEquiv C) ((D.realMatrixEquiv C).symm _) τ = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

private theorem continuous_diagonalPoint (c : ℝˣ) :
    Continuous (fun d : diagonalParameters (E := E) (n := n) c =>
      diagonalPoint D C c d.val d.property) := by
  let e : G → (V × ℝ) × (V × ℝ)ᵐᵒᵖ := Units.embedProduct _ ∘ realPointMatrixUnit D C
  have he := Units.isClosedEmbedding_embedProduct.isInducing.comp
    (isClosedEmbedding_realPointMatrixUnit D C).isInducing
  apply he.continuous_iff.mpr
  change Continuous (fun d : diagonalParameters (E := E) (n := n) c =>
    e (diagonalPoint D C c d.val d.property))
  have hval (d : diagonalParameters (E := E) (n := n) c) :
      e (diagonalPoint D C c d.val d.property) =
        ((fun τ => Matrix.diagonal (d.val τ), (c : ℝ)),
          MulOpposite.op (fun τ => Matrix.diagonal (fun j => (d.val τ j)⁻¹),
            ((c⁻¹ : ℝˣ) : ℝ))) := by
    change ((realPointMatrixUnit D C _ : V × ℝ),
      MulOpposite.op ((realPointMatrixUnit D C _)⁻¹ : (V × ℝ)ˣ).val) = _
    rw [← map_inv, realPointMatrixUnit_val, realPointMatrixUnit_val, map_inv]
    rw [diagonalPoint_multiplier, funext (diagonalPoint_matrix D C c d.val d.property),
      funext (pointMatrices_diagonalPoint_inv D C c d.val d.property)]
  simp only [hval]
  have hcoord (τ : I) (j : Fin n) :
      Continuous (fun d : diagonalParameters (E := E) (n := n) c => d.val τ j) :=
    (continuous_apply j).comp ((continuous_apply τ).comp continuous_subtype_val)
  have hInv (τ : I) (j : Fin n) :
      Continuous (fun d : diagonalParameters (E := E) (n := n) c => (d.val τ j)⁻¹) :=
    (hcoord τ j).inv₀ fun d h => c.ne_zero (by rw [← d.property τ j, h, map_zero])
  exact ((continuous_pi fun τ => (continuous_pi (hcoord τ)).matrix_diagonal).prodMk
    continuous_const).prodMk (MulOpposite.continuous_op.comp
      ((continuous_pi fun τ => (continuous_pi (hInv τ)).matrix_diagonal).prodMk
        continuous_const))

private theorem charpoly_roots_diagonal (a : Fin n → ℂ) :
    (Matrix.diagonal a).charpoly.roots = (List.ofFn a : Multiset ℂ) := by
  rw [Matrix.charpoly_diagonal,
    ← Polynomial.roots_multiset_prod_X_sub_C (List.ofFn a : Multiset ℂ),
    Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
  rfl

private theorem isStablyConjugate_diagonalPoint_of_charpoly_eq (c : ℝˣ)
    {a b : I → Fin n → ℂ} (ha : a ∈ diagonalParameters c) (hb : b ∈ diagonalParameters c)
    (h : ∀ τ, (Matrix.diagonal (a τ)).charpoly = (Matrix.diagonal (b τ)).charpoly) :
    IsStablyConjugate D (diagonalPoint D C c a ha) (diagonalPoint D C c b hb) := by
  refine isStablyConjugate_of_matrices D C rfl ?_
  intro τ
  have hr := congrArg Polynomial.roots (h τ)
  rw [charpoly_roots_diagonal, charpoly_roots_diagonal] at hr
  obtain ⟨p, hp⟩ := Langlands.Combinatorics.exists_equiv_of_ofFn_multiset_eq _ _ hr
  let U : Mˣ := (Matrix.permMatrixHom (n := Fin n) (R := ℂ)).toHomUnits p
  refine ⟨U, ?_⟩
  rw [diagonalPoint_matrix, diagonalPoint_matrix]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  change Equiv.Perm.permMatrix ℂ p.symm i j * a τ j =
    b τ i * Equiv.Perm.permMatrix ℂ p.symm i j
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]
  split
  · rename_i hij
    rw [one_mul, mul_one, hp, ← hij, Equiv.apply_symm_apply]
  · rw [zero_mul, mul_zero]

private theorem charpoly_eq_of_tendsto {g h : G} {x y : ℕ → G}
    (hx : Tendsto x atTop (𝓝 g)) (hy : Tendsto y atTop (𝓝 h))
    (hxy : ∀ k, IsStablyConjugate D (x k) (y k)) (τ : I) :
    (pointMatrices D C g τ).charpoly = (pointMatrices D C h τ).charpoly := by
  apply Polynomial.funext
  intro z
  have hcont : Continuous fun γ : G => (pointMatrices D C γ τ).charpoly.eval z := by
    simp only [Matrix.eval_charpoly]
    exact (continuous_const.sub ((continuous_apply τ).comp
      (continuous_pointMatrices D C))).matrix_det
  apply tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hx)
  refine (hcont.continuousAt.tendsto.comp hy).congr fun k => ?_
  exact congrArg (Polynomial.eval z) (charpoly_eq_of_isStablyConjugate D C (hxy k) τ).symm

private theorem charpoly_normalized_eq_of_isStablyConjugate {g h : G}
    (hs : IsStablyConjugate D g h) (τ : I) :
    (pointMatrices D C (normalized σ g).val τ).charpoly =
      (pointMatrices D C (normalized σ h).val τ).charpoly := by
  obtain ⟨U, hU⟩ := isConj_iff.mp (isConj_pointMatrixUnitAt_of_isStablyConjugate D C hs τ)
  have he := (mul_inv_eq_iff_eq_mul.mp hU).symm
  have hm := congrArg (fun x : Mˣ => (x : M)) he
  simp only [Units.val_mul, pointMatrixUnitAt_val] at hm
  rw [pointMatrices_normalized, pointMatrices_normalized]
  have hscale : scale σ g = scale σ h := by
    apply Units.ext
    change Real.sqrt |(multiplier σ g : ℝ)| = Real.sqrt |(multiplier σ h : ℝ)|
    rw [multiplier_eq_of_isStablyConjugate D hs]
  rw [hscale]
  symm
  apply Matrix.charpoly_eq_of_mul_eq_mul (Matrix.isUnits_det_units U).ne_zero
  rw [smul_mul_assoc, mul_smul_comm, hm]

variable [Module.Finite ℚ A]

private def reanchor {μ : Measure G₁} {g h : G} (hs : IsStablyConjugate D g h)
    (M₀ : StableClassMeasures D C μ g) : StableClassMeasures D C μ h where
  densityScale := M₀.densityScale
  densityScale_pos := M₀.densityScale_pos
  size := M₀.size
  representatives := M₀.representatives
  semisimple := M₀.semisimple
  inStableClass i := hs.symm.trans (M₀.inStableClass i)
  distinct := M₀.distinct
  exhaustive δ hδ := M₀.exhaustive δ (hs.trans hδ)
  orbital := M₀.orbital
  compactForm e :=
    let K := M₀.compactForm ((isElliptic_iff_of_isStablyConjugate D C hs).mpr e)
    { point := K.point
      spectrum := fun τ => (K.spectrum τ).trans
        (charpoly_normalized_eq_of_isStablyConjugate D C hs τ)
      measure := K.measure
      haar := K.haar
      normalizedDensity := K.normalizedDensity
      volume_pos := K.volume_pos }

omit [Module.Finite ℚ A]

/-- The Harris elliptic limit formula restricted to point matrices that are
diagonal in the chosen signature charts, including the matrices of the limit point. -/
def HarrisShelstadDiagonalEllipticLimitStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ f : TestFunction σ χ, HasRegularNonEllipticVanishing D C μ f.toFun →
  ∀ γ₀ : G, IsSemisimple D C γ₀ →
  ∀ (e₀ : IsElliptic D C γ₀) (M₀ : StableClassMeasures D C μ γ₀) (γ : ℕ → G),
    (∀ k, IsRegularSemisimple D C (γ k)) →
  ∀ (hell : ∀ k, IsElliptic D C (γ k)) (packages : ∀ k, StableClassMeasures D C μ (γ k)),
    (∀ k, multiplier σ (γ k) = multiplier σ γ₀) → Tendsto γ atTop (𝓝 γ₀) →
    (∀ τ : I, ∃ a : Fin n → ℂ, pointMatrices D C γ₀ τ = Matrix.diagonal a) →
    (∀ k (τ : I), ∃ a : Fin n → ℂ, pointMatrices D C (γ k) τ = Matrix.diagonal a) →
    Tendsto (fun k => ((((packages k).compactForm (hell k)).measure Set.univ).toReal : ℂ) *
        stableOrbitalIntegral D C (packages k) f.toFun) atTop
      (𝓝 (compactFormSign D C γ₀ * (((M₀.compactForm e₀).measure Set.univ).toReal : ℂ) *
        stableOrbitalIntegral D C M₀ f.toFun))

/-- Convergence in the diagonal charts implies the unrestricted Harris elliptic
limit, by passing to a further subsequence of stably conjugate diagonal points. -/
theorem harrisShelstadEllipticLimit_of_diagonal
    (limitDiagonal : HarrisShelstadDiagonalEllipticLimitStatement D C) :
    HarrisShelstadEllipticLimitStatement D C := by
  let : Module.Finite ℚ A := D.finite_rat
  intro χ μ hμ f hvan γ₀ hss e₀ M₀ γ hreg hell packages hν hγ
  apply tendsto_of_subseq_tendsto
  intro ns hns
  let c := multiplier σ γ₀
  have hex (k : ℕ) : ∃ d : diagonalParameters (E := E) (n := n) c,
      IsStablyConjugate D (γ (ns k)) (diagonalPoint D C c d.val d.property) := by
    have hc : multiplier σ (γ (ns k)) = c := hν (ns k)
    rw [← hc]
    obtain ⟨d, hd, hs⟩ := exists_diagonal_stablyConjugate D C
      (IsRegularSemisimple.isSemisimple D C (hreg (ns k))) (hell (ns k))
    exact ⟨⟨d, hd⟩, hs⟩
  choose d hd using hex
  obtain ⟨a, ha, ms, hms, ht⟩ := (isCompact_diagonalParameters (E := E) (n := n) c).tendsto_subseq
    (x := fun k => (d k).val) fun k => (d k).property
  let δ₀ := diagonalPoint D C c a ha
  let δ (k : ℕ) := diagonalPoint D C c (d (ms k)).val (d (ms k)).property
  have hδ : Tendsto δ atTop (𝓝 δ₀) :=
    ((continuous_diagonalPoint D C c).tendsto ⟨a, ha⟩).comp (tendsto_subtype_rng.mpr ht)
  have hγ' : Tendsto (fun k => γ (ns (ms k))) atTop (𝓝 γ₀) :=
    (hγ.comp hns).comp hms.tendsto_atTop
  have hchar := charpoly_eq_of_tendsto D C hγ' hδ (fun k => hd (ms k))
  obtain ⟨b, hb, hs₀⟩ := exists_diagonal_stablyConjugate D C hss e₀
  have hdiag (τ : I) : (Matrix.diagonal (b τ)).charpoly = (Matrix.diagonal (a τ)).charpoly := by
    rw [← diagonalPoint_matrix D C c b hb, ← diagonalPoint_matrix D C c a ha]
    exact (charpoly_eq_of_isStablyConjugate D C hs₀ τ).symm.trans (hchar τ)
  have hs : IsStablyConjugate D γ₀ δ₀ :=
    hs₀.trans (isStablyConjugate_diagonalPoint_of_charpoly_eq D C c hb ha hdiag)
  have hss' : IsSemisimple D C δ₀ := isSemisimple_of_isStablyConjugate D C hs hss
  have hreg' (k : ℕ) : IsRegularSemisimple D C (δ k) := by
    intro τ
    exact charpoly_eq_of_isStablyConjugate D C (hd (ms k)) τ ▸ hreg (ns (ms k)) τ
  have e₀' : IsElliptic D C δ₀ := (isElliptic_iff_of_isStablyConjugate D C hs).mp e₀
  have hell' (k : ℕ) : IsElliptic D C (δ k) :=
    (isElliptic_iff_of_isStablyConjugate D C (hd (ms k))).mp (hell (ns (ms k)))
  have hlim := limitDiagonal χ μ hμ f hvan δ₀ hss' e₀' (reanchor D C hs M₀) δ hreg'
    hell' (fun k => reanchor D C (hd (ms k)) (packages (ns (ms k)))) (fun _ => rfl) hδ
    (fun τ => ⟨a τ, diagonalPoint_matrix D C c a ha τ⟩)
    (fun k τ => ⟨(d (ms k)).val τ,
      diagonalPoint_matrix D C c (d (ms k)).val (d (ms k)).property τ⟩)
  rw [← compactFormSign_eq_of_isStablyConjugate D C hs] at hlim
  exact ⟨ms, hlim⟩

end Langlands.Shimura.KottwitzReal
