import Langlands.Shimura.Unitary.KottwitzProductFibres
import Langlands.Shimura.Unitary.KottwitzSplitChartSatakeWeights
import Langlands.Shimura.Unitary.KottwitzSplitChartExtensionLevel

/-! # Evaluation of the Satake pushforward on extension points -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option linter.unusedSectionVars false

open NumberField IsDedekindDomain
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension
universe u v w uU
namespace Langlands.Shimura.KottwitzLocal.UnramifiedExtensionDatum
open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
variable {l : ℕ} (X : UnramifiedExtensionDatum.{u,v,w,uU} c θ l)
private local instance (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier
local notation "e" => X.extension.embedding.restrictScalars ℚ
local notation "C" => X.geometric
local notation "M" => pointMatrices C (e)

/-- The coefficient pushforward after cancelling the matching powers of the residue size. -/
theorem SphericalBaseChange.exponent_pushforward (B : X.SphericalBaseChange hΦ)
    (f : LevelHecke.LevelHeckeAlgebra ℚ X.extensionSubgroup) :
    (B.hom f).val.mapDomain B.baseIwasawa.exponent =
      f.val.mapDomain (normCochar n (frobeniusCMPerm hΦ θ) l ∘ B.extensionIwasawa.exponent) := by
  classical
  let r := l
  let N := normCochar n (frobeniusCMPerm hΦ θ) r
  let z : ℂ := Real.sqrt (p : ℝ)
  let W (a : Cocharacter E n) := z ^ (-twoRhoPairing a)
  let F₁ := (B.hom f).val
  let F₂ := f.val
  change F₁.mapDomain _ = F₂.mapDomain _
  have hz : z ≠ 0 := by
    change (↑(Real.sqrt (p : ℝ)) : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by exact_mod_cast (Fact.out : p.Prime).pos))
  have hw (a : Cocharacter E n) : z ^ (-((r : ℤ) * twoRhoPairing a)) = W (N a) := by
    change z ^ (-((r : ℤ) * twoRhoPairing a)) =
      z ^ (-twoRhoPairing (normCochar n (frobeniusCMPerm hΦ θ) r a))
    rw [twoRhoPairing_normCochar]
  have h := B.satake_eq f
  change (F₁.sum fun q b =>
      Finsupp.single (B.baseIwasawa.exponent q)
        ((b : ℂ) * z ^ (-(↑(1 : ℕ) : ℤ) * twoRhoPairing (B.baseIwasawa.exponent q)))) =
    (F₂.sum fun q b =>
      Finsupp.single (B.extensionIwasawa.exponent q)
        ((b : ℂ) * z ^ (-(r : ℤ) * twoRhoPairing (B.extensionIwasawa.exponent q)))).mapDomain N at h
  simp only [Finsupp.sum, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single,
    Nat.cast_one, neg_mul, one_mul] at h
  change (F₁.sum fun q z =>
      Finsupp.single (B.baseIwasawa.exponent q) ((z : ℂ) * W (B.baseIwasawa.exponent q))) =
    F₂.sum (fun q b => Finsupp.single (N (B.extensionIwasawa.exponent q))
      ((b : ℂ) * z ^ (-((r : ℤ) * twoRhoPairing (B.extensionIwasawa.exponent q))))) at h
  simp only [hw] at h
  apply Finsupp.ext
  intro a
  have ha := DFunLike.congr_fun h a
  have h₁ := grouped_coefficients_apply F₁ B.baseIwasawa.exponent W a
  have h₂ := grouped_coefficients_apply F₂ (N ∘ B.extensionIwasawa.exponent) W a
  exact_mod_cast mul_right_cancel₀ (zpow_ne_zero _ hz) (h₁.symm.trans (ha.trans h₂))

variable [NeZero n]

private theorem twist_coordinates (δ : X.ExtensionPoints) (i : K →+* ℂ) (a b : Fin n) :
    M δ (frobeniusPerm K p θ i) a b = geometricFrobenius p (M (X.twist δ) i a b) := by
  have hg := X.geometric.coordinates_galois (NeZero.pos n) (geometricFrobenius p)
    (AlgebraInvolution.changeCoefficients (e) ((X.twist δ).1.1 : X.extension.field.Carrier ⊗[ℚ] A)) i a b
  rw [GeometricChart.galoisCMEmbeddingPerm_frobenius] at hg
  let τ := X.extension.frobenius.toAlgHom.restrictScalars ℚ
  have he : (((geometricFrobenius p).toAlgHom.restrictScalars ℚ).comp (e)).comp τ = e := by
    ext x
    change geometricFrobenius p (X.extension.embedding (X.extension.frobenius x)) = X.extension.embedding x
    rw [X.extension.arithmetic, AlgEquiv.apply_symm_apply]
  have htw : ((X.twist δ).1.1 : X.extension.field.Carrier ⊗[ℚ] A) =
      AlgebraInvolution.changeCoefficients τ (δ.1.1 : X.extension.field.Carrier ⊗[ℚ] A) := rfl
  rw [htw, ← AlgHom.comp_apply, ← AlgebraInvolution.changeCoefficients_comp,
    ← AlgHom.comp_apply, ← AlgebraInvolution.changeCoefficients_comp, he] at hg
  exact hg

private theorem iterate_coordinates (r : ℕ) (δ : X.ExtensionPoints) (i : K →+* ℂ) (a b : Fin n) :
    M δ ((frobeniusPerm K p θ ^ r) i) a b =
      (geometricFrobenius p ^ r) (M (X.twist^[r] δ) i a b) := by
  induction r generalizing δ with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ' (frobeniusPerm K p θ), Equiv.Perm.mul_apply, twist_coordinates,
      ih, Function.iterate_succ_apply, pow_succ' (geometricFrobenius p), AlgEquiv.mul_apply]

theorem norm_coordinates {a : Cocharacter E n} {t : X.ExtensionPoints}
    (ht : IsCocharacterPoint hΦ C (e) a t) (i : K →+* ℂ) :
    M (X.norm t) i = Matrix.diagonal fun k => (p : PadicAlgCl p) ^
      labelledExponent hΦ (normCochar n (frobeniusCMPerm hΦ θ) l a) i k := by
  have htw (r : ℕ) : M (X.twist^[r] t) i = Matrix.diagonal fun k => (p : PadicAlgCl p) ^
      labelledExponent hΦ a ((frobeniusPerm K p θ ^ r) i) k := by
    ext j k
    apply (geometricFrobenius p ^ r).injective
    rw [← iterate_coordinates, cocharacterPoint_coordinates hΦ C (e) ht]
    simp [Matrix.diagonal_apply, apply_ite (geometricFrobenius p ^ r)]
  suffices ∀ m : ℕ, M (((List.range m).map fun r => X.twist^[r] t).prod) i =
      Matrix.diagonal fun k => (p : PadicAlgCl p) ^
        (∑ r ∈ Finset.range m, labelledExponent hΦ a ((frobeniusPerm K p θ ^ r) i) k) by
    simp_rw [labelledExponent_normCochar]
    exact this l
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      pointMatrices_mul, ih, htw, Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    rw [Finset.sum_range_succ, zpow_add₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)]

variable (hΦ) in
/-- Evaluate a weight at the point represented by the geometric diagonal, or zero off its image. -/
def cocharacterWeight (W : X.ExtensionPoints → ℂ) (a : Cocharacter E n) : ℂ :=
  Function.extend (M) W (fun _ => 0) (fun i => Matrix.diagonal fun k =>
    (p : PadicAlgCl p) ^ labelledExponent hΦ a i k)

theorem cocharacterWeight_norm (W : X.ExtensionPoints → ℂ) {a : Cocharacter E n} {t : X.ExtensionPoints}
    (ht : IsCocharacterPoint hΦ C (e) a t) :
    X.cocharacterWeight hΦ W (normCochar n (frobeniusCMPerm hΦ θ) l a) = W (X.norm t) := by
  unfold cocharacterWeight
  rw [← funext (X.norm_coordinates ht)]
  exact (pointMatrices_injective C (e) (NeZero.pos n)).extend_apply _ _ _

theorem cocharacterWeight_base (W : X.ExtensionPoints → ℂ) {a : Cocharacter E n}
    {t : LocalPoints σ (rationalPrimePlace p)}
    (ht : IsCocharacterPoint hΦ C (baseEmbedding p) a t) :
    X.cocharacterWeight hΦ W a = W (RelativeCM.extendPoint X.extension t) := by
  have hb : (e).comp X.extension.baseMap = baseEmbedding p :=
    AlgHom.ext fun s => X.extension.embedding.commutes (baseFieldEquiv p s)
  have hm : M (RelativeCM.extendPoint X.extension t) = pointMatrices C (baseEmbedding p) t := by
    change (C).coordinates (AlgebraInvolution.changeCoefficients (e)
      (AlgebraInvolution.changeCoefficients X.extension.baseMap (t.1.1 : BaseField p ⊗[ℚ] A))) = _
    rw [← AlgHom.comp_apply, ← AlgebraInvolution.changeCoefficients_comp, hb]
    rfl
  unfold cocharacterWeight
  rw [← funext (cocharacterPoint_coordinates hΦ C (baseEmbedding p) ht), ← hm]
  exact (pointMatrices_injective C (e) (NeZero.pos n)).extend_apply _ _ _

theorem SphericalBaseChange.sum_weight (B : X.SphericalBaseChange hΦ)
    (f : LevelHecke.LevelHeckeAlgebra ℚ X.extensionSubgroup) (W : Cocharacter E n → ℂ) :
    ((B.hom f).val.sum fun q z => (z : ℂ) * W (B.baseIwasawa.exponent q)) =
      f.val.sum fun q z => (z : ℂ) * W (normCochar n (frobeniusCMPerm hΦ θ) l
        (B.extensionIwasawa.exponent q)) := by
  rw [← sum_weighted_mapDomain, SphericalBaseChange.exponent_pushforward X B, sum_weighted_mapDomain]
  rfl

end Langlands.Shimura.KottwitzLocal.UnramifiedExtensionDatum
