import Langlands.Algebra.CentralSimple.LandherrDeterminantCriterion
import Langlands.Algebra.CentralSimple.LocalReducedNormSurjective
import Langlands.Algebra.CentralSimple.UnitaryRegularSplit
import Langlands.Global.SimilitudeNormMultiplier
import Langlands.GroupScheme.Examples.HermitianMatrixDeterminant

/-! # The norm-multiplier map at finite completions -/

noncomputable section

universe u

open NumberField IsDedekindDomain
open Langlands.Brauer Langlands.LocalField Langlands.Shimura
open Langlands.GroupScheme Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root
open scoped TensorProduct

namespace Langlands.CentralSimple.UnitaryPoints

variable {F E B : Type u} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] [CharZero F]
  [Ring B] [Algebra E B] [Algebra F B] [IsScalarTower F E B]
  [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]
  (σ : AlgebraInvolution F B)
  (hσ : ∀ e : E, σ (algebraMap E B e) = algebraMap E B (conjugation F E e))
  (K : Type u) [Field K] [Algebra F K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

section Split

variable [Algebra E K] [IsScalarTower F E K]

set_option maxHeartbeats 600000 in
omit [CharZero F] in
private theorem split_normMultiplier_surjective :
    Function.Surjective (normMultiplierMap σ hσ K) := by
  intro p
  let φ := IsScalarTower.toAlgHom F E K
  let φ' := φ.comp (conjugation F E).toAlgHom
  let π := HermitianMatrix.tensorProj F E φ
  let π' := HermitianMatrix.tensorProj F E φ'
  let P := Units.map π.toMonoidHom
  let P' := Units.map π'.toMonoidHom
  let A : CSA.{u, u} E := { toAlgCat := AlgCat.of E B }
  let Aₖ := Brauer.baseChange K A
  let a := P p.val.1
  let lift := localReducedNormLift K Aₖ a
  let v₀ : Aₖˣ := Units.map (Algebra.TensorProduct.lid K Aₖ).toMonoidHom lift
  let v : (K ⊗[E] B)ˣ := v₀
  have hv : reducedNorm E B K (v : K ⊗[E] B) = (a : K) := by
    have hv₀ := reducedNorm_baseChange A K (v₀ : Aₖ)
    have hv₁ : (1 : K) ⊗ₜ[K] (v₀ : Aₖ) = (lift : K ⊗[K] Aₖ) :=
      (Algebra.TensorProduct.lid K Aₖ).symm_apply_apply _
    exact hv₀.symm.trans ((congrArg (reducedNorm K Aₖ K) hv₁).trans
      (congrArg Units.val (localReducedNormLift_spec K Aₖ a)))
  let τ := asFirstKind σ
  let q := tensorQuotient F E B K
  let c := p.val.2
  let C := algebraMap K (K ⊗[E] B) (c : K)
  obtain ⟨y, hy₁, hy₂⟩ := split_surjective K τ hσ (v : K ⊗[E] B) ((↑v⁻¹ : K ⊗[E] B) * C)
  change q y = _ at hy₁
  change q (τ.baseChange K y) = _ at hy₂
  have hprod₁ : (v : K ⊗[E] B) * ((↑v⁻¹ : K ⊗[E] B) * C) = C := by
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have hprod₂ : (↑v⁻¹ : K ⊗[E] B) * C * (v : K ⊗[E] B) = C := by
    rw [mul_assoc, Algebra.commutes (c : K) (v : K ⊗[E] B), ← mul_assoc,
      Units.inv_mul, one_mul]
  let c₀ := AlgebraInvolution.scalarUnits (A := K ⊗[F] B) c
  have hcq : q (c₀ : K ⊗[F] B) = C := q.commutes _
  have hτc : τ.baseChange K (c₀ : K ⊗[F] B) = (c₀ : K ⊗[F] B) :=
    (σ.baseChange K).apply_algebraMap _
  have hy : y * τ.baseChange K y = (c₀ : K ⊗[F] B) := by
    apply split_injective K τ hσ
    · change q _ = q _
      rw [map_mul, hy₁, hy₂, hprod₁, hcq]
    · rw [FirstKindInvolution.map_mul, FirstKindInvolution.apply_apply, hτc]
      change q _ = q _
      rw [map_mul, hy₁, hy₂, hprod₁, hcq]
  have hy' : τ.baseChange K y * y = (c₀ : K ⊗[F] B) := by
    apply split_injective K τ hσ
    · change q _ = q _
      rw [map_mul, hy₁, hy₂, hprod₂, hcq]
    · rw [FirstKindInvolution.map_mul, FirstKindInvolution.apply_apply, hτc]
      change q _ = q _
      rw [map_mul, hy₁, hy₂, hprod₂, hcq]
  let x : (K ⊗[F] B)ˣ :=
    ⟨y, τ.baseChange K y * (↑c₀⁻¹ : K ⊗[F] B),
      by rw [← mul_assoc, hy, Units.mul_inv],
      by
        have hcomm : (↑c₀⁻¹ : K ⊗[F] B) * y = y * (↑c₀⁻¹ : K ⊗[F] B) :=
          Algebra.commutes (↑c⁻¹ : K) y
        rw [mul_assoc, hcomm, ← mul_assoc, hy', Units.mul_inv]⟩
  let g : (σ.baseChange K).similitudes :=
    ⟨(x, c), ((σ.baseChange K).mem_similitudes_iff _).mpr hy⟩
  have hn : P (relativeNorm F E B K x) = P p.val.1 := by
    apply Units.ext
    change π (relativeNorm F E B K x : E ⊗[F] K) = (a : K)
    rw [tensorProj_relativeNorm_eq_reducedNorm]
    change reducedNorm E B K (q y) = _
    exact hy₁ ▸ hv
  have hconj (z : (E ⊗[F] K)ˣ) : P (conjugateCoefficientUnit F E K z) = P' z := by
    apply Units.ext
    change π (Landherr.centerConj F E K (z : E ⊗[F] K)) = π' (z : E ⊗[F] K)
    generalize (z : E ⊗[F] K) = w
    induction w using TensorProduct.inductionOn with
    | tmul e k =>
      simp [π, π', φ', Landherr.centerConj, HermitianMatrix.tensorProj_tmul]
    | add z w hz hw => simp only [map_add, hz, hw]
  have hbalance (t : normMultiplierTarget F E K (reducedDegree E B)) :
      P t.val.1 * P' t.val.1 = P (scalarCoefficientUnit F E K t.val.2 ^ reducedDegree E B) := by
    have ht := (mem_normMultiplierTarget F E K (reducedDegree E B) t.val).mp t.property
    simpa only [map_mul, hconj] using congrArg P ht
  have hn' : P' (relativeNorm F E B K x) = P' p.val.1 := by
    have h := hbalance (normMultiplierMap σ hσ K g)
    change P (relativeNorm F E B K x) * P' (relativeNorm F E B K x) =
      P (scalarCoefficientUnit F E K c ^ reducedDegree E B) at h
    rw [hn] at h
    exact mul_left_cancel (h.trans (hbalance p).symm)
  refine ⟨g, Subtype.ext (Prod.ext ?_ rfl)⟩
  apply Units.ext
  exact HermitianMatrix.tensorProj_injective₂ F E φ _ _
    (congrArg Units.val hn) (congrArg Units.val hn')

end Split

section Nonsplit

open Landherr

variable [Fact (¬ IsSquare (algebraMap F K (skewSq F E)))]

attribute [local instance] nonsplitAlgebra nonsplit_isScalarTower nonsplit_smulCommClass

local notation "L" => nonsplitField F E K
local notation "d" => reducedDegree E B
local notation "M" => Matrix (Fin d) (Fin d) L

set_option maxHeartbeats 600000 in
include hσ in
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem nonsplit_unitary_reducedNorm_lift (hS : UnitaryInvolutionSplitting K)
    (z : (E ⊗[F] K)ˣ) (hz : z * conjugateCoefficientUnit F E K z = 1) :
    ∃ x : (K ⊗[F] B)ˣ, x * (σ.baseChange K).units x = 1 ∧ relativeNorm F E B K x = z := by
  let τ := asFirstKind σ
  obtain ⟨e, H, hH, he⟩ := exists_nonsplit_chart F E B K τ hσ hS
  let ψ : K ⊗[F] B ≃+* M := (nonsplitEquiv F E B K).toRingEquiv.trans e.toRingEquiv
  have hψ (x : K ⊗[F] B) : ψ x = e (nonsplitEquiv F E B K x) := rfl
  let η := nonsplitCenterEquiv F E K
  let a := Units.map η.toMonoidHom z
  have := nonsplit_isQuadratic F E K
  have := nonsplit_isSeparable F E K
  let c := fieldInvolution K L
  have hc (b : L) : c.bar b = nonsplitConjHom F E K b := by
    change conjugation K L b = nonsplitConj F E K b
    rw [conjugation_unique K L (nonsplitConj F E K) (nonsplitConj_ne_one F E K)]
  have ha : c.bar (a : L) * (a : L) = 1 := by
    have hz₀ : (z : E ⊗[F] K) * Landherr.centerConj F E K z = 1 := congrArg Units.val hz
    rw [hc, nonsplitConjHom_apply]
    change star (η z) * η z = 1
    rw [mul_comm (star (η z)), ← nonsplitCenterEquiv_centerConj, ← map_mul, hz₀, map_one]
  have hadj (X : M) : HermitianMatrix.adjoint c X = Landherr.ct (nonsplitConjHom F E K) X :=
    Matrix.ext fun i j => hc (X j i)
  let Q : HermitianMatrix.Form c (Fin d) := ⟨H, (hadj _).trans hH⟩
  obtain ⟨g, hg, hgdet⟩ :=
    HermitianMatrix.exists_unitary_det_eq (F := K) (E := L) (reducedDegree_pos E B) Q a ha
  let x : (K ⊗[F] B)ˣ := Units.map ψ.symm.toMonoidHom g
  have hx : ψ (x : K ⊗[F] B) = (g : M) := ψ.apply_symm_apply _
  have hx₀ : (σ.baseChange K).units x * x = 1 := by
    apply Units.ext
    apply ψ.injective
    change ψ (τ.baseChange K (x : K ⊗[F] B) * x) = ψ 1
    have hτψ (w : K ⊗[F] B) :
        ψ (τ.baseChange K w) = (↑H⁻¹ : M) * Landherr.ct (nonsplitConjHom F E K) (ψ w) * (H : M) := by
      rw [hψ, hψ, ← nonsplitInvolution_equiv, he]
    change HermitianMatrix.adjoint c (g : M) * (H : M) * (g : M) = (H : M) at hg
    rw [hadj] at hg
    rw [map_mul, hτψ, hx, mul_assoc (↑H⁻¹ : M), mul_assoc (↑H⁻¹ : M), hg,
      Units.inv_mul, map_one]
  refine ⟨x, ?_, ?_⟩
  · rw [eq_inv_of_mul_eq_one_left hx₀, mul_inv_cancel]
  · apply Units.ext
    apply η.injective
    change nonsplitCenterEquiv F E K (relNorm F E B K x) = (a : L)
    have hdet : nonsplitCenterEquiv F E K (relNorm F E B K x) = (ψ x).det := by
      rw [nonsplitCenterEquiv_relNorm, reducedNorm_eq_chart_det E B e, hψ]
    exact hdet.trans ((congrArg Matrix.det hx).trans (congrArg Units.val hgdet))

private theorem nonsplit_normMultiplier_surjective (hS : UnitaryInvolutionSplitting K) :
    Function.Surjective (normMultiplierMap σ hσ K) := by
  intro p
  let c := p.val.2
  let c₀ := AlgebraInvolution.scalarUnits (A := K ⊗[F] B) c
  let z := p.val.1
  have hp : z * conjugateCoefficientUnit F E K z =
      scalarCoefficientUnit F E K c ^ reducedDegree E B :=
    (mem_normMultiplierTarget F E K (reducedDegree E B) p.val).mp p.property
  have hnorm : ∃ w : E ⊗[F] K, relNorm F E B K c₀ = w * Landherr.centerConj F E K w := by
    refine ⟨z, ?_⟩
    change (relativeNorm F E B K c₀ : E ⊗[F] K) = _
    rw [relativeNorm_scalar]
    exact (congrArg Units.val hp).symm
  let τ := asFirstKind σ
  have hc₀ : τ.baseChange K (c₀ : K ⊗[F] B) = (c₀ : K ⊗[F] B) :=
    (σ.baseChange K).apply_algebraMap _
  obtain ⟨x, hx⟩ := exists_mul_involution_of_local_norm F E B τ hσ K hS c₀ hc₀ hnorm
  have hmul : x * (σ.baseChange K).units x = c₀ := Units.ext hx.symm
  let r := relativeNorm F E B K x
  have hr : r * conjugateCoefficientUnit F E K r =
      scalarCoefficientUnit F E K c ^ reducedDegree E B := by
    rw [← relativeNorm_involution σ hσ, ← map_mul, hmul, relativeNorm_scalar]
  have hquot : (z / r) * conjugateCoefficientUnit F E K (z / r) = 1 := by
    rw [map_div, div_mul_div_comm, hp, hr, div_self']
  obtain ⟨y, hy, hyn⟩ := nonsplit_unitary_reducedNorm_lift σ hσ K hS (z / r) hquot
  have hxy : (x * y) * (σ.baseChange K).units (x * y) = c₀ := by
    rw [AlgebraInvolution.units_mul, mul_assoc x, ← mul_assoc y, hy, one_mul, hmul]
  let g : (σ.baseChange K).similitudes :=
    ⟨(x * y, c), ((σ.baseChange K).mem_similitudes_iff_units _).mpr hxy⟩
  refine ⟨g, Subtype.ext (Prod.ext ?_ rfl)⟩
  change relativeNorm F E B K (x * y) = z
  rw [map_mul, hyn]
  exact mul_comm r (z / r) ▸ (div_mul_cancel z r)

end Nonsplit

/-- Every target pair over a finite completion has a similitude lift. -/
theorem finiteCompletion_normMultiplier_surjective [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    Function.Surjective (normMultiplierMap σ hσ (v.adicCompletion F)) := by
  let K := v.adicCompletion F
  let := Global.FiniteCompletion.valuativeRel v
  let := Global.FiniteCompletion.isNonarchimedeanLocalField v
  by_cases h : IsSquare (algebraMap F K (Landherr.skewSq F E))
  · obtain ⟨s, hs⟩ := h
    let f := Landherr.liftSkew F E s hs.symm
    let : Algebra E K := f.toRingHom.toAlgebra
    let : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
    exact split_normMultiplier_surjective σ hσ K
  · let : Fact (¬ IsSquare (algebraMap F K (Landherr.skewSq F E))) := ⟨h⟩
    exact nonsplit_normMultiplier_surjective σ hσ K (Landherr.finiteCompletion_unitaryInvolutionSplitting v)

/-- A chosen similitude with a prescribed reduced norm and multiplier at a finite completion. -/
def finiteCompletionNormMultiplierLift [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (p : normMultiplierTarget F E (v.adicCompletion F) (reducedDegree E B)) :
    (σ.baseChange (v.adicCompletion F)).similitudes :=
  (finiteCompletion_normMultiplier_surjective σ hσ v p).choose

@[simp] theorem finiteCompletionNormMultiplierLift_spec [NumberField F]
    (v : HeightOneSpectrum (𝓞 F))
    (p : normMultiplierTarget F E (v.adicCompletion F) (reducedDegree E B)) :
    normMultiplierMap σ hσ (v.adicCompletion F) (finiteCompletionNormMultiplierLift σ hσ v p) = p :=
  (finiteCompletion_normMultiplier_surjective σ hσ v p).choose_spec

end Langlands.CentralSimple.UnitaryPoints
