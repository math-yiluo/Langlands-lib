import Langlands.Endoscopy.Parameter.GammaClass
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # Transport of L-orders under Weil automorphisms and changes of indices -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne CommonClosureSpectral
open Langlands.Endoscopy.LocalFactor Langlands.LocalFactor.WeilDeligne

universe u v
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F) {m n : ℕ}
  (c : weilSubgroup F E ≃* weilSubgroup F E)
  (hc : ∀ w, normCharacter F E (c w) = normCharacter F E w)

theorem pairL_conjugate (A : Pair.{u,v} F E) (Φ : GeometricFrobenius F E) :
    pairL F E (conjugatePair F E c hc A) Φ = pairL F E A Φ := by
  have hi : (inertia F E).comap c.toMonoidHom = inertia F E := by
    ext g
    change baseDegree F E (c g) = 1 ↔ baseDegree F E g = 1
    rw [degree_eq_of_normCharacter_eq F E (hc g)]
  have hr := Transport.eulerPolynomial_restrict c A (inertia F E) Φ.val
  simp only [hi] at hr
  have he : WeilDeligne.eulerPolynomial (conjugatePair F E c hc A) (inertia F E) Φ.val =
      WeilDeligne.eulerPolynomial A (inertia F E) Φ.val := by
    refine hr.trans ?_
    unfold WeilDeligne.eulerPolynomial
    have hΦ : c Φ.val * Φ.val⁻¹ ∈ inertia F E :=
      frobenius_coset F E Φ ⟨c Φ.val, (hc Φ.val).trans Φ.property⟩
    rw [kernelOperator_eq_of_coset A (inertia F E) hΦ]
  unfold WeilDeligne.eulerPolynomial at he
  funext s
  simp only [pairL, weilDeligneL, spectralL, spectralReciprocal, spectralDenominator, he]

variable (φ φ' : LRep nonarchimedean (weilSubgroup F E) n)

set_option maxHeartbeats 800000 in
/-- Precomposition in the Weil variable commutes with geometric specialization and duality. -/
def artinConjugateEquiv (h : ∀ w d, φ'.val (w,d) = φ.val (c w,d)) :
    WeilDeligneRepresentation.Equiv (artinFactorPair.{u,v} F E φ')
      (conjugatePair F E c hc (artinFactorPair.{u,v} F E φ)) where
  representationEquiv := Representation.Equiv.mk (LinearEquiv.refl ℂ _) (by
    intro w
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    have hw : (geometricNorm F E).norm (c w⁻¹) = (geometricNorm F E).norm w⁻¹ := by
      apply Complex.ofReal_injective
      rw [← geometricNorm_spec, ← geometricNorm_spec]
      exact congrArg Units.val (hc w⁻¹)
    have hd : (geometricNorm F E).diagonal (c w)⁻¹ = (geometricNorm F E).diagonal w⁻¹ := by
      rw [← map_inv]
      have he : (geometricNorm F E).half (c w⁻¹) = (geometricNorm F E).half w⁻¹ :=
        congrArg Real.sqrt hw
      apply Subtype.ext
      have hdg (g : weilSubgroup F E) : ((geometricNorm F E).diagonal g).val =
          !![((geometricNorm F E).half g : ℂ), 0; 0, ((geometricNorm F E).half g : ℂ)⁻¹] :=
        Matrix.SpecialLinearGroup.diag2_coe' (Complex.ofReal_ne_zero.mpr
          (Real.sqrt_pos.mpr ((geometricNorm F E).positive g)).ne')
      rw [hdg, hdg, he]
    change Module.Dual ℂ (parameterSpace.{max u v} n) at x
    change x (wdCoordinates.{max u v} n (φ'.val (w⁻¹,(geometricNorm F E).diagonal w⁻¹)).val y) =
      x (wdCoordinates.{max u v} n (φ.val ((c w)⁻¹,(geometricNorm F E).diagonal (c w)⁻¹)).val y)
    rw [h, hd, map_inv c])
  comm_monodromy := by
    have hm : deligneMonodromy φ' = deligneMonodromy φ := by
      have he (z : ℂ) : rootAction φ' z = rootAction φ z := by
        change (φ'.val (1,deligneRoot z)).val = (φ.val (1,deligneRoot z)).val
        rw [h, map_one]
      simp only [deligneMonodromy, he]
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    change Module.Dual ℂ (parameterSpace.{max u v} n) at x
    change -x (wdCoordinates.{max u v} n (deligneMonodromy φ') y) =
      -x (wdCoordinates.{max u v} n (deligneMonodromy φ) y)
    rw [hm]

include hc in
theorem artinOrder_conjugate (h : ∀ w d, φ'.val (w,d) = φ.val (c w,d)) :
    artinOrder.{u,v} F E φ' = artinOrder.{u,v} F E φ := by
  unfold artinOrder
  rw [pairL_eq_of_equiv F E (artinConjugateEquiv.{u,v} F E c hc φ φ' h), pairL_conjugate]

/-- Relabeling the standard basis preserves the order, including when the two
index sets have propositionally equal cardinalities. -/
theorem artinOrder_reindex (ψ : LRep nonarchimedean (weilSubgroup F E) m) (e : Fin m ≃ Fin n)
    (he : ∀ t i j, (ψ.val t).val i j = (φ.val t).val (e i) (e j)) :
    artinOrder.{u,v} F E ψ = artinOrder.{u,v} F E φ := by
  have h : m = n := Fin.equiv_iff_eq.mp ⟨e⟩
  subst m
  let g : ComplexGL n := Units.map Matrix.permMatrixHom (toUnits (e : Equiv.Perm (Fin n)))
  apply artinOrder_congr F E ψ φ g
  intro t
  apply Units.ext
  change e.symm.toPEquiv.toMatrix * (ψ.val t).val = (φ.val t).val * e.symm.toPEquiv.toMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp [he]

end Langlands.Endoscopy.Parameter
