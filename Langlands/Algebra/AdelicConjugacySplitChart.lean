import Langlands.Algebra.AdelicUnitConjugacyDescentProof
import Langlands.Algebra.ReducedNormComparison
import Langlands.Global.NumberFieldAdeleContinuousTensor
import Langlands.GroupScheme.Rational.NumberFieldWeilCocycleTransfer
import Langlands.Shimura.Unitary.Involution
import Langlands.TraceFormula.AdelicRegularConjugacy

/-! # Adelic conjugacy from a matrix chart -/

noncomputable section

open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.TraceFormula
open Langlands.ReducedNorm
open Langlands.Shimura
open scoped NumberField TensorProduct

namespace Langlands.CentralSimple

variable {F E A : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Ring A] [Algebra F A] {n : ℕ}

section Chart

/-- The chart over the splitting field, evaluated on adelic units of the original algebra. -/
def adelicSplittingMap (e : E ⊗[F] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) :
    Adeles F ⊗[F] A →+* Matrix (Fin n) (Fin n) (Adeles E) := by
  let : Algebra F (Adeles E) :=
    ((algebraMap E (Adeles E)).comp (algebraMap F E)).toAlgebra
  let : IsScalarTower F E (Adeles E) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (extendSplittingChart e (Adeles E)).toRingHom.comp
    (Algebra.TensorProduct.map (adeleInclusionAlgHom F E) (AlgHom.id F A)).toRingHom

theorem adelicSplittingMap_tmul (e : E ⊗[F] A ≃ₐ[E] Matrix (Fin n) (Fin n) E)
    (r : Adeles F) (a : A) :
    adelicSplittingMap e (r ⊗ₜ[F] a) =
      adeleInclusion (K := F) (L := E) r • (e (1 ⊗ₜ[F] a)).map (algebraMap E (Adeles E)) := by
  let : Algebra F (Adeles E) :=
    ((algebraMap E (Adeles E)).comp (algebraMap F E)).toAlgebra
  let : IsScalarTower F E (Adeles E) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  change extendSplittingChart e (Adeles E)
    (Algebra.TensorProduct.map (adeleInclusionAlgHom F E) (AlgHom.id F A) (r ⊗ₜ[F] a)) = _
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, extendSplittingChart_apply,
    splittingMap_tmul]
  rfl

private def adelicSplittingCoefficientEquiv :
    Adeles F ⊗[F] E ≃+* Adeles E :=
  (Algebra.TensorProduct.comm F (Adeles F) E).toRingEquiv.trans
    (numberFieldAdeleTensorEquiv F E).toRingEquiv

private def cancelAdeleBaseChange (S : Type) [CommRing S] [Algebra (Adeles F) S]
    [Algebra F S] [IsScalarTower F (Adeles F) S] :
    S ⊗[Adeles F] (Adeles F ⊗[F] A) ≃ₐ[Adeles F] S ⊗[F] A :=
  let c := TensorProduct.AlgebraTensorModule.cancelBaseChange F (Adeles F) (Adeles F) S A
  (AlgEquiv.ofLinearEquiv c.symm
    (by simp [c, Algebra.TensorProduct.one_def])
    (LinearMap.map_mul_of_map_mul_tmul (fun _ _ _ _ => by
      simp [c, Algebra.TensorProduct.tmul_mul_tmul]))).symm

private def adelicSplittingRingEquiv (e : E ⊗[F] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) :
    (Adeles F ⊗[F] E) ⊗[Adeles F] (Adeles F ⊗[F] A) ≃+*
      Matrix (Fin n) (Fin n) (Adeles E) := by
  let : Algebra F (Adeles E) :=
    ((algebraMap E (Adeles E)).comp (algebraMap F E)).toAlgebra
  let : IsScalarTower F E (Adeles E) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let t := (Algebra.TensorProduct.comm F (Adeles F) E).trans
    ((numberFieldAdeleTensorEquiv F E).restrictScalars F)
  exact (cancelAdeleBaseChange (F := F) (A := A) (Adeles F ⊗[F] E)).toRingEquiv.trans
    ((Algebra.TensorProduct.congr t (AlgEquiv.refl : A ≃ₐ[F] A)).toRingEquiv.trans
      (extendSplittingChart e (Adeles E)).toRingEquiv)

private theorem adelicSplittingRingEquiv_one_tmul
    (e : E ⊗[F] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) (x : Adeles F ⊗[F] A) :
    adelicSplittingRingEquiv e (1 ⊗ₜ[Adeles F] x) = adelicSplittingMap e x := by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
      have hc : cancelAdeleBaseChange (F := F) (A := A) (Adeles F ⊗[F] E)
          (1 ⊗ₜ[Adeles F] (r ⊗ₜ[F] a)) = (r ⊗ₜ[F] (1 : E)) ⊗ₜ[F] a := by
        change TensorProduct.AlgebraTensorModule.cancelBaseChange F (Adeles F) (Adeles F)
          (Adeles F ⊗[F] E) A (1 ⊗ₜ[Adeles F] (r ⊗ₜ[F] a)) = _
        rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
        rfl
      simp [adelicSplittingRingEquiv, hc, adelicSplittingMap_tmul]
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

variable [FiniteDimensional F A]

/-- Equality of matrix characteristic polynomials in a splitting chart gives adelic conjugacy
to a rational unit whose chart polynomial is separable. -/
theorem isConj_adelic_of_splittingCharpoly
    (e : E ⊗[F] A ≃ₐ[E] Matrix (Fin n) (Fin n) E)
    (a : Aˣ) (z : (Adeles F ⊗[F] A)ˣ)
    (hs : (e (1 ⊗ₜ[F] (a : A))).charpoly.Separable)
    (hp : (adelicSplittingMap e (z : Adeles F ⊗[F] A)).charpoly =
      ((e (1 ⊗ₜ[F] (a : A))).map (algebraMap E (Adeles E))).charpoly) :
    IsConj (extendUnit (Adeles F) a) z := by
  let S := Adeles F ⊗[F] E
  let A₀ := Adeles F ⊗[F] A
  let ar := Units.map e.toMonoidHom (extendUnit E a)
  let zr := Units.map (adelicSplittingMap e).toMonoidHom z
  have hr : zr ∈ {y : AdelicGL E n |
      y.val.charpoly = (AdelicGL.rational E n ar).val.charpoly} := hp
  rw [← adelicRationalConjugacyOrbit_eq_charpolyFiber E n ar hs] at hr
  obtain ⟨w, hw⟩ := hr
  let j := Units.mapEquiv (adelicSplittingRingEquiv e).toMulEquiv
  have hj (b : A₀ˣ) : j (extendUnit S b) = Units.map (adelicSplittingMap e).toMonoidHom b := by
    apply Units.ext
    exact adelicSplittingRingEquiv_one_tmul e b.val
  have ha : j (extendUnit S (extendUnit (Adeles F) a)) = AdelicGL.rational E n ar := by
    rw [hj]
    apply Units.ext
    change adelicSplittingMap e (1 ⊗ₜ[F] (a : A)) = _
    rw [adelicSplittingMap_tmul, map_one, one_smul]
    rfl
  obtain ⟨q⟩ : Nonempty (NumberField.InfinitePlace E) := inferInstance
  let π : Adeles E →+* q.Completion := (adeleProjection E (.inl q)).toRingHom
  let : Nontrivial (Adeles E) := π.domain_nontrivial
  let : Nontrivial S := (adelicSplittingCoefficientEquiv (F := F) (E := E)).toRingHom.domain_nontrivial
  let : Module.Free (Adeles F) S :=
    Module.Free.of_basis ((Module.finBasis F E).baseChange (Adeles F))
  let b := (Module.finBasis F A).baseChange (Adeles F)
  let : Module.Free (Adeles F) A₀ := Module.Free.of_basis b
  let : Module.Finite (Adeles F) A₀ := Module.Finite.of_basis b
  apply isConj_of_isConj_adelicExtendUnit (k := F) (S := S)
  refine isConj_iff.mpr ⟨(j.symm w)⁻¹, j.injective ?_⟩
  simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply, inv_inv, ha, hj] using hw

private def chartCompletionMap (p : Place E) :
    placeCompletion F (restrictPlace F E p) →+* placeCompletion E p :=
  match p with
  | .inl v => infiniteCompletionMap (algebraMap F E) v
  | .inr v => FiniteExtension.completionMap (v.under (𝓞 F)) v

private theorem chartCompletionMap_algebraMap (p : Place E) (x : F) :
    chartCompletionMap p (algebraMap F (placeCompletion F (restrictPlace F E p)) x) =
      algebraMap E (placeCompletion E p) (algebraMap F E x) := by
  cases p with
  | inl v => exact infiniteCompletionMap_coe (algebraMap F E) v x
  | inr v => exact FiniteExtension.completionMap_coe (v.under (𝓞 F)) v x

/-- Local unit conjugacy at every place of the centre gives adelic unit conjugacy
to a rational unit whose splitting-chart characteristic polynomial is separable. -/
theorem isConj_adelic_of_local_isConj
    (e : E ⊗[F] A ≃ₐ[E] Matrix (Fin n) (Fin n) E)
    (a : Aˣ) (z : (Adeles F ⊗[F] A)ˣ)
    (hs : (e (1 ⊗ₜ[F] (a : A))).charpoly.Separable)
    (hl : ∀ p : Place F, IsConj
      (Units.map (AlgebraInvolution.changeCoefficients (A := A) (adeleProjection F p)).toMonoidHom
        (extendUnit (Adeles F) a))
      (Units.map (AlgebraInvolution.changeCoefficients (A := A) (adeleProjection F p)).toMonoidHom z)) :
    IsConj (extendUnit (Adeles F) a) z := by
  apply isConj_adelic_of_splittingCharpoly e a z hs
  have ha : adelicSplittingMap e (extendUnit (Adeles F) a).val =
      (e (1 ⊗ₜ[F] (a : A))).map (algebraMap E (Adeles E)) := by
    change adelicSplittingMap e (1 ⊗ₜ[F] (a : A)) = _
    rw [adelicSplittingMap_tmul, map_one, one_smul]
  rw [← ha]
  have hpoly (p : Place E) :
      ((adelicSplittingMap e z.val).charpoly.map (adeleProjection E p).toRingHom) =
        ((adelicSplittingMap e (extendUnit (Adeles F) a).val).charpoly.map
          (adeleProjection E p).toRingHom) := by
    let R := placeCompletion E p
    let : Algebra F R := ((algebraMap E R).comp (algebraMap F E)).toAlgebra
    let : IsScalarTower F E R := IsScalarTower.of_algebraMap_eq' rfl
    let v := restrictPlace F E p
    let f : placeCompletion F v →ₐ[F] R :=
      { chartCompletionMap p with commutes' := chartCompletionMap_algebraMap p }
    let j := AlgebraInvolution.changeCoefficients (A := A) (adeleProjection F v)
    let φ := (extendSplittingChart e R).toAlgHom.restrictScalars F
    let ψ := φ.comp (AlgebraInvolution.changeCoefficients (A := A) f)
    have hproj (r : Adeles F) :
        adeleProjection E p (adeleInclusion r) = f (adeleProjection F v r) := by
      cases p <;> rfl
    have hchart (x : Adeles F ⊗[F] A) :
        (adelicSplittingMap e x).map (adeleProjection E p).toRingHom = ψ (j x) := by
      induction x using TensorProduct.inductionOn with
      | add x y hx hy =>
        rw [map_add, ← RingHom.mapMatrix_apply, map_add, RingHom.mapMatrix_apply,
          RingHom.mapMatrix_apply, hx, hy, map_add, map_add]
      | tmul r b =>
        simp only [adelicSplittingMap_tmul, ψ, φ, j, AlgHom.comp_apply,
          AlgHom.restrictScalars_apply, AlgebraInvolution.changeCoefficients_tmul]
        rw [Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_map]
        congr 1
        · exact hproj r
        · ext i j
          exact (adeleProjection E p).commutes _
    rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, hchart, hchart]
    obtain ⟨w, hw⟩ := isConj_iff.mp
      ((Units.map ψ.toMonoidHom).map_isConj (hl v))
    have hval :
        w.val * ψ (j (extendUnit (Adeles F) a).val) * w.val⁻¹ = ψ (j z.val) := by
      have h := congrArg Units.val hw
      simp only [Units.val_mul, Units.coe_map, Matrix.coe_units_inv] at h
      exact h
    rw [← hval, Matrix.charpoly_units_conj]
  ext i
  apply Prod.ext
  · funext p
    have h := congrArg (fun q => Polynomial.coeff q i) (hpoly (.inl p))
    rw [Polynomial.coeff_map, Polynomial.coeff_map] at h
    exact h
  · apply IsDedekindDomain.FiniteAdeleRing.ext
    intro p
    have h := congrArg (fun q => Polynomial.coeff q i) (hpoly (.inr p))
    rw [Polynomial.coeff_map, Polynomial.coeff_map] at h
    exact h

end Chart

end Langlands.CentralSimple
