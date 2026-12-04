import Langlands.Automorphic.CuspidalConjugateTranspose
import Langlands.Automorphic.CuspidalHilbertCoefficientComparison
import Langlands.Global.ArchimedeanDifferentialTransport
import Langlands.Global.ArchimedeanCompactGroupFiniteProof
import Langlands.Global.ArchimedeanSeparateJointFiniteProof

/-! # Smooth Hilbert coefficients under conjugate inverse transpose -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 250000

open NumberField Langlands.Global Langlands.Global.CMConjugation
open ArchimedeanGL Langlands.Automorphic.HilbertCoefficientComparison

namespace Langlands.Automorphic.CuspidalOperatorRealization

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

variable {n : ℕ} {V H : Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pull back the smooth Hilbert coefficients and transport their enveloping actions. -/
theorem twistedCoefficientLifts
    (U : InfiniteAdelicGL F n →* (H →L[ℂ] H)) (j : V →ₗ[ℂ] H)
    (κ : Representation ℂ (standardInfiniteCompact F n) V)
    (D : EnvelopingAlgebra F n → V → V)
    (hK : ∀ (k : standardInfiniteCompact F n) (v : V), U k.val (j v) = j (κ k v))
    (hfinite : ∀ v, Langlands.FiniteVectors.IsFiniteVector κ v)
    (hC : JointFiniteCoefficientLifts U id j D) :
    JointFiniteCoefficientLifts (U.comp (infiniteConjugateTranspose F n).toMonoidHom) id j
      (fun a v => D (envelopingConjugateTranspose F n a) v) := by
  intro w
  obtain ⟨C, hval, hD, hC⟩ := hC w
  let e := ArchimedeanGLTransport.smoothEquiv n (fieldConj F)
  let P := e.trans (smoothTranspose F n)
  let C' := P.toLinearMap.comp C
  have hval' (v : V) (g : InfiniteAdelicGL F n) :
      (C' v).val g = Inner.inner ℂ w (U (infiniteConjugateTranspose F n g) (j v)) :=
    hval v (infiniteConjugateTranspose F n g)
  refine ⟨C', hval', ?_, fun v => ?_⟩
  · intro a v
    change P (C (D (envelopingConjugateTranspose F n a) v)) = _
    rw [hD]
    change smoothTranspose F n (ArchimedeanGLTransport.smoothComap n (fieldConj F)
      (envelopingAction F n
        (ArchimedeanLieTransport.envelopingEquiv n (fieldConj F) (envelopingIota F n a)) (C v))) = _
    rw [ArchimedeanDifferentialTransport.smoothComap_envelopingAction, smoothTranspose_envelopingAction]
    rfl
  · apply separateJointFinite F n
    · apply (isCenterFinite_smoothTranspose_iff F n _).2
      apply (ArchimedeanDifferentialTransport.isCenterFinite_smoothComap_iff n (fieldConj F) _).2
      exact isCenterFinite_of_isJointFinite F n _ (hC v)
    · apply compactGroupFiniteDifferential F n
      let κ' : Representation ℂ (standardInfiniteCompact F n) V :=
        κ.comp (compactConjugateTranspose F n)
      let ρ : Representation ℂ (standardInfiniteCompact F n) (SmoothFunctions F n) :=
        (ArchimedeanGL.smoothRightAction F n).comp (standardInfiniteCompact F n).subtype
      have hf : Langlands.FiniteVectors.IsFiniteVector κ' v := by
        let : Module.Finite ℂ (Langlands.FiniteVectors.orbitSpan κ v) := hfinite v
        apply Submodule.finiteDimensional_of_le (S₂ := Langlands.FiniteVectors.orbitSpan κ v)
        apply Submodule.span_le.mpr
        rintro _ ⟨k, rfl⟩
        exact Langlands.FiniteVectors.action_mem_orbitSpan κ (compactConjugateTranspose F n k) v
      let f : Representation.IntertwiningMap κ' ρ :=
        { toLinearMap := C'
          isIntertwining' := fun k => LinearMap.ext fun v' => by
            apply Subtype.ext
            funext g
            change (C' (κ (compactConjugateTranspose F n k) v')).val g = (C' v').val (g * k.val)
            rw [hval', hval', map_mul, map_mul, mul_apply_eq_comp]
            change Inner.inner ℂ w (U (infiniteConjugateTranspose F n g)
              (j (κ (compactConjugateTranspose F n k) v'))) =
              Inner.inner ℂ w (U (infiniteConjugateTranspose F n g)
                (U (compactConjugateTranspose F n k).val (j v')))
            rw [hK] }
      exact hf.map f

/-- An extension of the operator intertwiner has covariance for the full
archimedean action by the comparison of smooth Hilbert coefficients. -/
theorem infiniteConjugateTranspose_covariance [CompleteSpace H]
    (U : InfiniteAdelicGL F n →* (H →L[ℂ] H)) (j : V →ₗ[ℂ] H) (hj : DenseRange j)
    (κ : Representation ℂ (standardInfiniteCompact F n) V)
    (D : EnvelopingAlgebra F n → V → V)
    (hK : ∀ (k : standardInfiniteCompact F n) (v : V), U k.val (j v) = j (κ k v))
    (hfinite : ∀ v, Langlands.FiniteVectors.IsFiniteVector κ v)
    (hC : JointFiniteCoefficientLifts U id j D)
    (E : H →L[ℂ] H) (J : V →ₗ[ℂ] V) (hE : ∀ v, E (j v) = j (J v))
    (hJK : ∀ k v, J (κ k v) = κ (compactConjugateTranspose F n k) (J v))
    (hJD : ∀ a v, J (D a v) = D (envelopingConjugateTranspose F n a) (J v))
    (g : InfiniteAdelicGL F n) (x : H) :
    E (U g x) = U (infiniteConjugateTranspose F n g) (E x) := by
  have hC' := twistedCoefficientLifts U j κ D hK hfinite hC
  refine intertwines_infinite_of_coefficients U
    (U.comp (infiniteConjugateTranspose F n).toMonoidHom) id
    j j hj _ _ hC hC' E J hE hJD (fun k v => ?_) g x
  change E (U k.val (j v)) = U (compactConjugateTranspose F n k).val (E (j v))
  rw [hK k v, hE (κ k v), hE v, hJK, hK]

end Langlands.Automorphic.CuspidalOperatorRealization
