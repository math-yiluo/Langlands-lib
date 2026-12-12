import Langlands.BaseChange.SplitPlace
import Langlands.BaseChange.Unitary.TotallyRealCyclicEtaleGlobalizationStatement
import Langlands.Global.AdelicFunctoriality.Norm
import Langlands.Global.Arithmetic.FieldRealizationProof
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.LocalField.Normalization.Proof

/-!
# Local and global fields for unitary similitude realization
-/

open Langlands.BaseChange Langlands.Global Langlands.TraceFormula
open NumberField (IsTotallyReal InfinitePlace)
open scoped BigOperators NumberField NumberField.LiesOver TensorProduct

namespace Langlands.BaseChange.Unitary

/-- Every characteristic-zero nonarchimedean local field occurs as a completion
of a totally real number field. -/
theorem exists_totallyReal_completion (F : Type) [Field F] [CharZero F]
    [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F] :
    ∃ (k : Type) (_ : Field k) (_ : NumberField k), IsTotallyReal k ∧
      ∃ (v : FinitePlace k) (e : F ≃+* FiniteCompletion k v), Continuous e ∧ Continuous e.symm := by
  let p := CharZeroLocalField.residueChar F
  let _ : Fact p.Prime := ⟨CharZeroLocalField.residueChar_prime F⟩
  let K := CharZeroLocalField.padicField F
  have h := totallyRealGaloisRealization p inferInstance K K
    (Algebra.id _) (by infer_instance) (by infer_instance)
  obtain ⟨k, L, fk, fL, nk, nL, akL, gkL, hr, _, _, v, w, φ, ψ, θ,
    _, _, hφ, hφ', _, _, _, _⟩ := h
  have ht : ‹TopologicalSpace F› = K.canonicalTopology :=
    (CharZeroLocalField.topologicalData F).topology_eq_canonicalModule
  change @Continuous F _ K.canonicalTopology _ φ.symm at hφ'
  change @Continuous _ F _ K.canonicalTopology φ at hφ
  rw [← ht] at hφ hφ'
  exact ⟨k, fk, nk, hr, v, φ.symm, hφ', hφ⟩

/-- The first cyclotomic splitting degree used in the exceptional-place criterion
is invariant under isomorphism of the base fields. -/
theorem twoPowerCyclotomicDegree_congr {F K : Type} [Field F] [Field K]
    (e : F ≃+* K) (r : ℕ) :
    TwoPowerCyclotomicDegree F r = TwoPowerCyclotomicDegree K r := by
  let f := Polynomial.cyclotomic (2 ^ r) F
  let L := f.SplittingField
  let _ : Algebra F K := e.toRingHom.toAlgebra
  let _ : Algebra K L := ((algebraMap F L).comp e.symm.toRingHom).toAlgebra
  let _ : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun x => by
    change (algebraMap F L) x = (algebraMap F L) (e.symm (e x))
    rw [e.symm_apply_apply]
  have hL : Polynomial.IsSplittingField K L (Polynomial.cyclotomic (2 ^ r) K) := by
    rw [← Polynomial.map_cyclotomic _ e.toRingHom]
    exact Polynomial.IsSplittingField.map L f
  let E := (Polynomial.cyclotomic (2 ^ r) K).SplittingField
  let h : L ≃ₐ[K] E := Polynomial.IsSplittingField.algEquiv L _
  exact Algebra.finrank_eq_of_equiv_equiv e h.toRingEquiv (by
    ext x
    change algebraMap K E (e x) = h (algebraMap F L x)
    rw [← h.commutes]
    change h (algebraMap F L (e.symm (e x))) = _
    rw [e.symm_apply_apply])

/-- A cyclic field that splits at all infinite places of a totally real base
is totally real. -/
theorem isTotallyReal_of_cyclicShiftSplit {k L : Type} [Field k] [NumberField k]
    [IsTotallyReal k] [Field L] [NumberField L] [Algebra k L] (g : L ≃ₐ[k] L) (l : ℕ)
    (hs : ∀ v : NumberField.InfinitePlace k, IsCyclicShiftSplit k L v.Completion g l) :
    IsTotallyReal L where
  isReal w := by
    classical
    let v := w.comap (algebraMap k L)
    let q : AdelicFunctoriality.InfinitePlacesAbove L v := ⟨w, ⟨rfl⟩⟩
    let _ : w.LiesOver v := q.2
    let hv := IsTotallyReal.isReal v
    obtain ⟨e, _⟩ := hs v
    let f : (Fin l → v.Completion) →ₐ[v.Completion] w.Completion :=
      ((Pi.evalAlgHom v.Completion _ q).comp (AdelicFunctoriality.infiniteTensorMap v)).comp
        e.symm.toAlgHom
    let φ := (InfinitePlace.Completion.extensionEmbedding w).comp f.toRingHom
    have hscalar (a : v.Completion) :
        φ (algebraMap v.Completion (Fin l → v.Completion) a) =
          ((InfinitePlace.Completion.extensionEmbeddingOfIsReal hv a : ℝ) : ℂ) := by
      rw [InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply]
      change InfinitePlace.Completion.extensionEmbedding w
        (f (algebraMap v.Completion (Fin l → v.Completion) a)) = _
      rw [f.commutes]
      let _ := InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal w hv
      exact InfinitePlace.Completion.liesOver_extensionEmbedding_apply w v
    have hsingle (i : Fin l) :
        (star (φ (Pi.single i (1 : v.Completion))) : ℂ) = φ (Pi.single i 1) := by
      let y := φ (Pi.single i (1 : v.Completion))
      have h : y * y = y := by
        rw [← map_mul]
        congr 1
        ext j
        by_cases hij : j = i <;> simp [hij]
      rcases mul_eq_zero.mp (show y * (y - 1) = 0 by rw [mul_sub, mul_one, h, sub_self])
        with h0 | h1
      · change star y = y
        simp [h0]
      · change star y = y
        simp [sub_eq_zero.mp h1]
    have hreal (x : Fin l → v.Completion) : star (φ x) = φ x := by
      have hx : (∑ i : Fin l, algebraMap v.Completion (Fin l → v.Completion) (x i) *
          Pi.single i 1) = x := by
        ext j
        simp only [Finset.sum_apply, Pi.mul_apply, Pi.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [Pi.single_eq_of_ne hij.symm]
        · simp
      rw [← hx]
      simp only [map_sum, star_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hconj (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
      rw [map_mul, hscalar, star_mul, hsingle, hconj, mul_comm]
    apply InfinitePlace.isReal_iff.mpr
    apply NumberField.ComplexEmbedding.isReal_iff.mpr
    ext x
    change star (w.embedding x) = w.embedding x
    simpa [φ, f] using hreal (e (1 ⊗ₜ[k] x))

/-- The split cyclic algebra over a finite completion, in unramified coordinates. -/
noncomputable def splitCompletionCoordinates (k : Type) [Field k] [NumberField k]
    (v : FinitePlace k) (l : ℕ) (hl : 0 < l) :
    FiniteCompletionUnramifiedEtaleCoordinates k v := by
  letI := FiniteCompletion.valuativeRel v
  letI := FiniteCompletion.isNonarchimedeanLocalField v
  letI : CharZero (FiniteCompletion k v) :=
    charZero_of_injective_algebraMap (algebraMap k (FiniteCompletion k v)).injective
  letI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  exact
    { I := Fin l
      B := fun _ => FiniteCompletion k v
      localData := fun _ => LocalFieldData.ofInstances (FiniteCompletion k v)
      unramified := fun _ _ => rfl }

end Langlands.BaseChange.Unitary
