import Langlands.BaseChange.RegularCyclicTwistedOrbit
import Langlands.BaseChange.RegularOrbitParameters
import Langlands.BaseChange.TwistedCharacter.AdjointFixedSpace
import Langlands.BaseChange.TwistedCharacter.SemisimpleFixedAlgebra
import Langlands.BaseChange.TwistedCharacter.SemisimpleMatrixConjugacy
import Langlands.BaseChange.TwistedCharacter.TwistedOrbitClosure

noncomputable section

namespace Langlands.BaseChange

open Matrix Module Set TraceFormula

variable {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E] {n l : ℕ}

/-- In the coefficient-field model a semisimple ordinary adjoint has a semisimple
operator on the column space. -/
theorem isSemisimple_toLin'_of_semisimple_adjoint [Module.Finite F E]
    (a : GeneralLinear n E)
    (ha : Module.End.IsSemisimple (twistedMatrixConj (1 : E ≃ₐ[F] E) a).toLinearMap) :
    Module.End.IsSemisimple a.val.toLin' := by
  have : CharZero E := Algebra.charZero_of_charZero F E
  let M := Matrix (Fin n) (Fin n) E
  let j : M ≃ₐ[E] End E (Fin n → E) := Matrix.toLinAlgEquiv'
  let A := j a.val
  let α := twistedAdjointAlgEquiv (1 : E ≃ₐ[F] E) a
  let S := adjointFixedAlgebra α
  have hS (x : M) : x ∈ S ↔ Commute x a.val := by
    change twistedMatrixConj (1 : E ≃ₐ[F] E) a x = x ↔ x * a.val = a.val * x
    rw [twistedMatrixConj_apply]
    change a.val * x * a⁻¹.val = x ↔ _
    constructor
    · intro h
      calc
        x * a.val = (a.val * x * a⁻¹.val) * a.val := by rw [h]
        _ = a.val * x := by rw [mul_assoc, a.inv_mul, mul_one]
    · intro h
      rw [← h, mul_assoc, a.mul_inv, mul_one]
  obtain ⟨N, hN, T, _, hnil, hT, hsum⟩ := A.exists_isNilpotent_isSemisimple
  have hNC (x : M) (hx : Commute x a.val) : Commute N (j x) :=
    (Algebra.commute_of_mem_adjoin_singleton_of_commute hN (hx.map j)).symm
  let y : S := ⟨j.symm N, (hS _).mpr (by
    simpa only [A, j.symm_apply_apply] using (hNC a.val (.refl a.val)).map j.symm)⟩
  have hy : y = 0 := by
    have : IsSemisimpleRing E := inferInstance
    apply (adjointFixedTracePairing_nondegenerate α ha).1 y
    intro x
    rw [adjointFixedTracePairing_apply]
    have hcomm : Commute y.val x.val := by
      simpa only [y, j.symm_apply_apply] using
        (hNC x.val ((hS _).mp x.property)).map j.symm
    have hprod := hcomm.isNilpotent_mul_right (hnil.map j.symm)
    exact (LinearMap.isNilpotent_trace_of_isNilpotent (hprod.map (Algebra.lmul F M))).eq_zero
  have hzero : N = 0 := by
    have hm : y.val = 0 := congrArg Subtype.val hy
    simpa only [y, map_zero, j.apply_symm_apply] using congrArg j hm
  change Module.End.IsSemisimple A
  rwa [hsum, hzero, zero_add]

/-- Adjoint semisimplicity of a twisted matrix implies semisimplicity of its cyclic norm
on the column space. -/
theorem cyclicNorm_isSemisimple_of_twistedAdjoint [Module.Finite F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ^ l = 1) (δ : GeneralLinear n E)
    (hδ : Module.End.IsSemisimple (twistedMatrixConj σ δ).toLinearMap) :
    Module.End.IsSemisimple (cyclicNorm σ l δ).val.toLin' := by
  have hp := hδ.pow l
  let f := LinearEquiv.automorphismGroup.toLinearMapMonoidHom
    (R := F) (M := Matrix (Fin n) (Fin n) E)
  change Module.End.IsSemisimple (f (twistedMatrixConj σ δ) ^ l) at hp
  rw [← map_pow f] at hp
  change Module.End.IsSemisimple (twistedMatrixConj σ δ ^ l).toLinearMap at hp
  rw [twistedMatrixConj_pow, hσ] at hp
  exact isSemisimple_toLin'_of_semisimple_adjoint _ hp

/-- The fiber of the base-field characteristic coefficients of the cyclic norm. -/
def normCoefficientFiber {σ : E ≃ₐ[F] E} (hσ : IsCyclicAlgebra σ l)
    (δ : GeneralLinear n E) : Set (GeneralLinear n E) :=
  normCoefficients hσ ⁻¹' {normCoefficients hσ δ}

section Topology

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
  [Algebra K E] [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology K E]
  {σ : E ≃ₐ[K] E}

/-- A twisted matrix with the same norm coefficients as a semisimple norm has a
twisted conjugate of that semisimple point in its orbit closure. -/
theorem exists_twistedConj_mem_closure_of_normCoefficients_eq
    (hσ : IsCyclicAlgebra σ l) {δ d : GeneralLinear n E}
    (hδ : Module.End.IsSemisimple (cyclicNorm σ l δ).val.toLin')
    (hd : normCoefficients hσ d = normCoefficients hσ δ) :
    ∃ g : GeneralLinear n E, twistedConj (entrywiseAut σ n) g δ ∈
      closure (range fun x : GeneralLinear n E => twistedConj (entrywiseAut σ n) x d) := by
  have : Module.Finite K E := hσ.1
  have : CharZero E := Algebra.charZero_of_charZero K E
  let W := range fun x : GeneralLinear n E => twistedConj (entrywiseAut σ n) x d
  obtain ⟨ε, hε, hs⟩ :=
    twistedSemisimpleOrbitClosure K E σ l n hσ.pos hσ.pow_eq_one d
  have hW : W = range (fun g : GeneralLinear n E => g * d * (entrywiseAut σ n g)⁻¹) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x⁻¹, by simp [twistedConj]⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g⁻¹, by simp [twistedConj]⟩
  have hεW : ε ∈ closure W := hW ▸ hε
  have hεq : normCoefficients hσ ε = normCoefficients hσ d := by
    have hclosed : IsClosed {z | normCoefficients hσ z = normCoefficients hσ d} :=
      isClosed_eq (continuous_normCoefficients hσ) continuous_const
    apply closure_minimal _ hclosed hεW
    rintro _ ⟨x, rfl⟩
    exact normCoefficients_twistedConj hσ x d
  have hsε := cyclicNorm_isSemisimple_of_twistedAdjoint hσ.pow_eq_one ε hs
  obtain ⟨g, hg⟩ := semisimpleMatrix_conj_of_charpoly_eq hδ hsε
    (charpoly_norm_eq_of_normCoefficients_eq hσ (hεq.trans hd).symm)
  have hεO : ε ∈ range (fun x : GeneralLinear n E => twistedConj (entrywiseAut σ n) x δ) := by
    rw [range_twistedConj_eq_cyclicNorm_preimage_orbit hσ δ,
      HarmonicAnalysis.Distribution.conjAct_orbit_eq]
    exact ⟨g⁻¹, by simpa using hg⟩
  obtain ⟨x, rfl⟩ := hεO
  exact ⟨x, hεW⟩

/-- An open twisted-invariant set containing a point with semisimple norm contains
the whole fiber of its norm coefficients. -/
theorem normCoefficients_fiber_subset_of_open_twistedInvariant (hσ : IsCyclicAlgebra σ l)
    {δ : GeneralLinear n E} (hδ : Module.End.IsSemisimple (cyclicNorm σ l δ).val.toLin')
    {U : Set (GeneralLinear n E)} (hU : IsOpen U) (hδU : δ ∈ U)
    (hinv : ∀ x d : GeneralLinear n E, d ∈ U → twistedConj (entrywiseAut σ n) x d ∈ U) :
    normCoefficientFiber hσ δ ⊆ U := by
  intro d hd
  obtain ⟨g, hg⟩ := exists_twistedConj_mem_closure_of_normCoefficients_eq hσ hδ hd
  obtain ⟨_, hzU, ⟨x, rfl⟩⟩ := mem_closure_iff.mp hg U hU (hinv g δ hδU)
  have hx := hinv x⁻¹ _ hzU
  rwa [twistedConj_mul, mul_inv_cancel, twistedConj_one] at hx

end Topology

end Langlands.BaseChange
