import Langlands.Shimura.Unitary.KottwitzCayleyChart

/-! # The tangent space of the ordinary point centralizer -/

noncomputable section

open NumberField
open scoped BigOperators TensorProduct

set_option autoImplicit false

universe u v w

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A]
variable {σ : SecondKindInvolution E K A}

variable {S : Type*} [Field S] [Algebra ℚ S]

/-- The two linear tangent equations of an ordinary point centralizer define a subspace
of the infinitesimal unit and multiplier coordinates. -/
def ordinaryCentralizerTangentSpace (x : σ.rationalInvolution.Points S) :
    Submodule S ((S ⊗[ℚ] A) × S) where
  carrier := {z | IsCentralizerTangent (AlgHom.id ℚ S) x z}
  zero_mem' := by simp [isCentralizerTangent_id_iff]
  add_mem' {a b} ha hb := by
    change IsCentralizerTangent (AlgHom.id ℚ S) x a at ha
    change IsCentralizerTangent (AlgHom.id ℚ S) x b at hb
    change IsCentralizerTangent (AlgHom.id ℚ S) x (a + b)
    rw [isCentralizerTangent_id_iff] at ha hb ⊢
    obtain ⟨haVol, haComm⟩ := ha
    obtain ⟨hbVol, hbComm⟩ := hb
    constructor
    · simp only [Prod.fst_add, Prod.snd_add, map_add]
      rw [← haVol, ← hbVol]
      abel
    · simp only [Prod.fst_add, mul_add, add_mul, haComm, hbComm]
  smul_mem' r a ha := by
    change IsCentralizerTangent (AlgHom.id ℚ S) x a at ha
    change IsCentralizerTangent (AlgHom.id ℚ S) x (r • a)
    rw [isCentralizerTangent_id_iff] at ha ⊢
    obtain ⟨haVol, haComm⟩ := ha
    constructor
    · simp only [Prod.smul_fst, Prod.smul_snd, AlgebraInvolution.apply_smul,
        ← smul_add, haVol]
      simp [Algebra.smul_def, map_mul]
    · simp only [Prod.smul_fst, mul_smul_comm, smul_mul_assoc, haComm]

variable {p : ℕ} [Fact p.Prime] [Module.Finite ℚ A]

/-- Any positive scale gives a reference tangent volume at an ordinary point.
The basis is obtained from the finite-dimensional solution space of the tangent equations. -/
def CentralizerTangentVolume.ofScale (gamma : LocalPoints σ (rationalPrimePlace p))
    (scale : NNReal) (hscale : 0 < scale) : CentralizerTangentVolume gamma := by
  let F := BaseField p
  let T := ordinaryCentralizerTangentSpace gamma
  let b := Module.finBasis F T
  refine ⟨Module.finrank F T, fun i => (b i).val, ⟨fun i => (b i).property, ?_⟩, scale, hscale⟩
  intro z hz
  let zT : T := ⟨z, hz⟩
  have sum_val (a : Fin (Module.finrank F T) → F) :
      (↑(∑ i, a i • b i) : (F ⊗[ℚ] A) × F) = ∑ i, a i • (b i).val :=
    (map_sum T.subtype _ _).trans (Finset.sum_congr rfl fun i _ => map_smul T.subtype _ _)
  refine ⟨fun i => b.repr zT i, ?_, ?_⟩
  · exact (congrArg Subtype.val (b.sum_repr zT)).symm.trans (sum_val fun i => b.repr zT i)
  · intro a ha
    have hsum : ∑ i, a i • b i = zT := by
      apply Subtype.ext
      rw [sum_val]
      exact ha.symm
    have hrepr := b.repr_sum_self a
    rw [hsum] at hrepr
    exact hrepr.symm

end Langlands.Shimura.KottwitzLocal
