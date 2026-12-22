import Langlands.Endoscopy.Parameter.LocalWDSurjection
import Langlands.Endoscopy.Parameter.LocalWDOperationsProof
import Mathlib.LinearAlgebra.Trace

/-! # Trace-preserving matrix realizations of geometric special blocks -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators.BlockLift
open Langlands.Endoscopy.Parameter LocalKind DeligneExtension GlobalGL
open Langlands.Weil.Local WeilDeligneRepresentation
open scoped TensorProduct
universe u t
set_option maxHeartbeats 1600000

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) {n : ℕ}

/-- A matrix realization of a local pair with its full Weil times Deligne trace. -/
structure Model (D : LocalWeilDeligneRepresentation.{u,t} K) (n : ℕ)
    (f : localWeilGroup K × SL₂ → ℂ) where
  rep : LRep nonarchimedean (localWeilGroup K) n
  pair : WeilDeligneRepresentation.Equiv (localWDPair.{u,t} K rep) D
  character : ∀ g, Matrix.trace (rep.val g).val = f g

section Coordinates
variable (A : LocalWeilDeligneRepresentation.{u,t} K)

private theorem continuous_coordinates (hA : IsLocalFrobeniusSemisimpleParameter K A)
    (τ : localWeilGroup K →* ComplexGL n)
    (hτ : ∀ i : localInertia K, A.representation i = 1 → τ i = 1) : Continuous τ := by
  have hc := localWeilContinuity K A.toFiniteRepresentation
  have hk := hc.2.2.2.1.mp (hc.2.2.1.mpr hA.1)
  apply continuous_of_continuousAt_one τ
  apply (continuousAt_const (y := (1 : ComplexGL n))).congr
  filter_upwards [hk.mem_nhds (A.representation.ker.one_mem),
    (localInertia_isOpen K).mem_nhds (localInertia K).one_mem] with i hi h
  exact (hτ ⟨i,h⟩ hi).symm

/-- Keep the specified trace when passing a realization to coordinates. -/
theorem coordinates (hA : IsLocalFrobeniusSemisimpleParameter K A) (hr : A.rank = n)
    (ρ : Representation ℂ (localWeilGroup K × SL₂) A)
    (hs : ∀ w, Module.End.IsSemisimple (ρ (w,1)))
    (hg : ∀ w, ρ (w,(localGeometricNorm K).diagonal w) = A.representation w)
    (hc : ∀ (x : A) (l : A →ₗ[ℂ] ℂ), Coeff (fun s => l (ρ (1,s) x)) (l (A.monodromy x)))
    (f : localWeilGroup K × SL₂ → ℂ) (ht : ∀ g, LinearMap.trace ℂ A (ρ g) = f g) :
    Nonempty (Model K A n f) := by
  let e : A ≃ₗ[ℂ] (Fin n → ℂ) := (Module.finBasisOfFinrankEq ℂ A hr).equivFun
  let m : Module.End ℂ A ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    (LinearEquiv.conjAlgEquiv ℂ e).trans Matrix.toLinAlgEquiv'.symm
  have hm (f : Module.End ℂ A) (x : Fin n → ℂ) :
      Matrix.toLin' (m f) x = e (f (e.symm x)) := by
    change Matrix.toLin' (LinearMap.toMatrix' (LinearEquiv.conjAlgEquiv ℂ e f)) x = _
    rw [Matrix.toLin'_toMatrix']
    rfl
  let φ : LHom nonarchimedean (localWeilGroup K) n := (m.toMonoidHom.comp ρ).toHomUnits
  have he (i j : Fin n) : Coeff (fun s => (φ (1,s)).val i j) (m A.monodromy i j) :=
    hc (e.symm (Pi.single j 1)) ((LinearMap.proj i).comp e.toLinearMap)
  have hφ : IsL φ := by
    refine ⟨fun w => ?_, ?_, fun i j => (he i j).1⟩
    · refine (LinearEquiv.isSemisimple_iff _ _ e ?_).mp (hs w)
      apply LinearMap.ext
      intro x
      change e (ρ (w,1) x) = Matrix.toLin' (m (ρ (w,1))) (e x)
      rw [hm, LinearEquiv.symm_apply_apply]
    · apply continuous_coordinates K A hA (φ.comp (weilIn nonarchimedean _))
      intro i hi
      apply Units.ext
      change m (ρ (i,1)) = 1
      rw [← diagonal_inertia K i, hg, hi, map_one]
  let ψ : LRep nonarchimedean (localWeilGroup K) n := ⟨φ, hφ⟩
  have hN : deligneMonodromy ψ = m A.monodromy := by
    ext i j
    exact (hasDerivAt_rootAction ψ i j).unique (he i j).2
  let b : ULift.{t} (Fin n → ℂ) ≃ₗ[ℂ] A := ULift.moduleEquiv.trans e.symm
  have hb (f : Module.End ℂ A) (x : ULift.{t} (Fin n → ℂ)) :
      b (wdCoordinates.{t} n (m f) x) = f (b x) := by
    change e.symm (Matrix.toLin' (m f) x.down) = _
    rw [hm, LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨⟨ψ, ⟨Representation.Equiv.mk b ?_, ?_⟩, ?_⟩⟩
  · intro w
    apply LinearMap.ext
    intro x
    change b (wdCoordinates.{t} n (m (ρ (w, (localGeometricNorm K).diagonal w))) x) =
      A.representation w (b x)
    rw [hg]
    exact hb (A.representation w) x
  · apply LinearMap.ext
    intro x
    change b (wdCoordinates.{t} n (deligneMonodromy ψ) x) = A.monodromy (b x)
    rw [hN]
    exact hb A.monodromy x
  · intro g
    rw [← ht, ← Matrix.trace_toLin'_eq]
    have heq : Matrix.toLin' (ψ.val g).val = e.conj (ρ g) := by
      apply LinearMap.ext
      exact hm (ρ g)
    rw [heq, LinearMap.trace_conj']

end Coordinates

/-- The character of the symmetric power of degree `d - 1`. -/
def symmetricTrace (d : ℕ+) (b : SL₂) : ℂ := Matrix.trace (arthurHom d b).val

theorem special_trace (d : ℕ+) (b : SL₂) :
    LinearMap.trace ℂ _ (specialAction d b) = symmetricTrace d b := by
  change LinearMap.trace ℂ _ ((divided d).symm.conj (Matrix.toLin' (arthurHom d b).val)) = _
  rw [LinearMap.trace_conj', Matrix.trace_toLin'_eq]
  rfl

/-- The geometric uncentered block acts by the Weil representation times the
half norm to the degree of the symmetric power, times the symmetric power. -/
def character (A : LocalWeilRepresentation.{u,t} K) (d : ℕ+) (g : localWeilGroup K × SL₂) : ℂ :=
  LinearMap.trace ℂ A (A.representation g.1) *
    (((localGeometricNorm K).half g.1 : ℂ) ^ (d.val - 1) * symmetricTrace d g.2)

/-- Realize the full pair on the matrix space of its rank with the indicated trace. -/
theorem special (A : LocalWeilRepresentation.{u,t} K) (hc : A.IsContinuous)
    (hi : A.IsIrreducible) (d : ℕ+) :
    Nonempty (Model K (block (localNormCharacter K).toMonoidHom A d)
      (A.rank * d.val) (character K A d)) := by
  let ν := localGeometricNorm K
  let α := A.representation.comp (MonoidHom.fst (localWeilGroup K) SL₂)
  refine coordinates K _ (isLocalFrobeniusSemisimpleParameter_block K hc hi d)
    (rank_block _ _ _) (Representation.tprod α (specialLift d ν)) ?_ ?_ ?_ _ ?_
  · intro w
    apply BlockSumParameter.isSemisimple_tensorMap (isSemisimple_of_isContinuous_isIrreducible K hc hi w)
    change Module.End.IsSemisimple ((ν.half w : ℂ) ^ (d.val-1) • specialAction d 1)
    rw [map_one]
    exact Module.End.IsSemisimple_smul _ Module.End.isSemisimple_id
  · intro w
    change TensorProduct.map (A.representation w) (specialLift d ν (w,ν.diagonal w)) = _
    rw [specialLift_graph d ν (localNormCharacter K).toMonoidHom (localGeometricNorm_spec K)]
    rfl
  · intro x l
    change A ⊗[ℂ] (Fin d → ℂ) at x
    change (A ⊗[ℂ] (Fin d → ℂ)) →ₗ[ℂ] ℂ at l
    change Coeff (fun s => l (Representation.tprod α (specialLift d ν) (1,s) x))
      (l ((TensorProduct.map (0 : Module.End ℂ A) (LinearMap.id : Module.End ℂ (Fin d → ℂ)) +
        TensorProduct.map (LinearMap.id : Module.End ℂ A) (Special.raising ℂ d)) x))
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add]; exact hx.add hy
    | tmul x y =>
      have he (s : SL₂) : Representation.tprod α (specialLift d ν) (1,s) (x ⊗ₜ[ℂ] y) =
          x ⊗ₜ[ℂ] specialAction d s y := by
        rw [Representation.tprod_apply, TensorProduct.map_tmul]
        change A.representation 1 x ⊗ₜ[ℂ] ((ν.half 1 : ℂ) ^ (d.val-1) • specialAction d s y) = _
        simp
      simp only [he, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.zero_apply, TensorProduct.zero_tmul,
        zero_add, LinearMap.id_apply]
      exact specialAction_coeff d y (l.comp (TensorProduct.mk ℂ A (Fin d → ℂ) x))
  · intro g
    change LinearMap.trace ℂ _ (TensorProduct.map (A.representation g.1)
      ((ν.half g.1 : ℂ) ^ (d.val-1) • specialAction d g.2)) = _
    rw [LinearMap.trace_tensorProduct', map_smul, smul_eq_mul, special_trace]
    rfl

end Langlands.Endoscopy.CoTempered.MixedOperators.BlockLift
