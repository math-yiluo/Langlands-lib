import Langlands.Endoscopy.Parameter.BlockDeligne
import Langlands.Weil.Local.ParameterOperations

/-! # From a native local pair to a matrix L-parameter -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Weil.Local LocalKind Correspondence
universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

namespace DeligneExtension

theorem diagonal_inertia (i : localInertia F) : (localGeometricNorm F).diagonal i = 1 := by
  have hn : (localGeometricNorm F).norm i = 1 := by
    apply Complex.ofReal_injective
    rw [← localGeometricNorm_spec]
    change (localNormCharacter F i : ℂ) = _
    rw [localNormCharacter_on_inertia]
    simp
  have hh : (localGeometricNorm F).half i = 1 := by
    change Real.sqrt ((localGeometricNorm F).norm i) = 1
    rw [hn, Real.sqrt_one]
  apply Subtype.ext
  ext a b
  fin_cases a <;> fin_cases b
  · change ((localGeometricNorm F).half i : ℂ) = 1
    simp [hh]
  · rfl
  · rfl
  · change ((localGeometricNorm F).half i : ℂ)⁻¹ = 1
    simp [hh]

variable {n : ℕ} (A : LocalWeilDeligneRepresentation.{u,v} F)

private theorem continuous_weil (hA : IsLocalFrobeniusSemisimpleParameter F A)
    (τ : localWeilGroup F →* ComplexGL n)
    (hτ : ∀ i : localInertia F, A.representation i = 1 → τ i = 1) : Continuous τ := by
  have hc := localWeilContinuity F A.toFiniteRepresentation
  have hk := hc.2.2.2.1.mp (hc.2.2.1.mpr hA.1)
  apply continuous_of_continuousAt_one τ
  apply (continuousAt_const (y := (1 : ComplexGL n))).congr
  filter_upwards [hk.mem_nhds (A.representation.ker.one_mem),
    (localInertia_isOpen F).mem_nhds (localInertia F).one_mem] with i hi h
  exact (hτ ⟨i,h⟩ hi).symm

/-- Passage from an abstract lift to matrix coordinates. Continuity on the Weil
factor follows because the diagonal correction vanishes on the open inertia subgroup. -/
theorem exists_preimage (hA : IsLocalFrobeniusSemisimpleParameter F A) (hr : A.rank = n) :
    ∃ φ : LRep nonarchimedean (localWeilGroup F) n,
      Nonempty (WeilDeligneRepresentation.Equiv (localWDPair.{u,v} F φ) A) := by
  obtain ⟨ρ, hs, hg, hc⟩ := realizes_parameter F A hA
  let e : A ≃ₗ[ℂ] (Fin n → ℂ) := (Module.finBasisOfFinrankEq ℂ A hr).equivFun
  let m : Module.End ℂ A ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    (LinearEquiv.conjAlgEquiv ℂ e).trans Matrix.toLinAlgEquiv'.symm
  have hm (f : Module.End ℂ A) (x : Fin n → ℂ) :
      Matrix.toLin' (m f) x = e (f (e.symm x)) := by
    change Matrix.toLin' (LinearMap.toMatrix' (LinearEquiv.conjAlgEquiv ℂ e f)) x = _
    rw [Matrix.toLin'_toMatrix']
    rfl
  let φ : LHom nonarchimedean (localWeilGroup F) n := (m.toMonoidHom.comp ρ).toHomUnits
  have he (i j : Fin n) : Coeff (fun s => (φ (1,s)).val i j) (m A.monodromy i j) :=
    hc (e.symm (Pi.single j 1)) ((LinearMap.proj i).comp e.toLinearMap)
  have hφ : IsL φ := by
    refine ⟨fun w => ?_, ?_, fun i j => (he i j).1⟩
    · refine (LinearEquiv.isSemisimple_iff _ _ e ?_).mp (hs w)
      apply LinearMap.ext
      intro x
      change e (ρ (w,1) x) = Matrix.toLin' (m (ρ (w,1))) (e x)
      rw [hm, LinearEquiv.symm_apply_apply]
    · apply continuous_weil F A hA (φ.comp (weilIn nonarchimedean _))
      intro i hi
      apply Units.ext
      change m (ρ (i,1)) = 1
      rw [← diagonal_inertia F i, hg, hi, map_one]
  let ψ : LRep nonarchimedean (localWeilGroup F) n := ⟨φ, hφ⟩
  have hN : deligneMonodromy ψ = m A.monodromy := by
    ext i j
    exact (hasDerivAt_rootAction ψ i j).unique (he i j).2
  let b : ULift.{v} (Fin n → ℂ) ≃ₗ[ℂ] A := ULift.moduleEquiv.trans e.symm
  have hb (f : Module.End ℂ A) (x : ULift.{v} (Fin n → ℂ)) :
      b (wdCoordinates.{v} n (m f) x) = f (b x) := by
    change e.symm (Matrix.toLin' (m f) x.down) = _
    rw [hm, LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨ψ, ⟨⟨Representation.Equiv.mk b ?_, ?_⟩⟩⟩
  · intro w
    apply LinearMap.ext
    intro x
    change b (wdCoordinates.{v} n (m (ρ (w, (localGeometricNorm F).diagonal w))) x) =
      A.representation w (b x)
    rw [hg]
    exact hb (A.representation w) x
  · apply LinearMap.ext
    intro x
    change b (wdCoordinates.{v} n (deligneMonodromy ψ) x) = A.monodromy (b x)
    rw [hN]
    exact hb A.monodromy x

end DeligneExtension

theorem localWDClass_surjective (n : ℕ+) : Function.Surjective (localWDClass.{u,v} F n) := by
  rintro ⟨c,hc⟩
  induction c using Quotient.inductionOn with
  | _ A =>
    obtain ⟨φ, hφ⟩ := DeligneExtension.exists_preimage F A.val A.property hc
    exact ⟨lClassOf φ, Subtype.ext (Quotient.sound hφ)⟩

end Langlands.Endoscopy.Parameter
