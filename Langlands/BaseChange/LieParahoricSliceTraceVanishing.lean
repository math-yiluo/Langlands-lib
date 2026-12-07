import Langlands.BaseChange.SteinbergIwahoriRotationTrace
import Langlands.Representation.Character.Basic

/-! # Traces on determinant slices of a Lie parahoric order

Let `α` be a block shape of `m + 1` and `I_α = J0 (blkOf α)` the corresponding standard parahoric
subgroup of `GL_{m+1}(F)`. For an integer `a`, the determinant slice of the Lie parahoric order is
the set of invertible `x` with `InOrd (blkOf α) x` and `|det x| = |ϖ|^a`. If an admissible
representation has no nonzero `I_α`-fixed vector, its character vanishes on the characteristic
function of every such slice. This is the case `α ≠ (1, …, 1)` of Waldspurger's lemma V 10,
which the source treats as in V 9. See the paired Markdown.
-/

noncomputable section

open Matrix MeasureTheory ValuativeRel Langlands.GeneralLinear Langlands.Hecke
open Langlands.HarmonicAnalysis Langlands.BushnellKutzko.SplitTypeJacquet

namespace Langlands.BaseChange

universe u v

namespace LieParahoricSliceTraceVanishing

variable {F : Type u} [Field F] [ValuativeRel F] {m : ℕ}

/-- An element of `GL_{m+1}(𝔬)` has a determinant of valuation one. -/
theorem valuation_det_of_mem_Kint {g : GL (Fin (m + 1)) F} (hg : g ∈ Kint F m) :
    valuation F (g : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det = 1 := by
  obtain ⟨k, rfl⟩ := hg
  have hk : IsUnit ((k : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝒪[F]).det) :=
    (Matrix.GeneralLinearGroup.det k).isUnit
  have h := (Valuation.integer.integers (valuation F)).isUnit_iff_valuation_eq_one.mp hk
  rw [← h]
  congr 1
  exact (RingHom.map_det (valuation F).integer.subtype _).symm

/-- Left multiplication by an element of `I_α` preserves the Lie parahoric order and the
valuation of the determinant. -/
theorem slice_mul_iff (blk : Fin (m + 1) → ℕ) {k : GL (Fin (m + 1)) F} (hk : k ∈ J0 F blk)
    (x : GL (Fin (m + 1)) F) (c : ValuativeRel.ValueGroupWithZero F) :
    (InOrd blk ((k * x : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) ∧
        valuation F ((k * x : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det =
          c) ↔
      (InOrd blk (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) ∧
        valuation F (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det = c) := by
  have hdet : valuation F ((k * x : GL (Fin (m + 1)) F) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) F).det =
        valuation F (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det := by
    rw [Units.val_mul, Matrix.det_mul, map_mul, valuation_det_of_mem_Kint (J0_le_Kint blk hk),
      one_mul]
  rw [hdet]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · have h' := hk.2.mul h
    rwa [Units.val_mul, ← mul_assoc, Units.inv_mul, one_mul] at h'
  · rw [Units.val_mul]
    exact hk.1.mul h

end LieParahoricSliceTraceVanishing

open LieParahoricSliceTraceVanishing

open Classical in
/-- If an admissible representation of `GL_{m+1}(F)` has no nonzero vector fixed by the
standard parahoric subgroup `I_α`, its character vanishes on the characteristic function of
each determinant slice `{x invertible : InOrd (blkOf α) x, |det x| = |ϖ|^a}` of the Lie
parahoric order. -/
def LieParahoricSliceTraceVanishingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ),
    haveI := LocalFieldTopology.generalLinear_t2Space F (m + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m + 1)
    letI : MeasurableSpace (GeneralLinear (m + 1) F) := borel _
    haveI : BorelSpace (GeneralLinear (m + 1) F) := ⟨rfl⟩
    ∀ (π : 𝒪[F]) (hπ : Irreducible π) (V : Type v) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (GeneralLinear (m + 1) F) V) (hρ : IsAdmissible ρ)
      (μ : Measure (GeneralLinear (m + 1) F)) [μ.IsHaarMeasure] (α : BlockShape (m + 1)),
    Module.finrank ℂ (fixedVectors ρ (rotationParahoric hπ α).toSubgroup) = 0 →
    ∀ (a : ℤ) (f : SchwartzBruhat (GeneralLinear (m + 1) F)),
      (∀ x, f x = if InOrd (blkOf α) (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) ∧
          valuation F (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det = valuation F (π : F) ^ a
        then 1 else 0) →
      Character.distribution μ ρ hρ f = 0

/-- The slice function is left invariant under `I_α`, so the character is the trace of an
endomorphism of the zero space of `I_α`-fixed vectors. -/
theorem lieParahoricSliceTraceVanishing : LieParahoricSliceTraceVanishingStatement.{u, v} := by
  classical
  intro F _ _ _ _ m
  let := LocalFieldTopology.generalLinear_t2Space F (m + 1)
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m + 1)
  let : MeasurableSpace (GeneralLinear (m + 1) F) := borel _
  let : BorelSpace (GeneralLinear (m + 1) F) := ⟨rfl⟩
  intro π hπ V _ _ ρ hρ μ _ α h0 a f hf
  let K := rotationParahoric hπ α
  have hinv : f ∈ TestFunction.biInvariant K.toSubgroup ⊥ := by
    refine ⟨fun k x => ?_, fun l x => ?_⟩
    · rw [hf, hf]
      exact if_congr (slice_mul_iff (blkOf α) k.2 x _) rfl rfl
    · obtain ⟨l, hl⟩ := l
      rw [Subgroup.mem_bot] at hl
      subst hl
      rw [mul_one]
  rw [Character.distribution_eq_fixedVectors μ ρ hρ K hinv]
  let := hρ.2 K
  have hz : ∀ y : fixedVectors ρ K.toSubgroup, y = 0 := finrank_zero_iff_forall_zero.mp h0
  have hsub : Subsingleton (fixedVectors ρ K.toSubgroup) := ⟨fun y z => by rw [hz y, hz z]⟩
  rw [Subsingleton.elim ((integratedActionToFixed μ ρ hρ.1 hinv).comp
    (fixedVectors ρ K.toSubgroup).subtype) 0, map_zero]

end Langlands.BaseChange
