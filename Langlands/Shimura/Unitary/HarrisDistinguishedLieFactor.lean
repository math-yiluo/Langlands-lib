import Langlands.Representation.Archimedean.SpecialLinearCasimir
import Langlands.Representation.Archimedean.SpecialUnitaryRegularCohomologyStatement
import Langlands.Shimura.Unitary.HarrisArchimedeanPair

/-! # The distinguished derived Lie factor of the Harris group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open LieAlgebra.SpecialLinear (sl)
open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type*} [DecidableEq I] (d : I)

/-- The trace-zero matrices at `d`, with zero matrix at every other place and zero
similitude coordinate. -/
def harrisDistinguishedLie : sl (Fin n) ℂ →ₗ⁅ℂ⁆ HarrisLieAlgebra n I where
  toFun X := HarrisLieAlgebra.mk 0 (Pi.single d (X : Matrix (Fin n) (Fin n) ℂ))
  map_add' X Y := by
    apply HarrisLieAlgebra.ext
    · change (0 : ℂ) = 0 + 0
      simp
    · change Pi.single (M := fun _ => Matrix (Fin n) (Fin n) ℂ) d (↑X + ↑Y) =
        Pi.single d ↑X + Pi.single d ↑Y
      exact Pi.single_add _ _ _
  map_smul' c X := by
    apply HarrisLieAlgebra.ext
    · change (0 : ℂ) = c • (0 : ℂ)
      simp
    · change Pi.single (M := fun _ => Matrix (Fin n) (Fin n) ℂ) d (c • ↑X) =
        c • Pi.single d ↑X
      exact Pi.single_smul' _ _ _
  map_lie' {X Y} := by
    apply HarrisLieAlgebra.ext
    · change (0 : ℂ) = 0 * 0 - 0 * 0
      simp
    · funext i
      simp only [HarrisLieAlgebra.matrices_lie, HarrisLieAlgebra.matrices_mk,
        LieAlgebra.SpecialLinear.sl_bracket, Pi.sub_apply, Pi.mul_apply]
      by_cases hi : i = d
      · subst i
        simp
      · simp [Pi.single_eq_of_ne hi]

@[simp] theorem harrisDistinguishedLie_factor (X : sl (Fin n) ℂ) :
    (harrisDistinguishedLie d X).factor = 0 := rfl

@[simp] theorem harrisDistinguishedLie_matrices (X : sl (Fin n) ℂ) :
    (harrisDistinguishedLie d X).matrices = Pi.single d (X : Matrix (Fin n) (Fin n) ℂ) := rfl

theorem harrisDistinguishedLie_injective : Function.Injective (harrisDistinguishedLie (n := n) d) := by
  intro X Y h
  apply Subtype.ext
  simpa using congrArg (fun z : HarrisLieAlgebra n I => z.matrices d) h

/-- The intersection of `𝔨` with the distinguished derived factor is the block-diagonal
trace-zero Lie algebra for `SU(n - 1, 1)`. -/
@[simp] theorem harrisDistinguishedLie_mem_kAlgebra (X : sl (Fin n) ℂ) :
    harrisDistinguishedLie d X ∈ harrisKAlgebra n I d ↔ X ∈ specialUnitaryCompactLie n (n - 1) := by
  change (harrisDistinguishedLie d X).matrices d * signatureMatrix n (n - 1) =
      signatureMatrix n (n - 1) * (harrisDistinguishedLie d X).matrices d ↔
    (X : Matrix (Fin n) (Fin n) ℂ) * signatureMatrix n (n - 1) =
      signatureMatrix n (n - 1) * (X : Matrix (Fin n) (Fin n) ℂ)
  simp

/-- Taking the traceless component at `d` changes a Harris Lie algebra element by an element
of `𝔨`. -/
theorem sub_harrisDistinguishedLie_slProjection_mem (x : HarrisLieAlgebra n I) :
    x - harrisDistinguishedLie d (slProjection ℂ (Fin n) (x.matrices d)) ∈ harrisKAlgebra n I d := by
  change (x - _).matrices d * signatureMatrix n (n - 1) =
    signatureMatrix n (n - 1) * (x - _).matrices d
  simp [sub_sub_cancel]

/-- The adjoint action of the full Harris Lie algebra on the distinguished derived factor
factors through the trace-zero component at `d`. -/
theorem lie_harrisDistinguishedLie (x : HarrisLieAlgebra n I) (Y : sl (Fin n) ℂ) :
    ⁅x, harrisDistinguishedLie d Y⁆ =
      harrisDistinguishedLie d ⁅slProjection ℂ (Fin n) (x.matrices d), Y⁆ := by
  apply HarrisLieAlgebra.ext
  · change x.factor * 0 - 0 * x.factor = 0
    simp
  · funext i
    simp only [HarrisLieAlgebra.matrices_lie, harrisDistinguishedLie_matrices, Pi.sub_apply,
      Pi.mul_apply]
    by_cases hi : i = d
    · subst i
      rw [Pi.single_eq_same, Pi.single_eq_same, LieAlgebra.SpecialLinear.sl_bracket,
        val_slProjection, sub_mul, mul_sub]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      abel
    · simp [Pi.single_eq_of_ne hi]

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  (π : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ M) {q : ℕ}

/-- Restriction of an alternating cochain to the distinguished trace-zero matrices. -/
def harrisRestrictCochain (f : HarrisLieAlgebra n I [⋀^Fin q]→ₗ[ℂ] M) :
    sl (Fin n) ℂ [⋀^Fin q]→ₗ[ℂ] M :=
  f.compLinearMap (harrisDistinguishedLie d).toLinearMap

@[simp] theorem harrisRestrictCochain_apply (f : HarrisLieAlgebra n I [⋀^Fin q]→ₗ[ℂ] M)
    (x : Fin q → sl (Fin n) ℂ) :
    harrisRestrictCochain d f x = f (fun j => harrisDistinguishedLie d (x j)) := rfl

/-- A Harris relative cochain restricts to a relative cochain for the distinguished pair of
Lie algebras. -/
theorem harrisRestrictCochain_mem {f : HarrisLieAlgebra n I [⋀^Fin q]→ₗ[ℂ] M}
    (hf : f ∈ relativeCochains π (harrisKAlgebra n I d) q) :
    harrisRestrictCochain d f ∈ relativeCochains (π.comp (harrisDistinguishedLie d))
      (specialUnitaryCompactLie n (n - 1)) q := by
  rw [mem_relativeCochains_iff] at hf ⊢
  refine ⟨fun x j hj => hf.1 _ j ((harrisDistinguishedLie_mem_kAlgebra d _).2 hj), ?_⟩
  intro Y hY x
  simp only [harrisRestrictCochain_apply, LieHom.comp_apply]
  rw [hf.2 _ ((harrisDistinguishedLie_mem_kAlgebra d _).2 hY)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← (harrisDistinguishedLie d).map_lie]
  exact congrArg f (Function.comp_update (harrisDistinguishedLie d) x j ⁅Y, x j⁆).symm

/-- Restricting an alternating cochain along the inclusion commutes with the
Chevalley–Eilenberg differential. -/
theorem harrisRestrictCochain_differential (f : HarrisLieAlgebra n I [⋀^Fin q]→ₗ[ℂ] M)
    (x : Fin (q + 1) → sl (Fin n) ℂ) :
    chevalleyEilenbergDifferential (π.comp (harrisDistinguishedLie d)) q
        (harrisRestrictCochain d f) x =
      chevalleyEilenbergDifferential π q f (fun j => harrisDistinguishedLie d (x j)) := by
  simp only [chevalleyEilenbergDifferential_apply, LieHom.comp_apply, harrisRestrictCochain_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← (harrisDistinguishedLie d).map_lie]
  exact congrArg (fun y => (-1 : ℤ) ^ (j : ℕ) • f y)
    (Function.comp_update (harrisDistinguishedLie d) (Fin.removeNth j x) k ⁅x k.castSucc, x j⁆)

/-- The values on the distinguished factor determine a relative cochain. Each argument can
be replaced by its trace-zero component at `d` since the difference lies in `𝔨`. -/
theorem harrisRestrictCochain_eq_zero_iff {f : HarrisLieAlgebra n I [⋀^Fin q]→ₗ[ℂ] M}
    (hf : f ∈ relativeCochains π (harrisKAlgebra n I d) q) :
    harrisRestrictCochain d f = 0 ↔ f = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, harrisRestrictCochain]⟩
  rw [mem_relativeCochains_iff] at hf
  ext x
  let y (j : Fin q) := slProjection ℂ (Fin n) ((x j).matrices d)
  let z (j : Fin q) := harrisDistinguishedLie d (y j)
  have hrepl : ∀ s : Finset (Fin q), f (s.piecewise x z) = f z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.piecewise_insert, ← sub_add_cancel (x j) (z j), AlternatingMap.map_update_add]
      have hz : (s.piecewise x z) j = z j := Finset.piecewise_eq_of_notMem _ _ _ hj
      rw [hf.1 _ j (by rw [Function.update_self]; exact sub_harrisDistinguishedLie_slProjection_mem d _),
        zero_add, ← hz, Function.update_eq_self, ih]
  change f x = 0
  calc
    f x = f z := by simpa using hrepl Finset.univ
    _ = 0 := by simpa [z] using AlternatingMap.congr_fun h y

end Langlands.Shimura
