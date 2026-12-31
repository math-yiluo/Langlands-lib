import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCenteredData

/-! # The norm twist on the standard matrix and the adjoint weight spaces -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Weil.Archimedean ClassicalTits ClassicalWeight
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open Langlands.Archimedean (characterOfParams)
open ClassicalAdjoint ClassicalPinned ArchimedeanFactors LiftScalar
open ArchimedeanClassical.RelativeGrading
open scoped _root_.Matrix Classical

namespace ArchimedeanFactors

theorem normShift_value (s : ℂ) (d : ComplexCharacterData) (z : ComplexWeil) :
    ((Langlands.Archimedean.ComplexBlock.twist s d).character z : ℂ) = (d.character z : ℂ) *
      (((complexNorm z : ℝˣ) : ℝ) : ℂ) ^ s := by
  rw [ComplexClassical.character_eq_complexNorm, ComplexClassical.character_eq_complexNorm,
    mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (complexNorm z).ne_zero)]
  rfl

private def encodeComplex (d : ComplexCharacterData) : ℕ+ × (ComplexWeil →* ℂ) :=
  (1, (Units.coeHom ℂ).comp d.character.toMonoidHom)

private theorem encodeComplex_inj : Function.Injective encodeComplex := by
  intro d e he
  have hv (z : ComplexWeil) : (d.character z : ℂ) = (e.character z : ℂ) :=
    DFunLike.congr_fun (congrArg Prod.snd he) z
  have hw : d.weight = e.weight := by
    apply SmoothModel.Wall.Position.weight_of_values
    intro z hz
    rw [hv, e.character_eq, hz]
    simp
  have hs : d.exponent = e.exponent := (exponent_eq_iff _ _).mpr fun t =>
    (hv _).trans (radialUnit_value _ t)
  have hc : d.character = e.character := DFunLike.ext _ _ fun z => Units.ext (hv z)
  cases d
  cases e
  congr

private theorem eval_encode (ds : List ComplexCharacterData) (t : ℝ) (w : ComplexWeil) :
    GradedTrace.eval (ds.map encodeComplex) t w =
      (t : ℂ) * (ds.map fun d => (d.character w : ℂ)).sum := by
  induction ds with
  | nil => simp [GradedTrace.eval]
  | cons d ds ih =>
    simp only [GradedTrace.eval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_add]
    change (t : ℂ) ^ 1 * (d.character w : ℂ) + _ = _
    rw [pow_one]

theorem perm_of_complex_trace {ds es : List ComplexCharacterData}
    (h : ∀ z : ComplexWeil, (ds.map fun d => (d.character z : ℂ)).sum =
      (es.map fun d => (d.character z : ℂ)).sum) : ds.Perm es := by
  have he : (ds.map id).Perm (es.map id) :=
    GradedTrace.map_perm encodeComplex encodeComplex
      (fun t w => by rw [eval_encode, eval_encode, h]) (fun _ _ _ _ he => encodeComplex_inj he)
  simpa using he

end ArchimedeanFactors

variable {n : ℕ} {κ : Kind} {C : Levi κ n}

namespace ComplexClassical

variable (C) (χ : TorusCharacter n)

theorem torusAdjoint_diag (w : ComplexWeil) : (torusAdjoint C χ).toFun w |>.val.IsDiag := by
  intro i j hij
  change (glParameter (dualCharacters κ χ) w).val i j = 0
  rw [coe_glParameter, Matrix.diagonal_apply_ne _ hij]

private theorem triangular (w : ComplexWeil) : ((torusAdjoint C χ).toFun w).val.IsUpperTriangular :=
  fun _ _ hij => torusAdjoint_diag C χ w (ne_of_gt hij)

private theorem diagUnit_eq (w : ComplexWeil) :
    diagUnit (triangular C χ w) = torusValue χ w := by
  funext i
  apply Units.ext
  change (glParameter (dualCharacters κ χ) w).val (low i) (low i) = (χ i w : ℂ)
  rw [coe_glParameter, Matrix.diagonal_apply_eq, dualCharacters_low]

theorem torusAdjoint_triangularAt (w : ComplexWeil) :
    (torusAdjoint C χ).TriangularAt w (torusValue χ w) := by
  refine ⟨1, (group κ n).one_mem, AntiForm.blocks_one _, ?_⟩
  rw [inv_one, one_mul, mul_one]
  exact ⟨triangular C χ w, diagUnit_eq C χ w⟩

theorem torusAdjoint_entry (w : ComplexWeil) (i : Fin (size κ n)) :
    ((torusAdjoint C χ).toFun w).val i i =
      ((torusOf (torusValue χ w) (weight κ n i)).toMul : ℂ) := by
  rw [diagonal_torus ((torusAdjoint C χ).dual w) (triangular C χ w), diagUnit_eq]

end ComplexClassical

namespace ArchimedeanClassical.PinnedPath

open ComplexClassical SmoothModel SmoothModel.WeylLift

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) ℂ)]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) ℂ) G}
  {P Q U : ParabolicPair R} {E : Type*} [RCLike E]
  {C' C'' : Levi κ n} {p q : Signed n} {F : Frame κ n E G}
  {a : WeylLift P Q} {b : WeylLift Q U} {w : WeylLift P U}
  (Z : PinnedPath C C' C'' p q F a b w) (d : Fin n → ComplexCharacterData)

local notation "s₀" => shift Z complexDegree (torusExponent P d)
local notation "χ" => dataCharacter d
local notation "χ₀" => dataCharacter (centeredData Z d)

/-- Norm character of the removed exponent on each restricted weight. -/
def outerCharacter (β : Weight n) : ComplexWeil →ₜ* ℂˣ := (characterOfParams 0 (s₀ β)).character

theorem outerCharacter_value (β : Weight n) (z : ComplexWeil) :
    (Z.outerCharacter d β z : ℂ) = (((complexNorm z : ℝˣ) : ℝ) : ℂ) ^ (s₀ β) := by
  rw [outerCharacter, character_eq_complexNorm]
  change _ ^ (0 : ℤ) * _ = _
  rw [zpow_zero, one_mul]
  rfl

theorem centered_torus (α : Lattice n) (z : ComplexWeil) :
    ((torusOf (torusValue χ z) α).toMul : ℂ) =
      (Z.outerCharacter d (restrict C α) z : ℂ) * ((torusOf (torusValue χ₀ z) α).toMul : ℂ) := by
  let r : ℂ := (((complexNorm z : ℝˣ) : ℝ) : ℂ)
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (complexNorm z).ne_zero
  rw [outerCharacter_value, torusOf_toMul, torusOf_toMul]
  have hsum : α = ∑ i, α i • ClassicalTits.axis i := by
    ext i
    simp [Finset.sum_apply, ClassicalTits.axis, Pi.single_apply]
  have hpow : r ^ (s₀ (restrict C α)) =
      ∏ i, (r ^ (s₀ (restrict C (ClassicalTits.axis i)))) ^ α i := by
    conv_lhs => rw [hsum, map_sum, map_sum]
    simp only [map_zsmul]
    simp only [zsmul_eq_mul, ← Complex.cpow_int_mul]
    generalize (Finset.univ : Finset (Fin n)) = I
    induction I using Finset.induction_on with
    | empty => simp
    | @insert i I hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi,
        Complex.cpow_add _ _ hr, ih]
  rw [hpow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change ((d i).character z : ℂ) ^ α i = _ * ((Z.centeredData d i).character z : ℂ) ^ α i
  rw [Z.centeredData_recover d, mul_zpow, mul_comm]

theorem centered_matrix (z : ComplexWeil) :
    ((torusAdjoint C χ).toFun z).val = twistDiagonal C (Z.outerCharacter d) z *
      ((torusAdjoint C χ₀).toFun z).val := by
  ext i j
  rw [twistDiagonal, Matrix.diagonal_mul]
  by_cases hij : i = j
  · subst j
    rw [torusAdjoint_entry, torusAdjoint_entry, centered_torus Z d]
  · rw [torusAdjoint_diag C χ z hij, torusAdjoint_diag C χ₀ z hij, mul_zero]

private theorem sum_shift (l : List ComplexCharacterData) (z : ComplexWeil) (s : ℂ) :
    ((l.map (Langlands.Archimedean.ComplexBlock.twist s)).map fun c => (c.character z : ℂ)).sum =
      (l.map fun c => (c.character z : ℂ)).sum * (((complexNorm z : ℝˣ) : ℝ) : ℂ) ^ s := by
  induction l with
  | nil => simp
  | cons c l ih => simp only [List.map_cons, List.sum_cons, normShift_value, add_mul, ih]

set_option maxHeartbeats 1000000 in
theorem centered_blocks (H : Paths C C' C'' p q) (ht : Twist.split.Fits C)
    (hu : IsUnitary χ) (hu₀ : IsUnitary χ₀) {β : Weight n} (hβ : β ∈ H.P.P₁) :
    (complexModelAt (P := H.P) Z.hL (le_of_eq H.weights.first) ht (torusAdjoint C χ)
      (torusAdjoint_bounded C hu) β).blocks.Perm
    ((complexModelAt (P := H.P) Z.hL (le_of_eq H.weights.first) ht (torusAdjoint C χ₀)
      (torusAdjoint_bounded C hu₀) β).blocks.map (Langlands.Archimedean.ComplexBlock.twist (s₀ β))) := by
  apply perm_of_complex_trace
  intro z
  rw [sum_shift, complex_trace_weight (P := H.P) Z.hL (le_of_eq H.weights.first) ht
      (torusAdjoint C χ) (torusAdjoint_bounded C hu) hβ (torusAdjoint_triangularAt C χ z),
    complex_trace_weight (P := H.P) Z.hL (le_of_eq H.weights.first) ht
      (torusAdjoint C χ₀) (torusAdjoint_bounded C hu₀) hβ (torusAdjoint_triangularAt C χ₀ z), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro α hα
  have he : restrict C α = β := (Finset.mem_filter.mp hα).2
  rw [centered_torus Z d, he, outerCharacter_value, mul_comm]

end ArchimedeanClassical.PinnedPath
end Langlands.Endoscopy.GenericIntertwining
