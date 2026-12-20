import Langlands.Endoscopy.Real.ProductGlobalization
import Langlands.Group.GL.UpperBruhatCells
import Langlands.BaseChange.TwistedCharacter.MatrixSemisimplicity

/-! # Diagonal parameters for the finite local prescription -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Parameter Parameter.GlobalGL Global Global.CompletionPadic LocalFactor.RankOne
  GeneralLinear

universe u
variable {K : Type u} [Field K] [NumberField K] (v : FinitePlace K) (e : RecAt v)

/-- Arithmetic normalization on the unit group with its completion topology. -/
def artinHom : WeilAt v →ₜ* (FiniteCompletion K v)ˣ where
  toFun := artin v e
  map_one' := by unfold artin; rw [map_one, inv_one]
  map_mul' x y := by unfold artin; rw [map_mul, mul_inv]
  continuous_toFun := by
    unfold artin
    apply Continuous.inv
    have he := congrArg (fun t : TopologicalSpace (v.adicCompletion K) =>
      letI := t
      (inferInstance : TopologicalSpace (v.adicCompletion K)ˣ)) (completion_topology_eq v)
    let := (padicField v).canonicalTopologicalData.topology
    have hc := (reciprocityUnits (padicField v) e).continuous
    convert hc using 1

theorem artin_surjective : Function.Surjective (artin v e) := by
  let := (padicField v).canonicalTopologicalData.topology
  intro x
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (e.symm x⁻¹)
  refine ⟨w, ?_⟩
  change (e (QuotientGroup.mk w))⁻¹ = x
  rw [hw, e.apply_symm_apply, inv_inv]

variable {v} {n : ℕ} (χ : Fin n → Quasi v)

/-- The diagonal Weil representation extended trivially on the Deligne factor. -/
def diagonalHom : LHom .nonarchimedean (WeilAt v) n :=
  (Iwasawa.diagonalUnits.comp (MonoidHom.pi fun i =>
    ((χ i).comp (artinHom v e)).toMonoidHom)).comp (weilProj .nonarchimedean (WeilAt v))

theorem diagonalHom_apply (w : WeilAt v) (d : SL₂) :
    (diagonalHom e χ (w, d)).val = Matrix.diagonal fun i => (χ i (artin v e w) : ℂ) := rfl

theorem isL_diagonalHom : IsL (diagonalHom e χ) := by
  refine ⟨fun w => BaseChange.isSemisimple_toLin'_diagonal
    (fun i => (χ i (artin v e w) : ℂ)), ?_, ?_⟩
  · exact (continuous_diagonalUnits n (K := ℂ)).comp
      (continuous_pi fun i => ((χ i).comp (artinHom v e)).continuous)
  · intro i j
    refine ⟨MvPolynomial.C ((1 : Matrix (Fin n) (Fin n) ℂ) i j), fun d => ?_⟩
    change (diagonalHom e χ ((1 : WeilAt v), d)).val i j = _
    rw [diagonalHom_apply, MvPolynomial.eval_C]
    simp [artin]

def diagonalRep : LRep .nonarchimedean (WeilAt v) n :=
  ⟨diagonalHom e χ, isL_diagonalHom e χ⟩

theorem diagonalRep_apply (w : WeilAt v) (d : SL₂) :
    ((diagonalRep e χ).val (w, d)).val =
      Matrix.diagonal fun i => (χ i (artin v e w) : ℂ) := rfl

theorem diagonalRep_perm (σ : Equiv.Perm (Fin n)) :
    lClassOf (diagonalRep e (χ ∘ σ)) = lClassOf (diagonalRep e χ) := by
  apply Quotient.sound
  refine ⟨permutation n ℂ σ, ?_⟩
  rintro ⟨w, d⟩
  change permutation n ℂ σ * Iwasawa.diagonalUnits (fun i => χ (σ i) (artin v e w)) =
    Iwasawa.diagonalUnits (fun i => χ i (artin v e w)) * permutation n ℂ σ
  rw [permutation_mul_diagonalUnits]
  simp

theorem diagonalRep_det (w : WeilAt v) (d : SL₂) :
    ((diagonalRep e χ).val (w, d)).val.det = ∏ i, (χ i (artin v e w) : ℂ) := by
  rw [diagonalRep_apply, Matrix.det_diagonal]

theorem eq_diagonalRep {ρ : LRep .nonarchimedean (WeilAt v) n}
    (h : ∀ (w : WeilAt v) (d : SL₂), (ρ.val (w, d)).val =
      Matrix.diagonal fun i => (χ i (artin v e w) : ℂ)) : ρ = diagonalRep e χ := by
  apply Subtype.ext
  apply MonoidHom.ext
  rintro ⟨w, d⟩
  exact Units.ext (h w d)

variable [NumberField.IsTotallyReal K] {s : Shape} {H : Setting s K}

/-- A version of the finite prescription using only classes and base characters. -/
theorem finiteCondition_iff (g : Lift H) (v : FinitePlace K) :
    FiniteCondition g v ↔
      ∃ ξ : ∀ i : s.I, Fin (s.rank i) → Quasi v,
        (∀ i, lClassOf (diagonalRep (H.recMap v) (ξ i)) = H.finite v _ (g.row i) ∧
          ∀ x, g.det i (finiteClassInclusion K v x) = ∏ j, ξ i j x) ∧
        {a : (i : s.I) × Fin (s.rank i) | ¬ Unramified (ξ a.1 a.2)}.Subsingleton ∧
        (v ∉ g.exceptional → ∀ i j, Unramified (ξ i j)) := by
  constructor
  · rintro ⟨ξ, h, hξ⟩
    refine ⟨ξ, fun i => ?_, hξ⟩
    obtain ⟨ρ, hc, hd, hp⟩ := h i
    rw [eq_diagonalRep (H.recMap v) (ξ i) hd] at hc
    exact ⟨hc, hp⟩
  · rintro ⟨ξ, h, hξ⟩
    exact ⟨ξ, fun i => ⟨diagonalRep (H.recMap v) (ξ i), (h i).1,
      diagonalRep_apply _ _, (h i).2⟩, hξ⟩

end Langlands.Endoscopy.Real.ProductGlobalization
