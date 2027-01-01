import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergBlocks
import Langlands.Representation.Archimedean.GLCentralNegOne
import Langlands.Representation.Archimedean.ComplexPermutationSwap

/-! # Compact scalar matrices on the complex general linear factors -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open Langlands.RealReductive Langlands.Archimedean Langlands.GeneralLinear
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open ComplexClassical ArchimedeanGLFactor
open scoped _root_.Matrix _root_.Matrix.Norms.Operator

universe w

variable {n : ℕ} {τ : HilbertRepresentation.{0,w} (GL (Fin n) ℂ)}
  {χ : TorusCharacter n} {z : ℂˣ} {g : GL (Fin n) ℂ}

/-- The scalar character obtained by restricting the torus data to the center. -/
def glCentralCharacter (χ : TorusCharacter n) : ℂˣ →ₜ* ℂ where
  toFun z := ∏ i, (χ i z : ℂ)
  map_one' := by simp
  map_mul' x y := by simp [Finset.prod_mul_distrib]
  continuous_toFun := by fun_prop

private theorem scalar_comm (hg : g.val = Matrix.diagonal (fun _ => (z : ℂ)))
    (a : GL (Fin n) ℂ) : g * a = a * g := by
  apply Units.ext
  change g.val * a.val = a.val * g.val
  rw [hg]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

private theorem scalar_compact (hz : ‖(z : ℂ)‖ = 1)
    (hg : g.val = Matrix.diagonal (fun _ => (z : ℂ))) : g ∈ unitaryCompact ℂ n := by
  change g.val ∈ Matrix.unitaryGroup (Fin n) ℂ
  rw [hg, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  change (z : ℂ) * star (z : ℂ) = 1
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  simp

private theorem standard_scalar {ds : List ComplexCharacterData} (hd : ds.length = n)
    (hz : ‖(z : ℂ)‖ = 1) (hg : g.val = Matrix.diagonal (fun _ => (z : ℂ)))
    (f : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n)) :
    Whittaker.rightTranslation ℂ (GL (Fin n) ℂ) g f.val =
      (∏ i : Fin n, ((ds.get (Fin.cast hd.symm i)).character z : ℂ)) • f.val := by
  have hc : principalSeriesCharacter ℂ n (complexPositionCharacter ds) (fun _ => z) =
      ∏ i : Fin n, ((ds.get (Fin.cast hd.symm i)).character z : ℂ) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [ComplexPermutation.complexPositionCharacter_eq_get _ _ (hd.symm ▸ i.isLt), hz]
    simp
  have he : (Iwasawa.diagonalUnits (fun _ : Fin n => z) : GL (Fin n) ℂ) = g :=
    Units.ext hg.symm
  funext a
  have hf := f.property.1.2 (fun _ => z) 1 a
  rw [he, hc, OneMemClass.coe_one, mul_one, scalar_comm hg] at hf
  exact hf

set_option backward.isDefEq.respectTransparency false in
/-- The compact central character is the product of all the coordinate characters. -/
theorem gl_compact_scalar (hi : τ.IsIrreducible) (hχ : IsGLCharacterParameter τ χ)
    (hz : ‖(z : ℂ)‖ = 1) (hg : g.val = Matrix.diagonal (fun _ => (z : ℂ))) :
    τ.action g = glCentralCharacter χ z • 1 := by
  obtain ⟨ds,hd,⟨b,_,⟨e,he,_⟩,_,_,A,hA,hK⟩,_,rfl⟩ := hχ
  obtain ⟨f,hf⟩ : ∃ f, A f ≠ 0 := by
    by_contra! h
    exact hA (LinearMap.ext h)
  let c := ∏ i : Fin n, ((ds.get (Fin.cast hd.symm i)).character z : ℂ)
  let v := e.symm (A f)
  refine eq_smul_one_of_isTopologicallyIrreducible hi (scalar_comm hg) (v₀ := v.val) ?_ ?_
  · intro hv
    apply hf
    have hv' : v = 0 := Subtype.ext hv
    simpa [v] using congrArg e hv'
  let k : unitaryCompact ℂ n := ⟨g,scalar_compact hz hg⟩
  obtain ⟨ht,ht'⟩ := hK.1 k f
  have htf : (⟨_,ht⟩ : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n)) =
      c • f := Subtype.ext (standard_scalar hd hz hg f)
  rw [htf, map_smul] at ht'
  obtain ⟨hu,hu'⟩ := he k v
  have huv : (⟨_,hu⟩ : kFiniteSmoothVectors (matrixModel ℂ n) τ.action (unitaryCompact ℂ n)) =
      c • v := by
    apply e.injective
    apply Subtype.ext
    rw [hu', map_smul, show e v = A f from e.apply_symm_apply _, ht']
    let u : Matrix.unitaryGroup (Fin n) ℂ := ⟨g.val,k.property⟩
    have huk : Unitary.toUnits u = k.val := Units.ext rfl
    change _ = Whittaker.rightTranslation ℂ (GL (Fin n) ℂ) (Unitary.toUnits u) (A f).val
    rw [huk]
  exact congrArg Subtype.val huv

/-- The compact scalar formula on a block of width at most one. -/
theorem glLineAction (hi : τ.IsIrreducible) (hχ : IsGLCharacterParameter τ χ)
    (hs : Subsingleton (Fin n)) : GLLineAction τ χ := by
  intro x z hz g hg v
  rw [gl_compact_scalar hi hχ hz hg]
  change (∏ i, (χ i z : ℂ)) • v = _
  rw [Fintype.prod_eq_single x (fun y h => (h (hs.elim y x)).elim)]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
