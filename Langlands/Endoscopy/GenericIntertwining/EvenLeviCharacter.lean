import Langlands.Endoscopy.GenericIntertwining.AbelianLeviDisjoint
import Langlands.Endoscopy.GenericIntertwining.ComplexSpecialHull
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenLeviSplit

/-! # The full diagonal character of a complex even orthogonal Borel -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC SelfDualBlocks ClassicalForm Langlands.Weil.Archimedean Langlands.RealReductive
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open Langlands.Analysis.OperatorIdeals
open scoped _root_.Matrix

private theorem character_real_exp (d : ComplexCharacterData) (z : ComplexWeil) (x : ℝ)
    (hz : (z : ℂ) = (Real.exp x : ℂ)) :
    (d.character z : ℂ) = Complex.exp (2 * d.exponent * (x : ℂ)) := by
  have h := Real.exp_pos x
  have hn : (Real.exp x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
  rw [d.character_eq, hz, Complex.norm_real, Real.norm_of_nonneg h.le, div_self hn, one_zpow,
    one_mul, Complex.cpow_def_of_ne_zero hn, ← Complex.ofReal_log h.le, Real.log_exp, mul_comm]

private theorem trace_ofCharacter {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (χ : G →* ℂˣ) (hχ : Continuous χ) (g : G) :
    operatorTrace ((HilbertRepresentation.ofCharacter χ hχ).action g) = (χ g : ℂ) := by
  change operatorTrace ((χ g : ℂ) • ContinuousLinearMap.id ℂ ℂ) = _
  rw [operatorTrace_eq_sum_diagonal (stdOrthonormalBasis ℂ ℂ)]
  simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
    OrthonormalBasis.inner_eq_one, mul_one]
  simp

variable (m : ℕ)

set_option quotPrecheck false
local notation "P" => (evenBorel m).pair
local notation "L" => (P).leviSubgroup
local notation "I" => Index .sp (m + 1)
local notation "E" => evenSO m true ℂ
local notation "M" => Mat .sp (m + 1) ℂ
local notation "U" => GeneralLinear (size .sp (m + 1)) ℂ

theorem evenLevi_diag (g : E) (hg : g ∈ L) : Matrix.IsDiag ((g : U) : M) :=
  fun _ _ h => evenBorel_levi_offDiag m hg h

private theorem commute_evenLevi (x y : L) : x * y = y * x := by
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  change ((x.val : U) : M) * ((y.val : U) : M) = ((y.val : U) : M) * ((x.val : U) : M)
  rw [← (evenLevi_diag m x x.property).diagonal_diag,
    ← (evenLevi_diag m y y.property).diagonal_diag]
  exact (Matrix.commute_diagonal _ _).eq

/-- The diagonal entries on the full Levi, including the positive split factor. -/
def evenLeviUnits : L →* (I → ℂˣ) :=
  diagonalUnits _ (fun _ hg _ _ hxy => evenBorel_levi_offDiag m hg hxy)

def evenLeviCharacter (χ : TorusCharacter (m+1)) : L →* ℂ :=
  (Units.coeHom ℂ).comp ((torusProduct χ (row .sp)).comp (evenLeviUnits m))

private theorem continuous_evenLeviCharacter (χ : TorusCharacter (m+1)) :
    Continuous (evenLeviCharacter m χ) :=
  Units.continuous_val.comp ((continuous_torusProduct χ (row .sp)).comp
    (continuous_diagonalUnits _ _))

private theorem evenLeviUnits_exp (X : (P).splitPart) (i : I) :
    (evenLeviUnits m ((P).splitPartExp X) i : ℂ) = (Real.exp ((X : M) i i).re : ℂ) := by
  let d : I → ℝ := fun j => ((X : M) j j).re
  have hd : (X : M) = Matrix.diagonal fun i => algebraMap ℝ ℂ (d i) := by
    have h := (evenBorel_scalar m X X.property).1.diagonal_diag
    refine h.symm.trans (congrArg Matrix.diagonal (funext fun j => ?_))
    change (X : M) j j = (((X : M) j j).re : ℂ)
    exact Complex.ext rfl (evenBorel_splitPart_im m X j)
  have he := toUnits_splitPartExp_diagonal (evenBorel m) X d hd
  exact (congrArg (fun A : M => A i i) he).trans (Matrix.diagonal_apply_eq _ _)

private theorem evenLeviCharacter_exp (d : Fin (m+1) → ComplexCharacterData) (X : (P).splitPart) :
    evenLeviCharacter m (dataCharacter d) ((P).splitPartExp X) =
      Complex.exp (evenExponent m d X) := by
  change ((∏ i, (d i).character (evenLeviUnits m ((P).splitPartExp X) (row .sp i)) : ℂˣ) : ℂ) =
    Complex.exp (∑ i, 2 * (d i).exponent * (X : M) (row .sp i) (row .sp i))
  rw [Complex.exp_sum, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [character_real_exp _ _ _ (evenLeviUnits_exp m X (row .sp i))]
  have he (j : I) : (((X : M) j j).re : ℂ) = (X : M) j j :=
    Complex.ext rfl (evenBorel_splitPart_im m X j).symm
  rw [he]

private abbrev inducingRep (d : Fin (m+1) → ComplexCharacterData) :=
  HilbertRepresentation.ofCharacter (evenInducing m (dataCharacter d)) (continuous_evenInducing m _)

private theorem evenLeviCharacter_trace (d : Fin (m+1) → ComplexCharacterData) (x : L) :
    Complex.exp (evenExponent m d ((P).splitCoord x)) *
      operatorTrace ((inducingRep m d).action ((P).zeroLeviPart x)) =
      evenLeviCharacter m (dataCharacter d) x := by
  let b : L := ⟨(P).zeroLeviPart x, (P).zeroLeviSubgroup_le_leviSubgroup ((P).zeroLeviPart x).2⟩
  have he : b * (P).splitPartExp ((P).splitCoord x) = x :=
    Subtype.ext ((P).zeroLeviPart_mul_splitPartExp x)
  rw [← evenLeviCharacter_exp, mul_comm]
  unfold inducingRep
  rw [trace_ofCharacter]
  exact (map_mul (evenLeviCharacter m (dataCharacter d)) b _).symm.trans
    (congrArg (evenLeviCharacter m (dataCharacter d)) he)

set_option maxHeartbeats 1600000 in
theorem evenLeviCharacter_conjugate (d d' : Fin (m+1) → ComplexCharacterData)
    (hd : IsUnitary (dataCharacter d)) (hd' : IsUnitary (dataCharacter d'))
    (he : (evenPrincipalSeries m d).IsEquivalent (evenPrincipalSeries m d')) :
    ∃ g : E, ∀ x : L, ∃ y : L, (y : E) = g * (x : E) * g⁻¹ ∧
      evenLeviCharacter m (dataCharacter d) y = evenLeviCharacter m (dataCharacter d') x := by
  rw [evenPrincipalSeries_eq_fullBorel, evenPrincipalSeries_eq_fullBorel] at he
  have : FiniteDimensional ℂ (inducingRep m d).Space := inferInstanceAs (FiniteDimensional ℂ ℂ)
  have : FiniteDimensional ℂ (inducingRep m d').Space := inferInstanceAs (FiniteDimensional ℂ ℂ)
  have : Nontrivial (inducingRep m d).Space := inferInstanceAs (Nontrivial ℂ)
  exact (evenFullBorel m).conjugate_inducing_characters (specialFull_connected m)
    (commute_evenLevi m) (inducingRep m d) (inducingRep m d') (evenExponent m d) (evenExponent m d')
    (evenLeviCharacter m (dataCharacter d)) (evenLeviCharacter m (dataCharacter d'))
    (evenLeviCharacter_trace m d) (evenLeviCharacter_trace m d')
    (isUnitary_ofCharacter_of_norm_eq_one _ _ fun _ => norm_torusProduct hd _ _)
    (isUnitary_ofCharacter_of_norm_eq_one _ _ fun _ => norm_torusProduct hd' _ _)
    he (continuous_evenLeviCharacter m _) (continuous_evenLeviCharacter m _)

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
