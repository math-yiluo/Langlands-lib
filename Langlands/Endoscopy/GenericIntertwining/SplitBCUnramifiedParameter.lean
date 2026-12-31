import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockPairs
import Langlands.Endoscopy.Classical.TitsSplitBC
import Langlands.Weil.Local.DegreeCharacters
import Langlands.Group.GL.UpperBruhatCells
import Langlands.BaseChange.TwistedCharacter.MatrixSemisimplicity

/-! # Unramified parameters of the standard Levi subgroups of `Sp_{2n}` and `SO_{2n+1}`

For `t ∈ (ℂˣ)^n` and the cuts `c` of `G_n = SplitBC.points b n F` over a `p`-adic field `F`,
`SplitBC.unramifiedLeviParameter F b c t` gives the weight spaces `X χ` of the standard
representation of the dual group at the unramified parameter with Satake parameter `t`. They
are the arguments of `ArthurNormalization.BlockPairs` for the Levi datum `BC.level b c`.

* `unramifiedWeilCharacter F z` is the unramified character `w ↦ z^{deg w}` of the model
  `ClassicalReflection.Tower.base F` of `W_F`, where `deg` is the base degree
  `CommonClosureSpectral.baseDegree`. Its value at an element of degree `1`, such as a
  geometric Frobenius, is `z` (`unramifiedWeilCharacter_degree_one`).
* `unramifiedDiagonalRep F z` is the L-parameter `⊕_i unr(z_i)` of `W_F × SL₂` in diagonal
  matrix form. It is trivial on `SL₂`.
* `unramifiedWeightEigenvalues b c t χ` lists the Frobenius eigenvalues of the weight space
  `X χ`: `t_i` for the coordinates `i` with `restrict (axis i) = χ`, `t_i⁻¹` for those with
  `restrict (-axis i) = χ`, and `1` for `χ = 0` when `G = Sp_{2n}`. In the latter case the
  dual group is `SO_{2n+1}`, whose standard representation has a zero weight.
* `unramifiedLeviParameter F b c t χ` is the diagonal parameter of these eigenvalues.

On the weight `restrict (axis i)` of a general linear block of `M` (`c.start k ≤ i < k`) this
is `⊕_{j ∈ block} unr(t_j)`, the L-parameter of the unramified representation of
`GL_{width k}` with Satake parameter `(t_j)_j`. On the weight `restrict (-axis i)` it is the
dual, and on the zero weight it is `⊕_{j ≥ c.last} (unr(t_j) ⊕ unr(t_j⁻¹))`, with one more
trivial line for `Sp_{2n}`. This is the pattern of `SplitBC.IsTemperedLeviParameter`.
-/

noncomputable section

namespace Langlands.Endoscopy.SplitBC

open _root_.Langlands.Endoscopy.Parameter _root_.Langlands.Endoscopy.Parameter.LocalKind
open _root_.Langlands.Endoscopy.GenericIntertwining
open _root_.Langlands.Endoscopy.GenericIntertwining.ClassicalWeight
open _root_.Langlands.Endoscopy.ClassicalTits
open _root_.Langlands.LocalFactor.CommonClosure
open scoped Classical

universe u

variable {p : ℕ} [Fact p.Prime]

/-- The unramified character `w ↦ z^{deg w}` of the model `ClassicalReflection.Tower.base F` of
the Weil group `W_F`, through the base degree `CommonClosureSpectral.baseDegree`. It takes the
value `z` at every element of degree `1` (`unramifiedWeilCharacter_degree_one`), for instance at
the geometric Frobenius `Weil.Local.localGeometricFrobenius F`. -/
def unramifiedWeilCharacter (F : PadicField.{u} p) (z : ℂˣ) :
    ClassicalReflection.Tower.base F →ₜ* ℂˣ :=
  _root_.Langlands.Weil.Local.unramifiedCharacter
    (_root_.Langlands.LocalFactor.CommonClosureSpectral.baseDegree F
      (_root_.Langlands.LocalFactor.NonabelianSystem.DeligneHenniart.baseExtension F)) z

/-- The unramified character `unr(z)` takes the value `z` at every element of the Weil group of
degree `1`. -/
theorem unramifiedWeilCharacter_degree_one (F : PadicField.{u} p) (z : ℂˣ)
    {w : ClassicalReflection.Tower.base F}
    (hw : _root_.Langlands.Weil.Local.localDegree F w.val = Multiplicative.ofAdd (1 : ℤ)) :
    unramifiedWeilCharacter F z w = z :=
  _root_.Langlands.Weil.Local.unramifiedCharacter_degree_one _ z hw

/-- The diagonal L-parameter `⊕_i unr(z_i)` of `W_F × SL₂`, trivial on `SL₂`. -/
def unramifiedDiagonalHom (F : PadicField.{u} p) {d : ℕ} (z : Fin d → ℂˣ) :
    LHom nonarchimedean (ClassicalReflection.Tower.base F) d :=
  (_root_.Langlands.GeneralLinear.Iwasawa.diagonalUnits.comp
      (MonoidHom.pi fun i => (unramifiedWeilCharacter F (z i)).toMonoidHom)).comp
    (weilProj nonarchimedean (ClassicalReflection.Tower.base F))

theorem unramifiedDiagonalHom_apply (F : PadicField.{u} p) {d : ℕ} (z : Fin d → ℂˣ)
    (w : ClassicalReflection.Tower.base F) (x : SL₂) :
    (unramifiedDiagonalHom F z (w, x)).val =
      Matrix.diagonal fun i => (unramifiedWeilCharacter F (z i) w : ℂ) :=
  rfl

/-- The diagonal unramified parameter is an L-parameter: diagonal matrices are semisimple, the
characters are continuous, and the parameter is constant on `SL₂`. -/
theorem isL_unramifiedDiagonalHom (F : PadicField.{u} p) {d : ℕ} (z : Fin d → ℂˣ) :
    IsL (unramifiedDiagonalHom F z) := by
  refine ⟨fun w => _root_.Langlands.BaseChange.isSemisimple_toLin'_diagonal
    (fun i => (unramifiedWeilCharacter F (z i) w : ℂ)), ?_, ?_⟩
  · exact (_root_.Langlands.GeneralLinear.continuous_diagonalUnits d (K := ℂ)).comp
      (continuous_pi fun i => (unramifiedWeilCharacter F (z i)).continuous)
  · intro i j
    refine ⟨MvPolynomial.C ((1 : Matrix (Fin d) (Fin d) ℂ) i j), fun x => ?_⟩
    change (unramifiedDiagonalHom F z ((1 : ClassicalReflection.Tower.base F), x)).val i j = _
    rw [unramifiedDiagonalHom_apply, MvPolynomial.eval_C]
    simp

/-- The diagonal unramified L-parameter `⊕_i unr(z_i)`, as an element of `LRep`. -/
def unramifiedDiagonalRep (F : PadicField.{u} p) {d : ℕ} (z : Fin d → ℂˣ) :
    LRep nonarchimedean (ClassicalReflection.Tower.base F) d :=
  ⟨unramifiedDiagonalHom F z, isL_unramifiedDiagonalHom F z⟩

/-- The Frobenius eigenvalues of the weight space `X χ` of the standard representation of the
dual group at the Satake parameter `t`, for the Levi datum `BC.level b c`: `t_i` for each
coordinate `i` with `restrict (axis i) = χ`, then `t_i⁻¹` for each `i` with
`restrict (-axis i) = χ` (both in increasing order of `i`), then `1` if `χ = 0` and
`G = Sp_{2n}`. -/
def unramifiedWeightEigenvalues (b : Family) {n : ℕ} (c : EvenOrthogonal.Cuts n)
    (t : Fin n → ℂˣ) (χ : Weight n) : List ℂˣ :=
  ((List.finRange n).filter fun i => restrict (BC.level b c) (axis i) = χ).map t ++
    ((List.finRange n).filter fun i => restrict (BC.level b c) (-axis i) = χ).map
      (fun i => (t i)⁻¹) ++
    if b = .sp ∧ χ = 0 then [1] else []

/-- **The unramified parameter of a standard Levi subgroup.** The weight spaces `X χ` of the
standard representation of the dual group at the unramified parameter of Satake parameter
`t ∈ (ℂˣ)^n`, for the cuts `c` of `G_n = SplitBC.points b n F`: the diagonal parameter
`⊕ unr(x)` over the eigenvalues `x` of `unramifiedWeightEigenvalues b c t χ`. -/
def unramifiedLeviParameter (F : PadicField.{u} p) (b : Family) {n : ℕ}
    (c : EvenOrthogonal.Cuts n) (t : Fin n → ℂˣ) :
    Weight n → Σ d : ℕ, LRep nonarchimedean (ClassicalReflection.Tower.base F) d :=
  fun χ => ⟨(unramifiedWeightEigenvalues b c t χ).length,
    unramifiedDiagonalRep F (unramifiedWeightEigenvalues b c t χ).get⟩

end Langlands.Endoscopy.SplitBC
