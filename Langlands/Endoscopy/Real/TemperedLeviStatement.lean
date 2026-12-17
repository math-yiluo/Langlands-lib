import Langlands.Endoscopy.Classification.StandardDegree
import Langlands.Endoscopy.Real.OrthogonalBlockCentralizerStatement
import Langlands.Weil.Archimedean

/-! # Proper Levi presentations for real tempered twisted transfer -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.Tempered
open Parameter Classification Weil.Archimedean

/-- The field of the general linear group over the real base. -/
inductive Side | real | complex

abbrev Side.Weil : Side → Type
  | .real => RealWeil
  | .complex => ComplexWeil

instance (s : Side) : Group s.Weil := by cases s <;> unfold Side.Weil <;> infer_instance
instance (s : Side) : TopologicalSpace s.Weil := by cases s <;> unfold Side.Weil <;> infer_instance

/-- For the unitary groups take the usual lift `j` with square `-1`. -/
def Side.action : (s : Side) → ConjugationData s.Weil
  | .real => .untwisted RealWeil
  | .complex =>
    { c := { toFun := star, invFun := star, left_inv := star_star, right_inv := star_star,
             map_mul' := fun x y => by rw [star_mul, mul_comm] }
      d := (-1 : ℂˣ)
      fixed := by change star (-1 : ℂˣ) = -1; apply Units.ext; simp
      twice := by intro x; change star (star x) = _; rw [star_star, mul_comm _ x]; group }

/-- The only nontrivial quadratic character used in a real discriminant. -/
def Side.sign : (s : Side) → s.Weil →* ℂˣ
  | .real => (Units.map (algebraMap ℝ ℂ).toMonoidHom).comp RealWeil.componentSign.toMonoidHom
  | .complex => 1

variable {s : Side}

/-- Bounded archimedean Langlands parameter in a chosen basis. -/
structure Block (s : Side) where
  n : ℕ
  rep : s.Weil →* ComplexGL n
  parameter : IsL (k := .archimedean) (W := s.Weil) rep
  bounded : BoundedOnWeil rep

abbrev Block.V (a : Block s) := Fin a.n → ℂ

def Block.dualAction (a : Block s) (w : s.Weil) : Module.End ℂ a.V :=
  Matrix.toLin' ((a.rep (s.action.c w))⁻¹).val.transpose

/-- An ordinary square-integrable GL block, without a self-duality restriction. -/
def Block.GLDiscrete (a : Block s) : Prop :=
  0 < a.n ∧ (columnRep a.rep).IsIrreducible

/-- The constituents of a square-integrable classical parameter in its standard image. -/
def Block.Discrete (a : Block s) : Prop :=
  ∃ (r : ℕ) (p : Fin r → Block s),
    (∀ i, (p i).GLDiscrete ∧ IsConjugateSelfDual s.action (p i).rep) ∧
    (∀ i j, i ≠ j → IsEmpty ((columnRep (p i).rep).Equiv (columnRep (p j).rep))) ∧
    ∃ e : a.V ≃ₗ[ℂ] (∀ i, (p i).V),
      ∀ w x i, e (columnRep a.rep w x) i = columnRep (p i).rep w (e x i)

/-- `false` is the symplectic dual slot, `true` the orthogonal dual slot over ℝ.
For unitary data the two slots are ordered. Zero is allowed at either end. -/
def Fits (s : Side) (i : Bool) (g : Index Unit) (a : Block s) : Prop :=
  a.n = g.degree ∧ match g with
    | .oddSO _ => s = .real ∧ i = false ∧ HasParity s.action a.rep (-1) ∧
        Matrix.GeneralLinearGroup.det.comp a.rep = 1
    | .sp _ => s = .real ∧ i = true ∧ HasParity s.action a.rep 1 ∧
        Matrix.GeneralLinearGroup.det.comp a.rep = 1
    | .evenO m η _ => s = .real ∧ i = true ∧ (m = 1 → η ≠ none) ∧
        HasParity s.action a.rep 1 ∧
        Matrix.GeneralLinearGroup.det.comp a.rep = (if η.isSome then s.sign else 1)
    | .unitary _ _ => s = .complex ∧ ForUnitary s.action a.n a.rep

/-- Standard representatives before applying the characters of an embedding. -/
structure Datum (s : Side) where
  group : Bool → Index Unit
  part : Bool → Block s
  fits : ∀ i, Fits s i (group i) (part i)

namespace Datum
variable (d : Datum s)

def degree : ℕ := (d.part false).n + (d.part true).n

def Composite : Prop := 0 < (d.part false).n ∧ 0 < (d.part true).n

def Simple : Prop := 0 < d.degree ∧ ¬d.Composite

def Discrete : Prop := ∀ i, (d.part i).Discrete

/-- Character data of a chosen embedding. In the product case the two images
must have opposite parities. The degree-zero slot carries no sign test. -/
structure Embedding where
  χ : Bool → s.Weil →* ℂˣ
  continuous : ∀ i, Continuous (χ i)
  unitary : ∀ i w, ‖(χ i w : ℂ)‖ = 1
  dual : ∀ i w, χ i (s.action.c w) = (χ i w)⁻¹
  opposite : s = .complex → d.Composite →
    (-1 : ℂ) ^ ((d.part false).n - 1) * (χ false s.action.d : ℂ) =
      -((-1 : ℂ) ^ ((d.part true).n - 1) * (χ true s.action.d : ℂ))
  image : Block s
  size : image.n = d.degree
  sum : ∃ e : image.V ≃ₗ[ℂ] (∀ i, (d.part i).V), ∀ w x i,
    e (columnRep image.rep w x) i = (χ i w : ℂ) • columnRep (d.part i).rep w (e x i)

end Datum

/-- Coordinates for `⊕ aᵢ ⊕ z ⊕ ⊕ (aᵢᶜ)∨`. Index both wings by the same
occurrences, reading the second wing in reverse order on the GL diagonal. -/
def PairedSum {I : Type} (p z : Block s) (a : I → Block s) : Prop :=
  ∃ e : p.V ≃ₗ[ℂ] ((∀ i, (a i).V) × z.V × (∀ i, (a i).V)), ∀ w x,
    e (columnRep p.rep w x) =
      (fun i => columnRep (a i).rep w ((e x).1 i), columnRep z.rep w (e x).2.1,
        fun i => (a i).dualAction w ((e x).2.2 i))

/-- A factor may already be discrete and contribute no GL block. -/
structure Factorization (p z : Block s) where
  count : ℕ
  block : Fin count → Block s
  irreducible : ∀ j, (block j).GLDiscrete
  balance : p.n = z.n + 2 * ∑ j, (block j).n
  decomp : PairedSum p z block

/-- A proper Levi, in standard representations up to the even outer symmetry.
A terminal split orthogonal torus is counted as an ordinary GL₁. -/
structure Levi (d : Datum s) where
  residual : Datum s
  same : ∀ i, (d.group i).SameFamily (residual.group i)
  discrete : residual.Discrete
  part : ∀ i, Factorization (d.part i) (residual.part i)
  proper : ∃ i, 0 < (part i).count

namespace Levi
variable {d : Datum s} (l : Levi d)

abbrev Occ := Σ i, Fin (l.part i).count

def gl (k : l.Occ) := (l.part k.1).block k.2

/-- Supply the residual embedding and the actual paired parameters in the
ambient standard representation. Each GL block uses its own slot's character. -/
structure Lift (ξ : d.Embedding) where
  lower : l.residual.Embedding
  restrict : ∀ i, 0 < (l.residual.part i).n → lower.χ i = ξ.χ i
  outerBlock : l.Occ → Block s
  size : ∀ k, (outerBlock k).n = (l.gl k).n
  twist : ∀ k, ∃ e : (outerBlock k).V ≃ₗ[ℂ] (l.gl k).V, ∀ w x,
    e (columnRep (outerBlock k).rep w x) =
      (ξ.χ k.1 w : ℂ) • columnRep (l.gl k).rep w (e x)
  decomp : PairedSum ξ.image lower.image outerBlock

def Decreases : Prop :=
  d.degree = l.residual.degree + 2 * ∑ k : l.Occ, (l.gl k).n ∧
  l.residual.degree < d.degree ∧ (∀ i, (l.residual.part i).n < d.degree) ∧
  ∀ k : l.Occ, (l.gl k).n < d.degree

end Levi

/-- The parameter and numerical inputs to the real nondiscrete reduction. -/
def TemperedLeviStatement : Prop :=
  ∀ {s : Side} (d : Datum s),
    (¬d.Discrete → Nonempty (Levi d)) ∧
    ∀ l : Levi d, l.Decreases ∧ ∀ ξ : d.Embedding, Nonempty (l.Lift ξ)

end Langlands.Endoscopy.Real.Tempered
