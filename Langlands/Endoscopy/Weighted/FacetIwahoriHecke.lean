import Langlands.Endoscopy.Weighted.FacetHeightLawInputs

/-! # The generic Iwahori–Hecke algebra of a common apartment

Field-free combinatorics attached to a transport `t`, a special position `v₀` and a regular
base point `c₀`: the Iwahori–Weyl group acting on the rational apartment, its walls, lengths
and parameters, the generic Iwahori–Hecke algebra, Bernstein's module with its linear form,
and the explicit expression for the fibre laws of Iwasawa heights. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard

universe i x y r w

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]

/-- An automorphism `w` of the character lattice acts on rational toral points by
`v ↦ v ∘ w⁻¹`. -/
def toralMotion (w : D.X ≃ₗ[ℤ] D.X) : ToralPoint D ℚ ≃ₗ[ℚ] ToralPoint D ℚ :=
  LinearEquiv.congrLeft ℚ ℚ w

/-- The affine map `v ↦ v₀ + w (v - v₀)` fixing `v₀` with linear part `w`. -/
def weylMotion (v₀ : ToralPoint D ℚ) (w : D.X ≃ₗ[ℤ] D.X) :
    ToralPoint D ℚ ≃ᵃ[ℚ] ToralPoint D ℚ :=
  AffineEquiv.constVAdd ℚ (ToralPoint D ℚ) v₀ * (toralMotion w).toAffineEquiv *
    AffineEquiv.constVAdd ℚ (ToralPoint D ℚ) (-v₀)

/-- A set `H` separates `x` from `y`: neither point lies in `H`, and the segment between
them meets `H`. -/
def Separates (H : Set (ToralPoint D ℚ)) (x y : ToralPoint D ℚ) : Prop :=
  x ∉ H ∧ y ∉ H ∧ (segment ℚ x y ∩ H).Nonempty

/-- The real cocharacter of a rational toral point. -/
def realCocharacter (l : ToralPoint D ℚ) : RealCocharacters D :=
  LinearMap.liftBaseChange ℚ (((Algebra.linearMap ℚ ℝ).restrictScalars ℤ).comp l)

/-- A toral point is dominant for the roots `R`, the special point `v₀` and the base point
`c₀` when it is nonnegative on the roots of `R` positive on `c₀ - v₀`. -/
def Dominant (R : Set D.I) (v₀ c₀ l : ToralPoint D ℚ) : Prop :=
  ∀ a ∈ R, 0 < (c₀ - v₀) (D.datum.root a) → 0 ≤ l (D.datum.root a)

namespace Transport

variable (t : Transport R k)

/-- The vector space underlying the rational relative apartment. -/
def RationalDirection (l : ToralPoint D ℚ) : Prop :=
  ∀ (τ : TameOperator k) (χ : D.X), l (t.weight τ χ) = l χ

/-- The absolute roots of the centralizer of the split torus. -/
def minimalRoots : Set D.I :=
  {a | a ∈ R ∧ ∀ l, t.RationalDirection l → l (D.datum.root a) = 0}

/-- Relations on integral cocharacters for the inertia coinvariants of the algebraic
fundamental group of the minimal Levi. Inertia is given by `τ.gamma = 1`. -/
def leviRelations : AddSubgroup (D.X →ₗ[ℤ] ℤ) :=
  AddSubgroup.closure (D.datum.coroot' '' t.minimalRoots ∪
    {x | ∃ (μ : D.X →ₗ[ℤ] ℤ) (τ : TameOperator k), τ.gamma = 1 ∧
      x = μ.comp (t.weight τ).toLinearMap - μ})

/-- Image of the Galois-fixed classes in the inertia coinvariants on rational characters
of the minimal Levi. Taking this image kills the torsion. -/
def translations : Set (ToralPoint D ℚ) :=
  {l | t.RationalDirection l ∧ ∃ μ : D.X →ₗ[ℤ] ℤ,
    (∀ τ, μ.comp (t.weight τ).toLinearMap - μ ∈ t.leviRelations) ∧
    ∀ χ, (∀ τ, t.weight τ χ = χ) → (∀ a ∈ t.minimalRoots, D.datum.coroot' a χ = 0) →
      l χ = (μ χ : ℚ)}

/-- Absolute Weyl representatives preserving the relative directions. -/
def linearWeyl : Set (D.X ≃ₗ[ℤ] D.X) :=
  {w | w ∈ leviWeyl D R ∧ ∀ l, t.RationalDirection (toralMotion w l) ↔ t.RationalDirection l}

/-- The reduced normalizer in its apartment action. Restrict each motion to the positions
and extend by the identity elsewhere, so equal actions give the very same permutation. -/
def iwahoriWeyl (v₀ : ToralPoint D ℚ) : Subgroup (Equiv.Perm (ToralPoint D ℚ)) :=
  Subgroup.closure {n | (∀ v, ¬t.Position v → n v = v) ∧
    ∃ w ∈ t.linearWeyl, ∃ l ∈ t.translations, ∀ v, t.Position v →
      n v = weylMotion v₀ w v + l}

/-- An element acting by translation on the positions. -/
def IsTranslation (n : Equiv.Perm (ToralPoint D ℚ)) (l : ToralPoint D ℚ) : Prop :=
  ∀ v, t.Position v → n v = v + l

/-- The root `a` occurs in the grade of depth `d` at `v`. -/
def Occurs (v : ToralPoint D ℚ) (d : ℚ) (a : R) : Prop :=
  ∃ z ∈ t.grade v d, z.2 a ≠ 0

/-- The positions at which the root `a` takes the value `c`. -/
def rootLevel (a : R) (c : ℚ) : Set (ToralPoint D ℚ) :=
  {v | t.Position v ∧ v (D.datum.root a) = c}

/-- A wall: a proper level set of a root among the positions on which this root occurs in
depth zero. -/
def IsWall (H : Set (ToralPoint D ℚ)) : Prop :=
  ∃ (a : R) (c : ℚ), H = t.rootLevel a c ∧ (∃ v ∈ H, t.Occurs v 0 a) ∧
    ∃ v, t.Position v ∧ v ∉ H

/-- A regular position lies on no wall. -/
def Regular (p : ToralPoint D ℚ) : Prop :=
  t.Position p ∧ ∀ H, t.IsWall H → p ∉ H

/-- The position `v` lies in the closure of the alcove of the regular position `p`: the
segment from `v` to `p` meets walls only at `v`. -/
def InClosure (v p : ToralPoint D ℚ) : Prop :=
  ∀ H, t.IsWall H → ∀ z ∈ segment ℚ v p, z ∈ H → z = v

/-- No wall meets the segment between `x` and `y`. -/
def SameAlcove (x y : ToralPoint D ℚ) : Prop :=
  ∀ H, t.IsWall H → ¬ (segment ℚ x y ∩ H).Nonempty

/-- The length of an affine map relative to `c₀`: the number of walls separating `c₀` from
its image. -/
def length (c₀ : ToralPoint D ℚ) (n : Equiv.Perm (ToralPoint D ℚ)) : ℕ :=
  Nat.card {H : Set (ToralPoint D ℚ) // t.IsWall H ∧ Separates H c₀ (n c₀)}

/-- Root coordinates of the depth-zero grade at `v` supported on the noncentral relative root directions constant
on `H`. -/
def wallGrade (H : Set (ToralPoint D ℚ)) (v : ToralPoint D ℚ) : Set (Residues R k) :=
  {z | z ∈ t.grade v 0 ∧ z.1 = 0 ∧
    ∀ a : R, z.2 a ≠ 0 → a.val ∉ t.minimalRoots ∧ ∀ u ∈ H, u (D.datum.root a) = v (D.datum.root a)}

open Classical in
/-- The parameter `q^{a_H}` of a wall: the square root of the number of root coordinates
gained in depth zero on `H`. -/
def wallParam (H : Set (ToralPoint D ℚ)) : ℝ :=
  if h : H.Nonempty then Real.sqrt (Nat.card (t.wallGrade H h.some)) else 1

/-- The parameter `q_n`, the product of the parameters of the walls separating `c₀` from its
image. -/
def param (c₀ : ToralPoint D ℚ) (n : Equiv.Perm (ToralPoint D ℚ)) : ℝ :=
  ∏ᶠ (H : Set (ToralPoint D ℚ)) (_ : t.IsWall H ∧ Separates H c₀ (n c₀)), t.wallParam H

/-- An affine reflection of length one fixing a wall pointwise. -/
def IsReflection (c₀ : ToralPoint D ℚ) (s : Equiv.Perm (ToralPoint D ℚ)) : Prop :=
  s * s = 1 ∧ t.length c₀ s = 1 ∧ ∃ H, t.IsWall H ∧ ∀ v ∈ H, s v = v

variable (v₀ c₀ : ToralPoint D ℚ) (A : Type w) [CommRing A] [Algebra ℝ A]

/-- The Iwahori–Matsumoto relations of the generic Iwahori–Hecke algebra. -/
inductive HeckeRel : FreeAlgebra A (t.iwahoriWeyl v₀) → FreeAlgebra A (t.iwahoriWeyl v₀) → Prop
  | one : HeckeRel (FreeAlgebra.ι A 1) 1
  | mul (n n' : t.iwahoriWeyl v₀)
      (h : t.length c₀ ↑(n * n') = t.length c₀ ↑n + t.length c₀ ↑n') :
      HeckeRel (FreeAlgebra.ι A n * FreeAlgebra.ι A n') (FreeAlgebra.ι A (n * n'))
  | quadratic (s : t.iwahoriWeyl v₀) (hs : t.IsReflection c₀ ↑s) :
      HeckeRel (FreeAlgebra.ι A s * FreeAlgebra.ι A s)
        (algebraMap A _ (algebraMap ℝ A (t.param c₀ ↑s - 1)) * FreeAlgebra.ι A s +
          algebraMap A _ (algebraMap ℝ A (t.param c₀ ↑s)))

/-- The generic Iwahori–Hecke algebra over `A`. -/
abbrev Hecke := RingQuot (t.HeckeRel v₀ c₀ A)

/-- The standard element `T_n`. -/
def heckeBasis (n : t.iwahoriWeyl v₀) : t.Hecke v₀ c₀ A :=
  RingQuot.mkAlgHom A (t.HeckeRel v₀ c₀ A) (FreeAlgebra.ι A n)

/-- The stabilizer of `v₀` in the Iwahori–Weyl group. -/
abbrev Spherical := {n : t.iwahoriWeyl v₀ // (n : Equiv.Perm (ToralPoint D ℚ)) v₀ = v₀}

/-- The base alcove point `c₀` is adapted to the parabolic roots `q`: it is regular, `v₀`
lies in the closure of its alcove, `c₀ - v₀` is regular for the relative roots, and all positive roots lie in `q`. -/
def Adapted (q : Set D.I) : Prop :=
  t.Regular c₀ ∧ t.InClosure v₀ c₀ ∧
    (∀ a : R, (c₀ - v₀) (D.datum.root a) = 0 → a.val ∈ t.minimalRoots) ∧
    ∀ a : R, 0 < (c₀ - v₀) (D.datum.root a) → a.val ∈ q

/-- An alcove at `v` whose roots in depth zero at `v` lie in the parabolic of `v₀`: every
root occurring in depth zero at `v` and negative on `v₀ - v` is negative on `p - v`. -/
def LowerAlcove (v p : ToralPoint D ℚ) : Prop :=
  t.Regular p ∧ t.InClosure v p ∧ ∀ a : R, t.Occurs v 0 a →
    (v₀ - v) (D.datum.root a) < 0 → (p - v) (D.datum.root a) < 0

/-- An alcove at `v` whose positive roots in depth zero at `v` are the roots carried by the
linear part of `n` to roots positive on `c₀ - v₀`. -/
def TwistedAlcove (n : Equiv.Perm (ToralPoint D ℚ)) (v p : ToralPoint D ℚ) : Prop :=
  t.Regular p ∧ t.InClosure v p ∧ ∀ a : R, t.Occurs v 0 a →
    (0 < (p - v) (D.datum.root a) ↔ 0 < (n.symm c₀ - n.symm v₀) (D.datum.root a))

/-- The filtration of the grade of depth `d` at `v` cut out by the point `y`, at level `s`. -/
def filtration (v y : ToralPoint D ℚ) (d s : ℚ) : Set (Residues R k) :=
  {z | z ∈ t.grade v d ∧ (d < s → z.1 = 0) ∧
    ∀ a : R, z.2 a ≠ 0 → s ≤ d + (y - v) (D.datum.root a)}

/-- A family of grade maps transports the filtrations of all apartment directions by `n`.
The input and output positions can differ from the prescribed ones by central shifts. -/
def Sends (n : Equiv.Perm (ToralPoint D ℚ)) {v v' : ToralPoint D ℚ}
    (σ : ∀ d, t.grade v d → t.grade v' d) : Prop :=
  ∀ y, t.Position y → ∀ (d s : ℚ) (z : t.grade v d),
    (z : Residues R k) ∈ t.filtration v y d s ↔
      (σ d z : Residues R k) ∈ t.filtration v' (n y) d s

/-- The simultaneous stabilizer of the filtrations of every position in the alcove of `p`.
This retains the action of components of the point fixer. -/
def borel {v : ToralPoint D ℚ} (Z : Residual t v) (p : ToralPoint D ℚ) : Set Z.H :=
  {g | ∀ y, t.Position y → t.SameAlcove p y → ∀ (d s : ℚ) (z : t.grade v d),
    (z : Residues R k) ∈ t.filtration v y d s ↔
      ((letI := Z.action d; g • z : t.grade v d) : Residues R k) ∈ t.filtration v y d s}

/-- Combinatorial index data of a graded translation with grade maps `τ`: an element `n` of
the Iwahori–Weyl group carrying `v` to `v'` on the roots, a Bruhat cell `n'` of the residual
group at `v`, the alcove elements `n₁`, `n₂` and the decomposition `n n₂ = t_{l₄} n₅`.
The grade maps factor as a map transporting filtrations by `n` after the action of an element of the
Bruhat cell of `n'` between the simultaneous stabilizers for the two alcoves. The central component of
the displacement of `n` is not included here. -/
def Indexes {v v' : ToralPoint D ℚ} (Z : Residual t v) (τ : ∀ d, t.grade v d ≃+ t.grade v' d)
    (n n' n₁ n₂ : t.iwahoriWeyl v₀) (l₄ : ToralPoint D ℚ) (n₅ : t.iwahoriWeyl v₀) : Prop :=
  (∀ a : R, (n : Equiv.Perm (ToralPoint D ℚ)) v (D.datum.root a) =
    v' (D.datum.root a)) ∧
  (n' : Equiv.Perm (ToralPoint D ℚ)) v = v ∧
  (∃ n₄ : t.iwahoriWeyl v₀, t.IsTranslation n₄ l₄ ∧ n * n₂ = n₄ * n₅ ∧
    (n₅ : Equiv.Perm (ToralPoint D ℚ)) v₀ = v₀) ∧
  ∃ p₁ p₂ : ToralPoint D ℚ, t.LowerAlcove v₀ v p₁ ∧
    t.SameAlcove ((n₁ : Equiv.Perm (ToralPoint D ℚ)) c₀) p₁ ∧
    t.TwistedAlcove v₀ c₀ n v p₂ ∧
    t.SameAlcove ((n₂ : Equiv.Perm (ToralPoint D ℚ)) c₀) p₂ ∧
    ∃ (σ : ∀ d, t.grade v d → t.grade v' d) (z₂ z' z₁ : Z.H),
      t.Sends n σ ∧
      z₂ ∈ t.borel Z p₂ ∧ z₁ ∈ t.borel Z p₁ ∧
      t.Sends (v := v) (v' := v) n'
        (fun d (z : t.grade v d) => (letI := Z.action d; z' • z : t.grade v d)) ∧
      ∀ d (z : t.grade v d), τ d z = σ d (letI := Z.action d; (z₂ * z' * z₁) • z)

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (e : V ≃ₗ[ℝ] RealCocharacters D) (T : Set D.I)

/-- The component in the common flat of `T` of a rational toral point. -/
def flatHeight (l : ToralPoint D ℚ) : t.flat e T :=
  (t.flat e T).orthogonalProjectionOnto (e.symm (realCocharacter l))

/-- Coefficients of the generating functions of height laws: the real group algebra of the
common flat of `T`. -/
abbrev Heights := AddMonoidAlgebra ℝ (t.flat e T)

/-- The left ideal of Bernstein's module: generated by `T_a - X^{H(a)}` for the dominant
translations `a`. -/
def bernsteinIdeal : Submodule (t.Hecke v₀ c₀ (t.Heights e T)) (t.Hecke v₀ c₀ (t.Heights e T)) :=
  Submodule.span _ {h | ∃ (l : ToralPoint D ℚ) (a : t.iwahoriWeyl v₀),
    t.IsTranslation a l ∧ Dominant R v₀ c₀ l ∧
    h = t.heckeBasis v₀ c₀ _ a -
      algebraMap (t.Heights e T) _ (AddMonoidAlgebra.single (t.flatHeight e T l) 1)}

open Classical in
/-- Bernstein's linear form `e`: the coefficient of `T_1` when the image of `h` in Bernstein's
module is written in the family `(T_w)` indexed by the stabilizer of `v₀`, when this writing
exists and is unique, and `0` otherwise. -/
def bernsteinForm (h : t.Hecke v₀ c₀ (t.Heights e T)) : t.Heights e T :=
  if hu : ∃! c : t.Spherical v₀ →₀ t.Heights e T,
      Submodule.Quotient.mk (p := t.bernsteinIdeal v₀ c₀ e T) h =
        c.sum (fun n a => a • Submodule.Quotient.mk (t.heckeBasis v₀ c₀ _ n.1)) then
    hu.exists.choose ⟨1, rfl⟩
  else 0

/-- The sum of `T_w` over the stabilizer of `v₀`. -/
def sphericalSum : t.Hecke v₀ c₀ (t.Heights e T) :=
  ∑ᶠ n : t.Spherical v₀, t.heckeBasis v₀ c₀ _ n.1

/-- The explicit generating function of the height law:
`X^{H(l₄)} · e(T_{n₅} T_{n₃} T_{n₁⁻¹} ∑_{w} T_w) / (q_{n₅} q_{n₃} q_{n₁⁻¹})`. -/
def formula (l₄ : ToralPoint D ℚ) (n₅ n₃ n₁ : t.iwahoriWeyl v₀) : t.Heights e T :=
  (t.param c₀ ↑n₅ * t.param c₀ ↑n₃ * t.param c₀ ↑n₁⁻¹)⁻¹ •
    (AddMonoidAlgebra.single (t.flatHeight e T l₄) 1 *
      t.bernsteinForm v₀ c₀ e T (t.heckeBasis v₀ c₀ _ n₅ * t.heckeBasis v₀ c₀ _ n₃ *
        t.heckeBasis v₀ c₀ _ n₁⁻¹ * t.sphericalSum v₀ c₀ e T))

end Transport

end Langlands.Endoscopy.Weighted.Facet
