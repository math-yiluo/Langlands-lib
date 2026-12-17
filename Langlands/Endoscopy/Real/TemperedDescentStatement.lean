import Langlands.Endoscopy.Real.TemperedLeviStatement
import Langlands.Endoscopy.Real.LocalFormProduct
import Langlands.Endoscopy.SimultaneousTransfer
import Langlands.Endoscopy.GLTwist
import Langlands.Group.GL.UpperUnipotent
import Langlands.Representation.RealReductive.IntegratedOperator

/-! # Conditional descent of real tempered twisted character identities -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.Tempered
open SimultaneousTransfer RealReductive MeasureTheory
universe u v h p j

namespace Side

abbrev E : Side → Type
  | real => ℝ
  | complex => ℂ

instance (s : Side) : Field s.E := by cases s <;> unfold E <;> infer_instance
instance (s : Side) : TopologicalSpace s.E := by cases s <;> unfold E <;> infer_instance

abbrev G (s : Side) (n : ℕ) := GeneralLinear n s.E
abbrev U (s : Side) (n : ℕ) := GeneralLinear.upperUnipotent n s.E

def θ (s : Side) (n : ℕ) : s.G n ≃* s.G n := by
  cases s
  · exact glTwist (1 : ℝ ≃ₐ[ℝ] ℝ) n (one_mul _)
  · exact glTwist Complex.conjAe n (by ext z; exact star_star z)

def tr : (s : Side) → s.E → ℝ
  | real => id
  | complex => fun z => 2 * z.re

def simpleRoots (s : Side) {n : ℕ} (g : s.U n) : ℝ :=
  s.tr (∑ i : Fin n, if hi : i.val + 1 < n then g.val i ⟨i.val + 1, hi⟩ else 0)

end Side

variable {s : Side}

local instance glMeasurable (s : Side) (n : ℕ) :
    MeasurableSpace (⊤ : Subgroup (s.G n)) := borel _
local instance glBorel (s : Side) (n : ℕ) : BorelSpace (⊤ : Subgroup (s.G n)) := ⟨rfl⟩

/-- Supply the ordinary tempered GL correspondence in Artin normalization and
compatible Haar measures. The additive character is shared across degrees. -/
structure GLData (s : Side) where
  π : ∀ φ : Block s, HilbertRepresentation.{0,h} (s.G φ.n)
  irreducible : ∀ φ : Block s, (π φ).IsIrreducible
  unitary : ∀ φ : Block s, (π φ).IsUnitary
  ψ : ℝ → ℂˣ
  add : ∀ x y, ψ (x + y) = ψ x * ψ y
  continuous : Continuous ψ
  nontrivial : ∃ x, ψ x ≠ 1
  norm : ∀ x, ‖(ψ x : ℂ)‖ = 1
  μ : ∀ n, Measure (⊤ : Subgroup (s.G n))
  haar : ∀ n, (μ n).IsHaarMeasure

/-- Whittaker normalization on a supplied model of the smooth vectors.
The functional need not extend continuously to the Hilbert space. -/
structure Extension (D : GLData s) (φ : Block s) where
  B : (D.π φ).Space →L[ℂ] (D.π φ).Space
  intertwine : ∀ g x, B ((D.π φ).action g x) = (D.π φ).action (s.θ φ.n g) (B x)
  involutive : Function.Involutive B
  smooth : Submodule ℂ (D.π φ).Space
  stable : ∀ g (x : smooth), (D.π φ).action g x.val ∈ smooth
  preserves : ∀ x : smooth, B x.val ∈ smooth
  Ω : smooth →ₗ[ℂ] ℂ
  nonzero : Ω ≠ 0
  equivariant : ∀ (g : s.U φ.n) (x : smooth),
    Ω ⟨(D.π φ).action g.val x.val, stable _ x⟩ = (D.ψ (s.simpleRoots g) : ℂ) * Ω x
  normalized : ∀ x : smooth, Ω ⟨B x.val, preserves x⟩ = Ω x

abbrev Form (X : Tests) := X.Q →ₗ[ℂ] ℂ

/-- Coordinates for tests on GL, or on its translate by the pinning-preserving twist. -/
structure GLTests (s : Side) (n : ℕ) where
  space : Tests.{u,v}
  function : space.Test →ₗ[ℂ] (s.G n → ℂ)

def Ordinary (D : GLData s) (φ : Block s) (X : GLTests s φ.n) (t : Form X.space) : Prop :=
  ∀ f, HasTraceOn (D.π φ).action ⊤ (D.μ φ.n) (X.function f) (t (X.space.classOf f))

def Twisted (D : GLData s) (φ : Block s) (X : GLTests s φ.n) (t : Form X.space) : Prop :=
  ∃ A : Extension D φ, ∀ f, HasTwistedTraceOn (D.π φ).action ⊤ (D.μ φ.n)
    (X.function f) A.B (t (X.space.classOf f))

/-- The endoscopic group, parameter, stable form and two factor forms stay fixed
as the twisted datum varies. The zero-degree factor uses the scalar unit. -/
structure Comparison (P : Datum s) where
  Y : Tests.{u,v}
  S : Form Y
  factor : Bool → Tests.{u,v}
  value : ∀ a, Form (factor a)
  pure : (factor false).Q →ₗ[ℂ] (factor true).Q →ₗ[ℂ] Y.Q
  E : Type p
  present : Nonempty E
  lift : E → P.Embedding
  X : ∀ e, GLTests.{u,v} s (lift e).image.n
  N : ∀ e, Form (X e).space
  rows : ∀ e, Matching (X e).space Y
  T : ∀ e, (X e).space.Q →ₗ[ℂ] Y.Q

variable {P : Datum s}

namespace Comparison
variable (A : Comparison P)

def pair (S : Form A.Y) (e : A.E) : LocalFormPair := LocalFormPair.ofTransfer (A.N e) S (A.T e)

def Pullback (S : Form A.Y) : Prop := ∀ e, (A.pair S e).twisted = (A.pair S e).stable

def Factors (S : Form A.Y) : Prop :=
  ∀ x y, S (A.pure x y) = A.value false x * A.value true y

def Solution (S : Form A.Y) : Prop := A.Pullback S ∧ (P.Composite → A.Factors S)

def Conclusion : Prop := A.Solution A.S ∧ ∀ S, A.Solution S → S = A.S

/-- Geometric transfer, Whittaker-normalized twisted characters, and the scalar
padding convention. No pullback equality is part of realization. -/
def Realized (D : GLData s) : Prop :=
  (∀ e, (A.rows e).IsTransfer (A.T e)) ∧
  (∀ e, Twisted D (A.lift e).image (A.X e) (A.N e)) ∧
  (¬P.Composite → A.Factors A.S)

/-- Algebraic determination. The first alternative uses all the actual images,
the second only the pure tensors. -/
def Determines : Prop :=
  (¬P.Composite → Submodule.span ℂ {z | ∃ e x, A.T e x = z} = ⊤) ∧
  (P.Composite → Submodule.span ℂ {z | ∃ x y, A.pure x y = z} = ⊤)

/-- Change of embedding is supplied on twisted tests with both compatibilities. -/
def StandardChange : Prop :=
  ∃ e₀ : A.E, (∀ a, 0 < (P.part a).n → (A.lift e₀).χ a = 1) ∧
    (A.pair A.S e₀).twisted = (A.pair A.S e₀).stable ∧
    ∀ e, ∃ b : (A.X e).space.Q →ₗ[ℂ] (A.X e₀).space.Q,
      A.T e = (A.T e₀).comp b ∧ A.N e = (A.N e₀).comp b

/-- Includes the empty residual identity. A discrete composite comparison must
supply the product form and its pullback for every embedding. -/
def Base : Prop :=
  (P.Composite → A.Factors A.S ∧ A.Pullback A.S) ∧
  (¬P.Composite → A.StandardChange ∨ A.Pullback A.S)

end Comparison

/-- On either Levi, contract the ordinary GL factors, leaving a residual test.
On the twisted side use coordinates after folding each exchanged pair. -/
structure Contraction (M : Levi P) (τ : M.Occ → Block s) (Z Y : Tests.{u,v}) where
  glTest : ∀ i : M.Occ, GLTests.{u,v} s (τ i).n
  trace : ∀ i, Form (glTest i).space
  tensor : MultilinearMap ℂ (fun i => (glTest i).space.Q) (Y.Q →ₗ[ℂ] Z.Q)
  contract : Z.Q →ₗ[ℂ] Y.Q

variable {Z Y : Tests.{u,v}} {M : Levi P}

def Contraction.OnBlocks {τ : M.Occ → Block s} (L : Contraction M τ Z Y) (D : GLData s) : Prop :=
  (∀ i, Ordinary D (τ i) (L.glTest i) (L.trace i)) ∧
  ∀ f y, L.contract (L.tensor f y) = (∏ i, L.trace i (f i)) • y

/-- One relevant twisted Levi datum, with its multiplicity or transfer coefficient. -/
structure Term (M : Levi P) (A : Comparison.{u,v,p} P)
    (B : Comparison.{u,v,p} M.residual) (Z : Tests.{u,v}) (e : A.E) where
  weight : ℂ
  residual : B.E
  W : Tests.{u,v}
  constant : (A.X e).space.Q →ₗ[ℂ] W.Q
  rows : Matching W Z
  T : W.Q →ₗ[ℂ] Z.Q
  lift : M.Lift (A.lift e)
  K : Contraction M lift.outerBlock W (B.X residual).space

/-- All maps for one descent. In particular `C` and `constant` are the supplied
normalized constant terms on the stable and twisted orbital quotients. -/
structure Step (M : Levi P) (A : Comparison.{u,v,p} P)
    (B : Comparison.{u,v,p} M.residual) where
  Z : Tests.{u,v}
  C : A.Y.Q →ₗ[ℂ] Z.Q
  L : Contraction M M.gl Z B.Y
  F : ∀ a, (A.factor a).Q →ₗ[ℂ] (B.factor a).Q
  count : A.E → ℕ
  positive : ∀ e, 0 < count e
  term : ∀ e, Fin (count e) → Term M A B Z e

namespace Step
variable {A : Comparison.{u,v,p} P} {B : Comparison.{u,v,p} M.residual} (H : Step M A B)

/-- Native blocks on the stable Levi and character-twisted blocks on each
corresponding twisted Levi. Restrict the embedding on surviving factors. -/
def GLInputs (D : GLData s) : Prop :=
  H.L.OnBlocks D ∧ ∀ e d,
    let t := H.term e d
    B.lift t.residual = t.lift.lower ∧ t.K.OnBlocks D

/-- Orbital matching at the Levi and the weighted constant-term identity. -/
def ConstantTerms : Prop :=
  (∀ e d, (H.term e d).rows.IsTransfer (H.term e d).T) ∧
  ∀ e, H.C.comp (A.T e) = ∑ d,
    (H.term e d).weight • ((H.term e d).T.comp (H.term e d).constant)

/-- Transfer commutes with the ordinary GL character contractions. -/
def GLCompatibility : Prop :=
  ∀ e d, H.L.contract.comp (H.term e d).T =
    (B.T (H.term e d).residual).comp (H.term e d).K.contract

def StableInduction : Prop := A.S = B.S.comp (H.L.contract.comp H.C)

/-- Normalized twisted induction for the traces specified in `Comparison.Realized`. -/
def TwistedInduction : Prop :=
  ∀ e, A.N e = ∑ d, (H.term e d).weight •
    ((B.N (H.term e d).residual).comp ((H.term e d).K.contract.comp (H.term e d).constant))

/-- Compatibility on pure tensors and induction of the two individual forms. -/
def FactorInduction : Prop := P.Composite →
  (∀ x y, H.L.contract (H.C (A.pure x y)) = B.pure (H.F false x) (H.F true y)) ∧
  ∀ a, A.value a = (B.value a).comp (H.F a)

def Compatible (D : GLData s) : Prop :=
  H.GLInputs D ∧ H.ConstantTerms ∧ H.GLCompatibility ∧ H.StableInduction ∧
    H.TwistedInduction ∧ H.FactorInduction

end Step

/-- Given the explicit real comparison hypotheses, perform one reduction and
assemble a family from the discrete inputs. Uniqueness is relative to the fixed
factor forms. The parameter existence and decrease assertions are separated
out in `TemperedLeviStatement`. -/
def TemperedDescentStatement : Prop :=
  (∀ {s : Side} {P : Datum s} {M : Levi P} (D : GLData.{h} s)
      {A : Comparison.{u,v,p} P} {B : Comparison.{u,v,p} M.residual} (H : Step M A B),
    A.Realized D → B.Realized D → H.Compatible D → B.Solution B.S → A.Solution A.S) ∧
  ∀ {s : Side} (D : GLData.{h} s) (J : Datum s → Type j)
    (A : ∀ {P}, J P → Comparison.{u,v,p} P),
    (∀ {P} (i : J P), (A i).Realized D) → (∀ {P} (i : J P), (A i).Determines) →
    (∀ {P} (i : J P), P.Discrete → (A i).Base) →
    (∀ {P} (i : J P), ¬P.Discrete → ∃ M : Levi P, ∃ k : J M.residual,
      ∃ H : Step M (A i) (A k), H.Compatible D) →
    ∀ {P} (i : J P), (A i).Conclusion

/-- A single GL₁ pair beside a degree-one residual. For a single Levi term of
weight one the map identity and pullback follow by composition. -/
theorem onePair {A : Comparison.{u,v,p} P} {B : Comparison.{u,v,p} M.residual} (H : Step M A B)
    (h₀ : (M.part false).count = 0) (h₁ : (M.part true).count = 1)
    (hd : ∀ i : M.Occ, (M.gl i).n = 1) (hr : M.residual.degree = 1)
    (e : A.E) (d : Fin (H.count e)) (single : ∀ i, i = d) (hw : (H.term e d).weight = 1)
    (hc : H.ConstantTerms) (hg : H.GLCompatibility) (hs : H.StableInduction)
    (ht : H.TwistedInduction) (hb : B.Pullback B.S) :
    P.degree = 3 ∧ M.Decreases ∧
    (H.L.contract.comp H.C).comp (A.T e) =
      (B.T (H.term e d).residual).comp ((H.term e d).K.contract.comp (H.term e d).constant) ∧
    (A.pair A.S e).twisted = (A.pair A.S e).stable := by
  have bal (a : Bool) : (P.part a).n = (M.residual.part a).n + 2 * (M.part a).count := by
    have hdim : ∀ i, ((M.part a).block i).n = 1 := fun i => hd ⟨a, i⟩
    simpa [hdim] using (M.part a).balance
  have hp : P.degree = 3 := by
    unfold Datum.degree at hr ⊢
    rw [bal false, bal true, h₀, h₁]
    omega
  have hdrop : M.Decreases := by
    refine ⟨?_, by omega, ?_, fun i => by rw [hd, hp]; decide⟩
    · rw [Fintype.sum_sigma]
      simp [hd, h₀, h₁, hp, hr]
    · unfold Datum.degree at hr
      intro a
      cases a <;> omega
  have one {V : Type u} [AddCommMonoid V] (f : Fin (H.count e) → V) : ∑ i, f i = f d := by
    exact Fintype.sum_eq_single d (fun i hi => (hi (single i)).elim)
  have ct := hc.2 e
  unfold Step.GLCompatibility at hg
  unfold Step.TwistedInduction at ht
  unfold Step.StableInduction at hs
  rw [one, hw, one_smul] at ct
  have maps : (H.L.contract.comp H.C).comp (A.T e) =
      (B.T (H.term e d).residual).comp ((H.term e d).K.contract.comp (H.term e d).constant) := by
    rw [LinearMap.comp_assoc, ct, ← LinearMap.comp_assoc, hg, LinearMap.comp_assoc]
  refine ⟨hp, hdrop, maps, ?_⟩
  change A.N e = A.S.comp (A.T e)
  have small : B.N (H.term e d).residual = B.S.comp (B.T (H.term e d).residual) := hb _
  rw [ht, one, hw, one_smul, small, hs, LinearMap.comp_assoc, LinearMap.comp_assoc, maps]

end Langlands.Endoscopy.Real.Tempered
