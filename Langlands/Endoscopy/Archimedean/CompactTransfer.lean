import Langlands.Endoscopy.TwistedSpace
import Langlands.Representation.CompactCoefficient.AdmissibleComplement
import Mathlib.RepresentationTheory.Irreducible

/-! # Finite compact types and transfer on twisted spaces -/

noncomputable section

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

universe u v p q a b c e

/-- One continuous irreducible representation of a compact group, in coordinates. -/
structure KType (K : Type u) [Group K] [TopologicalSpace K] where
  dim : ℕ
  rep : Representation ℂ K (Fin dim → ℂ)
  continuous : ∀ v, Continuous (fun k => rep k v)
  irreducible : rep.IsIrreducible

/-- A twisted point space, a maximal compact subgroup and a space of tests on the
points. The space can include a prescribed equivariance under a central torus. -/
structure Tests where
  G : Type u
  X : Type v
  [group : Group G]
  [topology : TopologicalSpace G]
  [topGroup : IsTopologicalGroup G]
  [hausdorff : T2Space G]
  [spaceTopology : TopologicalSpace X]
  twist : TwistedSpace G X
  topological : twist.IsTopological
  K : Subgroup G
  compact : IsCompact (K : Set G)
  maximal : ∀ H : Subgroup G, K ≤ H → IsCompact (H : Set G) → H = K
  test : Submodule ℂ (X → ℂ)
  continuous : ∀ f ∈ test, Continuous f

attribute [instance] Tests.group Tests.topology Tests.topGroup Tests.hausdorff Tests.spaceTopology

namespace Tests

variable (A : Tests.{u,v})

/-- Left translation acts by the inverse. -/
def left : Representation ℂ A.K (A.X → ℂ) where
  toFun k :=
    { toFun := fun f x => f (A.twist.left k.val⁻¹ x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; simp [A.twist.one_left]
  map_mul' k h := by ext f x; simp [A.twist.mul_left]

/-- Right translation acts by the element itself. -/
def right : Representation ℂ A.K (A.X → ℂ) where
  toFun k :=
    { toFun := fun f x => f (A.twist.right x k.val)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; simp [A.twist.right_one]
  map_mul' k h := by ext f x; simp [A.twist.right_mul]

/-- Irreducible compact types at this component. -/
abbrev Types := KType A.K

/-- Membership in the sum of the isotypic spaces on each side, with the same
allowed set on both sides. -/
def HasTypes (Ω : Set A.Types) (f : A.test) : Prop :=
  f.val ∈ (⨆ τ ∈ Ω, CompactSplitting.isotypicPart τ.rep A.left) ∧
  f.val ∈ (⨆ τ ∈ Ω, CompactSplitting.isotypicPart τ.rep A.right)

end Tests

variable {I : Type p} {D : Type q} (A : I → Tests.{u,v})

/-- A finite family of components uses the disjoint union of their compact duals. -/
abbrev Types := Σ i, (A i).Types

/-- Tests on the union of the components. -/
abbrev Source := ∀ i, (A i).test

def HasTypes (Ω : Finset (Types A)) (f : Source A) : Prop :=
  ∀ i, (A i).HasTypes {τ | Sigma.mk i τ ∈ Ω} (f i)

/-- The union of the bi-isotypic test spaces over finite sets of compact types. -/
def KFinite (f : Source A) : Prop := ∃ Ω, HasTypes A Ω f

/-- Scalar coordinates of a Paley–Wiener transform, with the spectral type of each
coordinate. A coordinate includes the point of the complex dual at which to evaluate. -/
structure Spectrum (V : Type*) [AddCommGroup V] [Module ℂ V] where
  Point : Type a
  Label : Type b
  label : Point → Label
  transform : V →ₗ[ℂ] (Point → ℂ)

namespace Spectrum

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (S : Spectrum.{a,b} V)

/-- All coordinates outside the selected spectral types vanish. -/
def Supported (s : Finset S.Label) (f : V) : Prop :=
  ∀ x, S.label x ∉ s → S.transform f x = 0

/-- The image admits truncation by any finite set of spectral types. -/
def AllowsCuts : Prop :=
  ∀ (s : Finset S.Label) (f : V), ∃ g : V,
    (∀ x, S.label x ∈ s → S.transform g x = S.transform f x) ∧ S.Supported s g

/-- The two inclusions of MW IV.3.4 (1)–(2), using representatives of a quotient
class in the lower inclusion. -/
def TypeComparison {K : Type*} (has : Finset K → V → Prop) : Prop :=
  (∀ Ω, ∃ s, ∀ f, has Ω f → S.Supported s f) ∧
  (∀ s, ∃ Ω, ∀ f, S.Supported s f → ∃ g, has Ω g ∧ S.transform g = S.transform f)

end Spectrum

/-- Stable test classes for one datum. `ker` is the subspace killed by the stable
orbital integrals in the geometric application. -/
structure Target extends Tests.{u,v} where
  ker : Submodule ℂ test

namespace Target

variable (B : Target.{u,v})

abbrev Stable := B.test ⧸ B.ker

def Image (Ω : Finset B.Types) (y : B.Stable) : Prop :=
  ∃ g : B.test, B.HasTypes ↑Ω g ∧ B.ker.mkQ g = y

end Target

variable (B : D → Target.{u,v}) (T : ∀ d, Source A →ₗ[ℂ] (B d).Stable)

/-- Finite rows of the transfer relation. A zero row describes an irrelevant Levi.
Only source types over the designated orbit can contribute. -/
structure Rows (S : Spectrum.{a,b} (Source A)) (d : D) (R : Spectrum.{c,e} (B d).Stable) where
  orbit : R.Label → S.Label
  finite : ∀ l, {m | orbit m = l}.Finite
  coeff : R.Point → S.Point →₀ ℂ
  compatible : ∀ y x, x ∈ (coeff y).support → S.label x = orbit (R.label y)
  evaluate : ∀ f y, R.transform (T d f) y =
    ∑ x ∈ (coeff y).support, coeff y x * S.transform f x

/-- The simultaneous conclusions of IV.3.4–5. The reverse direction keeps the
original tuple of transfers and chooses one common source representative. -/
def Control : Prop :=
  (∀ f, KFinite A f → ∀ d, ∃ Ω' : Finset (B d).Types, (B d).Image Ω' (T d f)) ∧
  (∀ Ω, ∃ Ω' : ∀ d, Finset (B d).Types, ∀ f, HasTypes A Ω f →
    ∀ d, (B d).Image (Ω' d) (T d f)) ∧
  (∀ Ω' : ∀ d, Finset (B d).Types, ∃ Ω, ∀ f₀, (∀ d, (B d).Image (Ω' d) (T d f₀)) →
    ∃ f, HasTypes A Ω f ∧ ∀ d, T d f = T d f₀)

/-- Reduction of simultaneous compact type control to the compact and spectral type
comparisons, source truncation and the coordinate formula for transfer. -/
def CompactTransferReductionStatement : Prop :=
  ∀ {I : Type p} {D : Type q} [Finite I] [Finite D]
    (A : I → Tests.{u,v}) (B : D → Target.{u,v})
    (T : ∀ d, Source A →ₗ[ℂ] (B d).Stable)
    (S : Spectrum.{a,b} (Source A)) (R : ∀ d, Spectrum.{c,e} (B d).Stable),
    S.AllowsCuts → S.TypeComparison (HasTypes A) →
    (∀ d, Function.Injective (R d).transform) →
    (∀ d, (R d).TypeComparison (B d).Image) →
    (∀ d, Rows A B T S d (R d)) → Control A B T

end Langlands.Endoscopy.Archimedean.CompactTransfer
