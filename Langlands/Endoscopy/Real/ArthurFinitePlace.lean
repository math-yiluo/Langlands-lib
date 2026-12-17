import Langlands.Endoscopy.Parameter.GlobalGL
import Langlands.HarmonicAnalysis.Basic
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup

/-! # Character sums and finite centralizers in Arthur's auxiliary localizations -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real

open HarmonicAnalysis Parameter Parameter.GlobalGL LocalKind

universe u v w

namespace ArthurPlace

variable {K : Type u} [Field K] [TopologicalSpace K] {N : ℕ}

/-- Ramification is tested on the full integral unit group, including at dyadic places. -/
def Ramified [ValuativeRel K] (χ : Quasicharacter K) : Prop :=
  ∃ x : Kˣ, ValuativeRel.valuation K (x : K) = 1 ∧ χ x ≠ 1

/-- Count occurrences in the subparameter. -/
def Sparse [ValuativeRel K] (s : Multiset (Quasicharacter K)) : Prop := by
  classical
  exact (s.filter Ramified).card ≤ 1

/-- One occurrence of each *global* block, even if local constituents coincide. -/
def once {C : CuspidalData.{v}} (φ : FormalSum C.Class) : FormalSum C.Class := by
  classical
  exact φ.dedup

/-- A diagonal representative of a generic localized block. `ab` goes from the Weil group
onto the multiplicative group of the field, in the Artin convention. -/
def DiagonalBlock {W : Type w} [Group W] [TopologicalSpace W] (ab : W →* Kˣ)
    (b : Block (LocalLabel nonarchimedean W)) (χ : Fin b.m → Quasicharacter K) : Prop :=
  b.n = 1 ∧ ∃ r : LRep nonarchimedean W b.m, lClassOf r = b.label ∧
    ∀ t : LSource nonarchimedean W, (r.val t).val =
      Matrix.diagonal fun i => (χ i (ab (weilProj nonarchimedean W t)) : ℂ)

/-- Expand each local block once per occurrence, with all its diagonal entries. -/
def expand {W : Type w} [Group W] [TopologicalSpace W]
    (entries : ∀ b : Block (LocalLabel nonarchimedean W), Fin b.m → Quasicharacter K)
    (s : FormalSum (LocalLabel nonarchimedean W)) : Multiset (Quasicharacter K) :=
  s.bind fun b => Finset.univ.val.map (entries b)

/-- Coordinates adapted to the invariant forms on the orthogonal and symplectic parts.
Choose hyperbolic pairs maximally within the orthogonal self-dual isotypic spaces. -/
structure Coordinates (K : Type u) [Field K] [TopologicalSpace K] (N : ℕ) where
  χ : Fin N → Quasicharacter K
  symplectic : Fin N → Bool
  mate : Fin N → Fin N
  involution : Function.Involutive mate
  samePart : ∀ i, symplectic (mate i) = symplectic i
  dual : ∀ i x, χ (mate i) x = (χ i x)⁻¹
  weight : Fin N → ℂˣ
  symmetry : ∀ i, (weight (mate i) : ℂ) =
    if symplectic i then -(weight i : ℂ) else (weight i : ℂ)
  maximal : ∀ i j, mate i = i → mate j = j → χ i = χ j → i = j

/-- Matrix of the direct sum of the symmetric and alternating forms. -/
def Coordinates.gram (D : Coordinates K N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => if D.mate i = j then (D.weight i : ℂ) else 0

def Coordinates.image (D : Coordinates K N) (x : Kˣ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i => (D.χ i x : ℂ)

/-- Commuting matrices in the dual group, in the standard representation. -/
def Coordinates.Centralizer (D : Coordinates K N) :=
  {g : ComplexGL N // g.val.det = 1 ∧
    (∀ i j, D.symplectic i ≠ D.symplectic j → g.val i j = 0) ∧
    g.val.transpose * D.gram * g.val = D.gram ∧
    ∀ x, g.val * D.image x = D.image x * g.val}

/-- The simple orthogonal datum with a composite parameter of distinct characters. -/
def Coordinates.Residual (D : Coordinates K N) : Prop :=
  (∀ i, D.mate i = i ∧ D.symplectic i = false) ∧ Function.Injective D.χ ∧
    ∀ i x, D.χ i x ^ 2 = 1

/-- The data required at one finite place. The two sums use the very same local map
and the same diagonal decompositions. -/
structure Localization (C : CuspidalData.{v}) (φ : FormalSum C.Class) (N : ℕ) where
  K : Type u
  [field : Field K]
  [topology : TopologicalSpace K]
  [valuation : ValuativeRel K]
  [localField : IsNonarchimedeanLocalField K]
  [charZero : CharZero K]
  W : Type w
  [group : Group W]
  [weilTopology : TopologicalSpace W]
  ab : W →* Kˣ
  onto : Function.Surjective ab
  components : Components C nonarchimedean W
  generic : Generic φ
  selfDual : ∀ b ∈ φ, dualBlock C b = b
  degree_eq : degree φ = N
  entries : ∀ b : Block (LocalLabel nonarchimedean W), Fin b.m → Quasicharacter K
  diagonal : ∀ b ∈ localize components φ, DiagonalBlock ab b (entries b)
  coords : Coordinates K N
  full : Finset.univ.val.map coords.χ = expand entries (localize components φ)
  sparse : Sparse (expand entries (localize components (once (C := C) φ)))

attribute [instance] Localization.field Localization.topology Localization.valuation
  Localization.localField Localization.charZero Localization.group Localization.weilTopology

end ArthurPlace

open ArthurPlace

/-- There are at most two unramified characters of square one, and at most one more
character in the specified subparameter can be ramified. -/
def ArthurCharacterBoundStatement : Prop :=
  ∀ {K : Type u} [Field K] [TopologicalSpace K] [ValuativeRel K]
    [IsNonarchimedeanLocalField K] [CharZero K] {N : ℕ}
    (s : Multiset (Quasicharacter K)) (χ : Fin N → Quasicharacter K),
    Sparse s → (∀ i, χ i ∈ s) → Function.Injective χ → (∀ i x, χ i x ^ 2 = 1) → N ≤ 3

/-- The finite-centralizer alternative of Arthur, p. 358, for degree greater than one. -/
def ArthurFinitePlaceStatement : Prop :=
  ArthurCharacterBoundStatement.{u} →
  ∀ {C : CuspidalData.{v}} {φ : FormalSum C.Class} {N : ℕ}
    (L : ArthurPlace.Localization.{u,v,w} C φ N), 1 < N → Finite L.coords.Centralizer →
      L.coords.Residual ∧ (N = 2 ∨ N = 3)

end Langlands.Endoscopy.Real
