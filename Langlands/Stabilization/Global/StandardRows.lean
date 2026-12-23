import Langlands.Stabilization.Global.StandardFourier
import Langlands.Stabilization.Global.HeckeLocalRows

/-! # Local rows from standard modules and elliptic descent -/

noncomputable section
set_option autoImplicit false
open scoped Classical ComplexOrder
open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.Ordinary.WeightedCharacter

namespace Langlands.Stabilization.Global
universe i r k z y t

namespace LocalFamily.Expansion
variable {A : LocalFamily.{i,r}} (P : Expansion.{i,r,k,z} A)

/-- The Langlands expansion before finite Fourier inversion. Each standard
character is given by a label of an induced block on its ambient group. -/
structure Standards where
  Std : Type i
  coord : Std → A.E
  block : ∀ a, InducingBlock.{y,t} (A.volume (coord a)) (A.Q (coord a))
  label : ∀ a, (block a).Label
  norm : Std → ℝ
  dim : Std → ℕ
  lead : P.I → Std
  n : P.I → Std →₀ ℤ
  unit : ∀ l, n l (lead l) = 1
  lower : ∀ l a, n l a ≠ 0 → a ≠ lead l → norm a < norm (lead l)
  ambient : ∀ l a, n l a ≠ 0 → coord a = P.coord l
  formula : ∀ l (g : ∀ m, ↥(A.Q m)), operatorTrace ((P.rep l).act (g (P.coord l))) =
    ∑ a ∈ (n l).support, (n l a : ℂ) * (block a).standard (label a) (g (coord a))
  Class : Type i
  key : Std → Class
  same : ∀ l a, n l a ≠ 0 → key a = key (lead l)

namespace Standards
variable {P} (S : Standards.{i,r,k,z,y,t} P)

/-- The various placements of each lifted triple on elliptic Levi data.
The weight includes the adjustment for repeated embeddings. -/
structure Descent where
  O : A.E → Type
  basis : ∀ m, O m → LiftedTrace.{y} (A.volume m) (A.Q m)
  ordinary : ∀ m, Submodule ℂ (A.H m → ℂ)
  norm : (Σ m, O m) → ℝ
  dim : (Σ m, O m) → ℕ
  trivial : (Σ m, O m) → Prop
  key : (Σ m, O m) → S.Class
  finite : ∀ c, {o | key o = c}.Finite
  Emb : ∀ a, (S.block a).Lift → Type
  [embFinite : ∀ a r, Fintype (Emb a r)]
  select : ∀ a, Emb a (S.block a).first
  orbit : (Σ a, Σ r, Emb a r) → Σ m, O m
  descend : ∀ b, A.Q (S.coord b.1) →ₗ[ℂ] ordinary (orbit b).1
  lift : ∀ b, LiftedTrace.{y} (A.volume (orbit b).1) (ordinary (orbit b).1)
  γ : (Σ a, Σ r, Emb a r) → ℝ
  positive : ∀ b, 0 < γ b
  same : ∀ b, key (orbit b) = S.key b.1
  exponent : ∀ b, norm (orbit b) = S.norm b.1
  contains : ∀ b, S.dim b.1 ≤ dim (orbit b)
  equal : ∀ b, dim (orbit b) = S.dim b.1 ↔ (S.block b.1).pick b.2.1.val = 1
  identity : ∀ b, (S.block b.1).pick b.2.1.val = 1 → trivial (orbit b)
  constantTerm : ∀ a (r : (S.block a).Lift) (f : A.Q (S.coord a)),
    (S.block a).total.atLift ((S.block a).pick r.val) f =
      ∑ e : Emb a r, let b := (⟨a,r,e⟩ : Σ a, Σ r, Emb a r)
        (γ b : ℂ) * (lift b).value (descend b f)

attribute [instance] Descent.embFinite

namespace Descent
variable {S} (D : S.Descent)

abbrev Occurrence := Σ a, Σ r, D.Emb a r

def terms (l : P.I) : Finset D.Occurrence :=
  (S.n l).support.sigma fun _ => Finset.univ

def first (l : P.I) : D.Occurrence :=
  ⟨S.lead l,(S.block (S.lead l)).first,D.select (S.lead l)⟩

def pairing (b : D.Occurrence) : ℂ := (S.block b.1).pairing (S.label b.1) b.2.1

/-- The sign and the representative choice at the identity lift. -/
structure Leading : Prop where
  positive : ∀ b : D.Occurrence, (S.block b.1).pick b.2.1.val = 1 → 0 < D.pairing b
  first : ∀ a, (S.block a).pick (S.block a).first.val = 1

/-- The local standard and triple indices used in the leading-row order. -/
def model (h : D.Leading) : PositiveCharacters.LocalRows.{k,i,i} P.I where
  Orbit := Σ m, D.O m
  trivial := D.trivial
  Std := S.Std
  Triple := D.Occurrence
  terms := D.terms
  standard := Sigma.fst
  orbit := D.orbit
  gamma := D.γ
  positive := D.positive
  norm := S.norm
  dim := S.dim
  orbitNorm := D.norm
  orbitDim := D.dim
  lead := S.lead
  n l := S.n l
  unit := S.unit
  lower := S.lower
  pairing := D.pairing
  support b _ := ⟨D.exponent b,D.contains b⟩
  identity b _ he := ⟨D.identity b ((D.equal b).mp he),h.positive b ((D.equal b).mp he)⟩
  first := D.first
  occurs l := by
    refine ⟨Finset.mem_sigma.mpr ⟨Finsupp.mem_support_iff.mpr ?_,Finset.mem_univ _⟩,
      rfl,(h.positive _ (h.first _)).ne'⟩
    exact (S.unit l).symm ▸ (one_ne_zero : (1 : ℤ) ≠ 0)
  dimension l := (D.equal _).mpr (h.first _)

/-- Character rows with one occurrence per standard module, essential
lift in the cover and placement in the ambient group. -/
def rows (h : D.Leading) : Rows.{i,r,y,k,z} P where
  O := D.O
  basis := D.basis
  J := D.Occurrence
  ambient b := S.coord b.1
  orbit := D.orbit
  ordinary := D.ordinary
  descend := D.descend
  lift := D.lift
  γ := D.γ
  positive := D.positive
  terms := D.terms
  belongs l b hb := S.ambient l b.1 (Finsupp.mem_support_iff.mp (Finset.mem_sigma.mp hb).1)
  n := (D.model h).coeff
  head := D.first
  diagonal l := by
    refine ⟨((D.model h).occurs l).1,?_⟩
    change (S.n l (S.lead l) : ℂ) * D.pairing (D.first l) ≠ 0
    rw [S.unit, Int.cast_one, one_mul]
    exact ((D.model h).occurs l).2.2
  norm := D.norm
  dim := D.dim

/-- The presentations use the same orbit and occurrence labels. -/
def presentation (h : D.Leading) : (D.rows h).Presentation (D.model h) where
  orbit := Equiv.refl _
  triple := Equiv.refl _
  label _ := rfl
  terms l := by
    ext b
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ha
    · exact fun hb => ⟨b,hb,rfl⟩
  head _ := rfl
  norm _ := rfl
  dim _ := rfl
  coeff _ _ _ := rfl
  gamma _ := rfl

end Descent
end Standards
end LocalFamily.Expansion

/-- Construction of the local character formula on arbitrary individual
tests, with finite classes for the regrouping. -/
def StandardRowsStatement : Prop :=
  StandardFourierStatement.{y,t} → RGroup.TraceStatement.{0,0,y,t} →
  ∀ {A : LocalFamily.{i,r}} {P : LocalFamily.Expansion.{i,r,k,z} A}
    {S : LocalFamily.Expansion.Standards.{i,r,k,z,y,t} P} (D : S.Descent),
    ∃ h : D.Leading, (D.presentation h).Formula ∧ (D.model h).FiniteClasses

end Langlands.Stabilization.Global
