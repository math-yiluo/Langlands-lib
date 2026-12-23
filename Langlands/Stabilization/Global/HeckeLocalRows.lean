import Langlands.Stabilization.Global.HeckeLocal
import Langlands.Stabilization.Global.OrbitProducts
import Langlands.Stabilization.Global.StandardTraceInterpolation

/-! # From standard character expansions to the local orbit rows -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Stabilization.Global

universe i r k z y e w

namespace LocalFamily.Expansion.Rows

variable {A : LocalFamily.{i,r}} {P : LocalFamily.Expansion.{i,r,k,z} A}
  (R : Rows.{i,r,y,k,z} P)

/-- Finite lists of distinct elliptic orbits are presented by standard
modules on ordinary tests before averaging under outer automorphisms. -/
def StandardModels : Prop :=
  ∀ m, ∀ T : Finset (R.O m), ∃ (U : Submodule ℂ (A.H m → ℂ))
    (B : StandardTraces.{0,w} (A.volume m) U ↥T),
    B.Realizes (fun o => R.basis m o.val)

/-- A change of labels matching each occurrence with a standard module
and a lifted triple. The orbit labels include the Levi coordinate. -/
structure Presentation (M : PositiveCharacters.LocalRows.{k,i,e} P.I) where
  orbit : R.Orbit ≃ M.Orbit
  triple : R.J ≃ M.Triple
  label : ∀ b, orbit (R.orbit b) = M.orbit (triple b)
  terms : ∀ l, (R.terms l).image triple = M.terms l
  head : ∀ l, triple (R.head l) = M.first l
  norm : ∀ o, R.norm o = M.orbitNorm (orbit o)
  dim : ∀ o, R.dim o = M.orbitDim (orbit o)
  coeff : ∀ l, ∀ b ∈ R.terms l, R.n l b = M.coeff l (triple b)
  gamma : ∀ b, R.γ b = M.gamma (triple b)

namespace Presentation

variable {R} {M : PositiveCharacters.LocalRows.{k,i,e} P.I} (D : R.Presentation M)

/-- The character identity on the individual test spaces using the
integral inverse transition matrix and the Fourier pairing. -/
def Formula : Prop :=
  ∀ l (g : ∀ m, ↥(A.Q m)),
    Langlands.Analysis.OperatorIdeals.operatorTrace ((P.rep l).act (g (P.coord l))) =
      ∑ b ∈ M.terms l, let j := D.triple.symm b
        (M.n l (M.standard b) : ℂ) * M.pairing b * M.gamma b *
          (R.lift j).value (R.descend j (g (R.ambient j)))

end Presentation
end LocalFamily.Expansion.Rows

namespace PositiveCharacters.LocalRows

/-- Finiteness of the adjoint orbit classes, using a class label that
is constant across nonzero occurrences of one character. -/
def FiniteClasses {I : Type k} (M : LocalRows.{k,i,e} I) : Prop :=
  ∃ (C : Type i) (q : M.Orbit → C), (∀ c, {o | q o = c}.Finite) ∧
    ∀ l, ∀ b ∈ M.terms l, M.coeff l b ≠ 0 → q (M.orbit b) = q (M.leading l)

end PositiveCharacters.LocalRows

def HeckeLocalRowsStatement : Prop :=
  OrbitProductsStatement.{0,0,0,k,0,0,i,e,0,0,0,0,0,0,0,0,0} →
  StandardTraceInterpolationStatement.{0,w,y} →
  Spectral.FiniteRankSeparationStatement.{0,w,0} →
  LocalTraceInterpolationStatement.{0,0,0,0,0} →
  ∀ {A : LocalFamily.{i,r}} {P : LocalFamily.Expansion.{i,r,k,z} A}
    (R : LocalFamily.Expansion.Rows.{i,r,y,k,z} P),
    (LocalFamily.Expansion.Rows.StandardModels.{i,r,k,z,y,w} R → R.Interpolates) ∧
    ∀ {M : PositiveCharacters.LocalRows.{k,i,e} P.I} (D : R.Presentation M),
      R.Triangular ∧
      (∀ l, D.orbit (R.leading l) = M.leading l) ∧
      (∀ o l, R.entry o l = M.entry (D.orbit o) l) ∧
      (M.FiniteClasses → R.FiniteBlocks) ∧
      (D.Formula → R.Expands)

end Langlands.Stabilization.Global
