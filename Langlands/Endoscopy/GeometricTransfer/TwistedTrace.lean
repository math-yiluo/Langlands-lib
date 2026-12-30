import Langlands.Endoscopy.GeometricTransfer.RationalJordanSupport
import Langlands.Endoscopy.SimultaneousTransfer.StableRepresentatives
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Twisted traces as Jordan parameters -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open TraceFormula.GeometricKernel

universe u
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} {α : G ≅ G}

/-- A representation together with a possibly singular intertwiner to its twist. -/
structure TwistedTrace (α : G ≅ G) where
  dim : ℕ
  rep : MatrixRepresentation G (Fin dim)
  op : Matrix (Fin dim) (Fin dim) F
  intertwine : ∀ g, op * (rep.rationalMatrix g).val =
    (rep.rationalMatrix (rationalPoints.mapEquiv α g)).val * op

namespace TwistedTrace
variable (T : TwistedTrace α)

/-- Matrix of the translated intertwiner. -/
def matrix (x : rationalPoints G) := (T.rep.rationalMatrix x).val * T.op

def value (x : rationalPoints G) : F := (T.matrix x).trace

theorem matrix_conj (g x : rationalPoints G) :
    T.matrix ((rationalTwist α).conj g x) =
      (T.rep.rationalMatrix g⁻¹).val * T.matrix x * (T.rep.rationalMatrix g).val := by
  change T.matrix (g⁻¹ * x * rationalPoints.mapEquiv α g) = _
  unfold matrix
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, mul_assoc _ _ T.op,
    ← T.intertwine g, ← mul_assoc, mul_assoc _ _ T.op]

theorem conj (g x : rationalPoints G) :
    T.value ((rationalTwist α).conj g x) = T.value x := by
  unfold value
  rw [T.matrix_conj, Matrix.trace_mul_comm, ← mul_assoc, ← Units.val_mul, ← map_mul,
    mul_inv_cancel, map_one, Units.val_one, one_mul]

theorem commute {s g : rationalPoints G} (hg : g ∈ (rationalTwist α).centralizer s) :
    Commute (T.rep.rationalMatrix g).val (T.matrix s) := by
  change g⁻¹ * s * rationalPoints.mapEquiv α g = s at hg
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at hg
  change (T.rep.rationalMatrix g).val * ((T.rep.rationalMatrix s).val * T.op) =
    (T.rep.rationalMatrix s).val * T.op * (T.rep.rationalMatrix g).val
  rw [← mul_assoc, ← Units.val_mul, ← map_mul, ← hg, map_mul, Units.val_mul,
    mul_assoc, ← T.intertwine, mul_assoc]

/-- The trace ignores commuting unipotent perturbations, without a regularity
or semisimplicity assumption on the base point. -/
theorem unipotent {s g : rationalPoints G} (hg : g ∈ (rationalTwist α).centralizer s)
    (hu : unipotentPoint g) : T.value (g * s) = T.value s := by
  have hc := (T.commute hg).sub_left (Commute.one_left _)
  have hn := hc.isNilpotent_mul_right (hu T.dim T.rep)
  have he := (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero
  rw [sub_mul, one_mul, Matrix.trace_sub, sub_eq_zero] at he
  unfold value matrix
  rw [map_mul, Units.val_mul, mul_assoc]
  exact he

theorem jordan [CharZero F] (hG : IsConnectedReductive G) : JordanParameter α T.value where
  decomposes x := by rw [overSemisimple_eq_preimage hG]; exact mem_univ _
  constant _ _ _ hg hu := T.unipotent hg hu

local notation "K" => AlgebraicClosure F
local notation "extG" => rationalExtend F (AlgebraicClosure F) G
local notation "bc" => GroupScheme.baseChange (baseMap F (AlgebraicClosure F))

/-- Traces over the algebraic closure restricted to the original rational points. -/
abbrev Geometric (α : G ≅ G) := TwistedTrace ((bc).mapIso α)

variable (P : Geometric α)

def read (x : rationalPoints G) : K := P.value (extG x)

theorem geometric {x y : rationalPoints G} (h : geometricConjugate α x y) :
    read P y = read P x := by
  obtain ⟨g, hg⟩ := (StableRepresentatives.geometricConjugate_iff _ _ _).mp h
  unfold read
  rw [← hg]
  exact P.conj g _

theorem read_jordan [CharZero F] (hG : IsConnectedReductive G) :
    JordanParameter α (read P) where
  decomposes x := by rw [overSemisimple_eq_preimage hG]; exact mem_univ _
  constant s _ g hg hu := by
    change (rationalTwist α).conj g s = s at hg
    have he := StableRepresentatives.conj_ext α g s
    rw [hg] at he
    change P.value (extG (g * s)) = P.value (extG s)
    rw [map_mul]
    exact P.unipotent he.symm (isUnipotentSection_rationalExtend hG hu)

/-- All geometric traces evaluated at one rational point. -/
def character (α : G ≅ G) (x : rationalPoints G) : Geometric α → K := fun p => read p x

theorem character_geometric {x y : rationalPoints G} (h : geometricConjugate α x y) :
    character α y = character α x := funext fun p => geometric p h

theorem character_jordan [CharZero F] (hG : IsConnectedReductive G) (α : G ≅ G) :
    JordanParameter α (character α) where
  decomposes x := by rw [overSemisimple_eq_preimage hG]; exact mem_univ _
  constant s hs g hg hu := funext fun p => (read_jordan p hG).constant s hs g hg hu

end TwistedTrace
end Langlands.Endoscopy.GeometricTransfer
