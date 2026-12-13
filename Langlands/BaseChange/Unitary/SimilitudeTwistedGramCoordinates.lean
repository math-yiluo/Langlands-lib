import Langlands.BaseChange.Unitary.SimilitudeTwistedGramDiagonal

/-! # Twisted Gram coordinates in the norm quotient -/

noncomputable section

open Langlands.CentralSimple Langlands.Shimura Langlands.GroupScheme.TensorGaloisPoint
open Langlands.Algebra (tensorNormUnits)
open Langlands.TraceFormula
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

variable {k K P B R L : Type} [Field k] [Field K] [Field P]
  [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P]
  [Ring B] [Algebra k B] [CommRing R] [Algebra k R] [Field L] [Algebra k L]
  {s : AlgebraInvolution k B} {g : s.similitudes}
  (e : P ≃ₐ[k] s.similitudeCentralizerAlgebra g)
  [FiniteDimensional K P] (σ : L ≃ₐ[k] L) (l : ℕ)

local notation "F" => L ⊗[k] R
local notation "τ" => coefficientConjugate k L R σ
local notation "ι" => cyclicInclusion k L R
local notation "act" => (show (s.baseChange (F)).similitudes →* (s.baseChange (F)).similitudes from s.pointsMap τ)

/-- A reference norm lift with compatible Gram parameter. The reference
need not itself come from a twisted point. -/
structure GramReference where
  unit : Ambient k K P (F)
  parameter : (FixedAlgebra k K (F))ˣ
  norm_eq : ∃ x : Ambient k K P R, IsGramDiagonal e x ∧ IsAmbientCyclicNorm σ l x unit
  resolution_eq : resolution k K P (F) unit = parameter / fixedUnitMap K τ parameter

variable {e σ l}
variable {y z : (s.baseChange (L ⊗[k] R)).similitudes}
variable (r : GramReference (R := R) (K := K) e σ l)

/-- A coordinate relative to the reference, taken modulo the range of the
resolution on the smaller coefficient algebra. -/
def IsTwistedGramCoordinate (y : (s.baseChange (F)).similitudes) (c : NormQuotient k K P R) : Prop :=
  ∃ (w : TwistedGramWitness (R := R) (K := K) e σ l y) (a : (FixedAlgebra k K R)ˣ),
    IsCyclicResolutionCoordinate (fixedUnitMap K ι) (ambientMap τ) (resolution k K P (F))
      r.unit r.parameter w.ambient w.parameter a ∧ QuotientGroup.mk a = c

variable [Algebra.IsQuadraticExtension K P] [Algebra.IsSeparable K P]
  (hn : ∀ p : P, s (e p).val * (e p).val = (e (algebraMap K P (Algebra.norm K p))).val)
  (h : IsCyclicAlgebra σ l) (hd : ResolutionDescent k K P L R σ l)

include hn h hd in
set_option maxHeartbeats 600000 in
theorem exists_twistedGramCoordinate (w : TwistedGramWitness (R := R) (K := K) e σ l y) :
    ∃ c, IsTwistedGramCoordinate r y c := by
  obtain ⟨x, hx, hr⟩ := r.norm_eq
  have hw := w.isAmbientCyclicNorm h hx
  obtain ⟨a, ha⟩ := exists_cyclicResolution_coordinate (q := resolution k K P (F))
    hd.1 hd.2 (resolution_map τ) (Eq.trans hw (Eq.symm hr)) r.resolution_eq (w.resolution_eq hn)
  exact ⟨_, w, a, ha, rfl⟩

variable {r} {c d : NormQuotient k K P R}

include hn h hd in
set_option maxHeartbeats 1200000 in
theorem IsTwistedGramCoordinate.isTwistedConjugate_iff
    (hy : IsTwistedGramCoordinate r y c) (hz : IsTwistedGramCoordinate r z d) :
    IsTwistedConjugate ⊤ act y z ↔ c = d := by
  obtain ⟨w, a, ha, hca⟩ := hy
  obtain ⟨v, b, hb, hcb⟩ := hz
  refine (TwistedGramWitness.isTwistedConjugate_iff (R := R) hn h w v).trans ?_
  rw [← hca, ← hcb]
  exact
    (IsCyclicResolutionCoordinate.equivalent_iff (r := resolution k K P R)
      (q := resolution k K P (F)) hd.1 (resolution_map ι) hd.2.injective ha hb)

end Langlands.BaseChange.Unitary.SimilitudeTorus
