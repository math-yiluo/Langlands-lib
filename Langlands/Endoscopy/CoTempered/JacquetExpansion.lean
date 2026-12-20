import Langlands.Endoscopy.CoTempered.JacquetBlock
import Langlands.Endoscopy.Parameter.WeilSpectrum

/-! # Realizing the gamma expansion from the two tensor presentations -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u g r i o w

namespace JacquetGamma
variable {W : Type w}

/-- The two Weil bases on the line changed in the Jacquet step. The label criterion
identifies the existence of an invertible intertwiner before conjugation. -/
structure Line {A : StarFactors.{u}} {φ : Multiset (W × ℕ)} {Δ : Multiset (W × ℤ × ℕ)}
    (H : Family A φ Δ) (b a : W) where
  σ : LRep nonarchimedean (weilSubgroup A.F A.E) A.h
  conjugate : H.τ = match A.lift with
    | none => σ
    | some s => s.conjugateL σ
  trivial : ∀ x : SL₂, σ.val (1,x) = 1
  temp : TemperedL σ
  temp' : TemperedL (H.ρ a)
  self : IsConjugateSelfDual (match A.lift with
    | none => ConjugationData.untwisted _
    | some s => s.lData) σ.val
  self' : IsConjugateSelfDual (match A.lift with
    | none => ConjugationData.untwisted _
    | some s => s.lData) (H.ρ a).val
  simple : (matrixObject (σ.val.comp (MonoidHom.inl (weilSubgroup A.F A.E) SL₂))).IsIrreducible
  simple' : (matrixObject ((H.ρ a).val.comp (MonoidHom.inl (weilSubgroup A.F A.E) SL₂))).IsIrreducible
  label : (∃ (U : Matrix (Fin (H.m a)) (Fin A.h) ℂ) (V : Matrix (Fin A.h) (Fin (H.m a)) ℂ),
      U * V = 1 ∧ V * U = 1 ∧ ∀ w : weilSubgroup A.F A.E,
        U * (σ.val (w,1)).val = ((H.ρ a).val (w,1)).val * U) ↔ b = a

/-- Opposite twists at a fixed Deligne length, with multiplicity retained. -/
def twists (a : W) (c : ℤ) (l : ℕ) : Multiset (W × ℤ × ℕ) :=
  {(a,c,l)} + {(a,-c,l)}

variable [DecidableEq W]

/-- Ordinary parameter change in §7.4, including the final pair when `d = t`. -/
def extendA {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ} (C : StarChain φ p)
    (Δ : Multiset (W × ℤ × ℕ)) : Multiset (W × ℤ × ℕ) :=
  let k := (C.t - C.d)/2
  Δ + (C.m - 1) • twists C.ρ ((C.d : ℤ)-1) 1 + twists C.ρ ((C.d : ℤ)-1+k) (k+1)

/-- The two tensor presentations compare their residue cardinalities and
inertia-fixed spectra, without identifying the dependent coefficient spaces. -/
structure ModelsA (X Y : StarCaseData.{u,g,r,i,o,w} W) (C : StarChain X.φ₀ X.p₀) where
  Δ : Multiset (W × ℤ × ℕ)
  source : Family X.D.factors X.φ₀ (extendA C Δ)
  target : Family Y.D.factors Y.φ₀ Δ
  field : residueCardinality Y.D.factors.F Y.D.factors.E =
    residueCardinality X.D.factors.F X.D.factors.E
  spectrum : target.spectrum = source.spectrum
  line : Line source X.block C.ρ

end JacquetGamma

/-- Produce the multiplicative expansions in case (a) from the two parameter changes. -/
def JacquetExpansionStatement : Prop :=
  InitialTensorStatement.{u,u,w} → WeilSpectrumStatement.{u,u} → JacquetBlockStatement →
  SegmentZetaStatement → ∀ {W : Type w} [DecidableEq W]
    (X Y : StarCaseData.{u,g,r,i,o,w} W) (C : StarChain X.φ₀ X.p₀),
    Y.D.b = X.D.b → Y.φ₀ = JacquetBlocks.residualA X.φ₀ C.ρ C.d C.t C.m →
    JacquetGamma.ModelsA X Y C → Nonempty (JacquetGamma.Expansion X Y C)

end Langlands.Endoscopy.CoTempered
