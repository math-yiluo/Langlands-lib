import Langlands.Endoscopy.ECR.SeriesTrace
import Langlands.Endoscopy.ECR.SelectionLinear
import Langlands.Representation.Smooth.Factorization.TwoFactorExistenceProof

/-! # Selection on a finite-length product representation -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open TwistedExtension MeasureTheory HarmonicAnalysis BaseChange MixedProductTensor
universe a b u r
variable {H : Type a} {K : Type b} [Group H] [Group K]
    [TopologicalSpace H] [TopologicalSpace K] {α : MulAut H} {β : MulAut K}

namespace TwistedExtension.Fixed
variable (x : Fixed.{max a b,u} (MulEquiv.prodCongr α β))

/-- A tensor model for a fixed step keeps its original carrier and operator. -/
structure Model where
  S : ModuleCat.{u} ℂ
  W : ModuleCat.{u} ℂ
  σ : Representation ℂ H S
  π : Representation ℂ K W
  admLeft : IsAdmissible σ
  simpleLeft : σ.IsIrreducible
  admRight : IsAdmissible π
  simpleRight : π.IsIrreducible
  equiv : (external σ π).Equiv x.rep.representation

variable [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [IsTopologicalGroup K] [T2Space K] [LocallyCompactSpace K] [TotallyDisconnectedSpace K]

def model : x.Model := by
  apply Classical.choice
  obtain ⟨S,W,σ,π,hs,his,hp,hip,⟨e⟩⟩ :=
    admissibleProductFactorization H K x.rep x.rep.representation x.adm x.simple
  exact ⟨⟨S,W,σ,π,hs,his,hp,hip,e.symm⟩⟩

def piece : TensorPiece.{a,b,u,u,u} α β where
  V := x.rep
  S := x.model.S
  W := x.model.W
  ρ := x.rep.representation
  T := x.twist
  σ := x.model.σ
  π := x.model.π
  simple := x.model.simpleLeft
  adm := x.model.admRight
  tensor := x.model.equiv

end TwistedExtension.Fixed

variable [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [IsTopologicalGroup K] [T2Space K] [LocallyCompactSpace K] [TotallyDisconnectedSpace K]
    {R : Type r} [AddCommGroup R] [Module ℂ R] {τ : Representation ℂ H R}
    (A : TwistedExtension α τ) (ha : IsAdmissible τ) (hi : τ.IsIrreducible)
    (f : List (Fixed.{max a b,u} (MulEquiv.prodCongr α β)))

/-- The selection indexed by fixed steps, with one index per occurrence. -/
def Selection.ofFixed : Selection.{a,b,r,u,u,u,0} α β where
  R := R
  τ := τ
  A := A
  adm := ha
  simple := hi
  I := Fin f.length
  parts i := (f.get i).piece

variable {A ha hi f} {p : List (Paired.{max a b,u} (MulEquiv.prodCongr α β))}
    {B : SmoothRep.{0,max a b,u} ℂ (H × K)}
    {T : TwistedExtension (MulEquiv.prodCongr α β) B.representation}
    [MeasurableSpace K] [BorelSpace K] [MeasurableSpace (H × K)] [BorelSpace (H × K)]
    {ν : Measure (H × K)} [ν.IsHaarMeasure] {μ : Measure K}
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (L : Selector.{a,b,u,u,u,r} β ν μ A ha hi)

/-- The selector evaluates the twisted character of the whole representation
by the multiplicity spaces of the fixed irreducible steps. -/
theorem Selector.apply_series (s : Series B T f p) (h : B.IsAdmissible) :
    L.eval (twistedDistribution ν B.representation h T.op.toLinearMap) =
      (Selection.ofFixed A ha hi f).value μ := by
  rw [s.twisted ν h]
  exact L.apply_sum (fun i : Fin f.length => (f.get i).piece)
    (fun i => (f.get i).adm) (fun i => (f.get i).simple)

/-- The output is independent of the extension of the selector off the
character span for every admissible finite-length input. -/
theorem Selector.eq_of_finiteLength (D : Selector.{a,b,u,u,u,r} β ν μ A ha hi)
    (T : TwistedExtension (MulEquiv.prodCongr α β) B.representation)
    (h : B.IsAdmissible) (hf : B.HasFiniteLength) :
    L.eval (twistedDistribution ν B.representation h T.op.toLinearMap) =
      D.eval (twistedDistribution ν B.representation h T.op.toLinearMap) := by
  obtain ⟨f,p,s⟩ := T.exists_series (B := B) h hf
  rw [L.apply_series s h, D.apply_series s h]

include L in
/-- Even series from different inputs give the same result when their
original twisted characters agree. -/
theorem Selector.series_congr (s : Series B T f p) (h : B.IsAdmissible)
    {C : SmoothRep.{0,max a b,u} ℂ (H × K)}
    {U : TwistedExtension (MulEquiv.prodCongr α β) C.representation}
    {f' : List (Fixed.{max a b,u} (MulEquiv.prodCongr α β))}
    {p' : List (Paired.{max a b,u} (MulEquiv.prodCongr α β))}
    (t : Series C U f' p') (k : C.IsAdmissible)
    (he : twistedDistribution ν B.representation h T.op.toLinearMap =
      twistedDistribution ν C.representation k U.op.toLinearMap) :
    (Selection.ofFixed A ha hi f).value μ = (Selection.ofFixed A ha hi f').value μ := by
  rw [← L.apply_series s h, ← L.apply_series t k, he]

end Langlands.Endoscopy.ECR
