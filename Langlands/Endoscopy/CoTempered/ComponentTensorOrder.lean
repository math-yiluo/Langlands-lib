import Langlands.Endoscopy.CoTempered.InitialTensor
import Langlands.Endoscopy.Parameter.WeilSpectrum
import Langlands.Endoscopy.Parameter.GammaProduct

/-! # Counting the poles of a specialized GL block tensored with a residual parameter -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure
open scoped Classical
universe u v w

/-- `P` detects the isomorphism class dual to the GL Weil representation `τ`,
which already includes conjugation. The residual line need not be self-dual. -/
def ComponentWeilLine {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {h m : ℕ} (τ : LRep nonarchimedean (weilSubgroup F E) h)
    (ρ : LRep nonarchimedean (weilSubgroup F E) m) (P : Prop) : Prop :=
  TemperedL ρ ∧ (matrixObject (ρ.val.comp (MonoidHom.inl (weilSubgroup F E) SL₂))).IsIrreducible ∧
  ∃ (σ : LRep nonarchimedean (weilSubgroup F E) h) (A : ComplexGL h),
    (∀ w : weilSubgroup F E, A.val * (σ.val (w,1)).val =
      ((τ.val (w,1))⁻¹).val.transpose * A.val) ∧
    (matrixObject (σ.val.comp (MonoidHom.inl (weilSubgroup F E) SL₂))).IsIrreducible ∧
    ((∃ (U : Matrix (Fin m) (Fin h) ℂ) (V : Matrix (Fin h) (Fin m) ℂ),
       U * V = 1 ∧ V * U = 1 ∧ ∀ w : weilSubgroup F E,
         U * (σ.val (w,1)).val = (ρ.val (w,1)).val * U) ↔ P)

/-- A doubled twist `c` and a Deligne length `d` allow a pole at one
for the GL string of length `n` precisely in this range and parity. -/
def ComponentPole (n : ℕ) (c : ℤ) (d : ℕ) : Prop :=
  let k := (n : ℤ) + c + d
  0 ≤ k ∧ k < 2 * (n : ℤ) ∧ Even k

/-- Count matching residual blocks with multiplicities. -/
def componentPoleCount {W : Type w} (b : W) (n : ℕ) (Δ : Multiset (W × ℤ × ℕ)) : ℤ :=
  (Δ.map fun t => if b = t.1 ∧ ComponentPole n t.2.1 t.2.2 then (1 : ℤ) else 0).sum

/-- Compute the signed order at one on tensor presentations with arbitrary
residual twists and Deligne lengths, testing only lines occurring in the multiset. -/
def ComponentTensorOrderStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)
    {N M h : ℕ} {W : Type w} {m : W → ℕ}
    (φ : LRep nonarchimedean (weilSubgroup F E) N) (χ : LRep nonarchimedean (weilSubgroup F E) M)
    (τ : LRep nonarchimedean (weilSubgroup F E) h)
    (ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b))
    (n : ℕ) (b : W) (Δ : Multiset (W × ℤ × ℕ)),
    (∀ x : SL₂, τ.val (1,x) = 1) → TemperedL τ → InitialGLShape F E φ τ n →
    InitialFamilyShape F E χ ρ Δ →
    (∀ t ∈ Δ, (∀ x : SL₂, (ρ t.1).val (1,x) = 1) ∧ ComponentWeilLine τ (ρ t.1) (b = t.1)) →
    artinOrder.{u,v} F E (tensorL φ χ) = -componentPoleCount b n Δ

end Langlands.Endoscopy.CoTempered
