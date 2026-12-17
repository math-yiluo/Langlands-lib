import Langlands.Endoscopy.Real.MixedUnitaryAlternant
import Mathlib.Data.Finset.Powerset

/-! Absolute entries and packet characters in compact torus coordinates. -/

noncomputable section
namespace Langlands.Endoscopy.Real.MixedUnitary
open Shimura.KottwitzDual
open scoped Matrix Classical

variable {n a b : ℕ}

def jDiag (n : ℕ) (i : Fin n) : ℂ := Complex.I ^ twiceRho n i

def liftTuple (z : Fin n → ℂ) (i : Fin n) : ℂ := z i / jDiag n i

def Lifts (u y : Fin n → ℂ) : Prop := ∀ i, u i ^ 2 = y i

def qSign (n : ℕ) : ℂ := (-1 : ℂ) ^ ((n / 2) * (n - n / 2))

def epsilon (a b : ℕ) : ℂ := Complex.I ^
  (((a / 2 : ℕ) : ℤ) + (b / 2 : ℕ) - ((a + b) / 2 : ℕ))

/-- Angular exponent of the two toral embeddings' quotient. -/
def defect (d : Datum a b) : Fin (a + b) → ℤ :=
  Fin.append (fun _ => d.e - b) (fun _ => d.f + a)

def minusProduct (d : Datum a b) (x : Fin (a + b) → ℂ) : ℂ :=
  ∏ i, if Odd (defect d i) then x i else 1

def splitting (d : Datum a b) : ℂ :=
  minusProduct d fun i => jDiag (a + b) i * (-Complex.I) ^ twiceRho (a + b) i

def angular (x : ℂ) : ℂ := x / (‖x‖ : ℂ)

def cross (a b : ℕ) (F : ℂ → ℂ → ℂ) (x : Fin (a + b) → ℂ) : ℂ :=
  ∏ i, ∏ j, F (fstBlock a b x i) (sndBlock a b x j)

def rootII (x y : ℂ) : ℂ := angular ((x / y - 1) / (-Complex.I))

def rootIV (x y : ℂ) : ℂ := (‖x / y - 1‖ : ℂ)

/-- Separate the reference character from the change of rational orbit. -/
def invIII (d : Datum a b) (t u : Fin (a + b) → ℂ) : ℂ :=
  (∏ i, u i ^ defect d i) * minusProduct d (fun i => t i / u i)

structure Entries where
  eps : ℂ
  Inew : ℂ
  II : ℂ
  IIIinv : ℂ
  IV : ℂ
  jac : ℂ
  fullRatio : ℂ

def Entries.artin (E : Entries) : ℂ := E.eps * E.Inew⁻¹ * E.II * E.IIIinv * E.IV

def Entries.pullback (E : Entries) : ℂ := E.artin * E.jac / E.fullRatio

/-- Pointwise input for a matching stable class, with coordinates already in block order. -/
def Absolute (d : Datum a b) (z u : Fin (a + b) → ℂ) (E : Entries) : Prop :=
  Lifts u (normTuple z) ∧
  E.eps = epsilon a b ∧ E.Inew = splitting d ∧
  E.II = cross a b rootII (normTuple z) ∧ E.IIIinv = invIII d (liftTuple z) u ∧
  E.IV = cross a b rootIV (normTuple z) ∧
  E.jac = 2 ^ (a + b) ∧ E.fullRatio = 2 ^ (a + b) * E.IV ^ 2

def difference (x y : ℂ) : ℂ := x / y - y / x

def localScalar (d : Datum a b) (t : Fin (a + b) → ℂ) : ℂ :=
  qSign (a + b) * qSign a * qSign b *
  (∏ i, fstBlock a b t i ^ d.e) * (∏ j, sndBlock a b t j ^ d.f) /
  cross a b difference t

/-- Pinned diagonalization and reduction from individual absolute entries. -/
def FactorStatement : Prop :=
  (∀ n : ℕ, ∃ h : GeneralLinear n ℂ, h.valᴴ * h.val = 1 ∧ h.val.det = 1 ∧
    (h⁻¹ * signedAntidiagonalUnit n ℂ * h).val = Matrix.diagonal (jDiag n)) ∧
  ∀ (a b : ℕ) (d : Datum a b) (z : Fin (a + b) → ℂ), Regular z →
    Lifts (liftTuple z) (normTuple z) ∧
    Regular (fstBlock a b (liftTuple z)) ∧ Regular (sndBlock a b (liftTuple z)) ∧
    splitting d = 1 ∧ epsilon a b = qSign (a + b) * qSign a * qSign b * Complex.I ^ (a*b) ∧
    ∀ (u : Fin (a + b) → ℂ) (E : Entries), Absolute d z u E →
      E.IV ≠ 0 ∧ E.IIIinv = ∏ i, liftTuple z i ^ defect d i ∧
      E.pullback = localScalar d (liftTuple z)

def denominator (t : Fin n → ℂ) : ℂ :=
  ∏ i, ∏ j ∈ Finset.univ.filter (i < ·), difference (t i) (t j)

def stable (l : Fin n → ℤ) (t : Fin n → ℂ) : ℂ :=
  qSign n * alternant l t / denominator t

/-- Use a signature basis with the smaller part first. -/
def labels (n : ℕ) := Finset.powersetCard (n / 2) (Finset.univ : Finset (Fin n))

def label (w : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (Finset.univ.filter (fun i : Fin n => i.val < n / 2)).image w

abbrev Members (n : ℕ) := Finset (Fin n) → (Fin n → ℂ) → ℂ

def packet (F : Members n) (y : Fin n → ℂ) : ℂ := ∑ s ∈ labels n, F s y

def Individual (l : Fin n → ℤ) (F : Members n) : Prop :=
  ∀ (t : Fin n → ℂ), Regular t → ∀ s ∈ labels n,
    F s (fun i => t i ^ 2) = qSign n *
      (∑ w : Equiv.Perm (Fin n) with label w = s,
        ((Equiv.Perm.sign w : ℤ) : ℂ) * ∏ i, t i ^ l (w i)) / denominator t

def StableStatement : Prop :=
  ∀ (n : ℕ) (l : Fin n → ℤ), Discrete l → ∀ F : Members n, Individual l F →
    ∀ (t : Fin n → ℂ), Regular t → denominator t ≠ 0 ∧
      packet F (fun i => t i ^ 2) = stable l t

def term (d : Datum a b) (t : Fin (a + b) → ℂ) : ℂ :=
  localScalar d t * stable d.l (fstBlock a b t) * stable d.h (sndBlock a b t)

def minorProduct (d : Datum a b) (z : Fin (a + b) → ℂ) (w : Shuffle a b) : ℂ :=
  ((Equiv.Perm.sign w.val : ℤ) : ℂ) *
  alternant (fstBlock a b d.weights) (fstBlock a b (z ∘ w.val)) *
  alternant (sndBlock a b d.weights) (sndBlock a b (z ∘ w.val))

def ShuffleStatement : Prop :=
  ∀ (a b : ℕ) (d : Datum a b), (∃ m, d.Ordered m) ∧
    ∀ z : Fin (a + b) → ℂ, Regular z →
      (∀ w : Shuffle a b, term d (liftTuple (z ∘ w.val)) =
        phase d.weights * minorProduct d z w / denominator z) ∧
      (∑ w : Shuffle a b, minorProduct d z w) = alternant d.weights z ∧
      alternant (twiceR (a + b)) z ≠ 0 ∧
      ∀ m, d.Ordered m →
        (∑ w : Shuffle a b, term d (liftTuple (z ∘ w.val))) = closed m z

def geometric (z : Fin (a + b) → ℂ) (E : Shuffle a b → Entries)
    (F : Members a) (G : Members b) : ℂ :=
  ∑ w : Shuffle a b, (E w).pullback * packet F (fstBlock a b (normTuple (z ∘ w.val))) *
    packet G (sndBlock a b (normTuple (z ∘ w.val)))

def ReductionStatement : Prop := FactorStatement ∧ StableStatement ∧ ShuffleStatement

/-- Pointwise assembly, conditional on the three finite calculations and the application inputs. -/
theorem geometric_eq_closed (H : ReductionStatement) (d : Datum a b)
    (m : Fin (a + b) → ℤ) (hm : d.Ordered m) (z : Fin (a + b) → ℂ) (hz : Regular z)
    (E : Shuffle a b → Entries) (hE : ∀ w : Shuffle a b, ∃ u, Absolute d (z ∘ w.val) u (E w))
    (F : Members a) (G : Members b) (hF : Individual d.l F) (hG : Individual d.h G) :
    geometric z E F G = closed m z := by
  obtain ⟨hf, hs, hw⟩ := H
  refine Eq.trans ?_ (((hw a b d).2 z hz).2.2.2 m hm)
  apply Finset.sum_congr rfl
  intro w _
  obtain ⟨u, hu⟩ := hE w
  have hr : Regular (z ∘ w.val) := ⟨fun i => hz.1 _, hz.2.comp w.val.injective⟩
  obtain ⟨hl, ha, hb, _, _, he⟩ := hf.2 a b d _ hr
  have hy : normTuple (z ∘ w.val) = fun i => liftTuple (z ∘ w.val) i ^ 2 :=
    funext fun i => (hl i).symm
  rw [(he u _ hu).2.2, hy]
  exact congrArg₂ (· * ·) (congrArg (_ * ·) (hs a d.l d.left F hF _ ha).2)
    (hs b d.h d.right G hG _ hb).2

end Langlands.Endoscopy.Real.MixedUnitary
