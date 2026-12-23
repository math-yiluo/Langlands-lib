import Langlands.Stabilization.Local.WeightedCharacters.EndoscopicComparison
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Endoscopic splitting and the fixed-centre square over places -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Coefficient MeasureTheory Classical Finset

universe k i w y

/-- Elliptic translates over a fixed endoscopic Levi, in coordinates on the
original and endoscopic fixed centres. The support may be restricted to
translates contributing to one tuple of local Levis. -/
structure CentreTranslates (W : Type k) [Group W] [TopologicalSpace W] where
  M : Elliptic W
  T : Type
  [comm : CommGroup T]
  original : T ≃* twistFixed M.L
  Z : Type
  [comm' : CommGroup Z]
  endoscopic : Z ≃* fixedH M.D
  A : Subgroup T
  S : Finset (T ⧸ A)
  G : ↥S → Elliptic W
  B : ↥S → Subgroup Z
  r : ∀ s, (T ⧸ A) →* Z ⧸ B s
  surj : ∀ s, Function.Surjective (r s)
  order : ∀ s, barredCentreOrder (G s).D = Nat.card (r s).ker * barredCentreOrder M.D

attribute [instance] CentreTranslates.comm CentreTranslates.comm'

variable {W : Type k} [Group W] [TopologicalSpace W]
  {ι : Type i} [Fintype ι] {V : ι → Type w} [∀ v, Group (V v)] [∀ v, TopologicalSpace (V v)]

def CentreTranslates.sum (P : CentreTranslates W) (f : ↥P.S → ℂ) :=
  ∑ s, (P.G s).weight P.M * f s

/-- The localization maps for a contributing tuple. `q` is the original
localization and `q'` the stable one at each global parameter. -/
structure PlaceTransfer (P : CentreTranslates W) (L : ∀ v, CentreTranslates (V v)) where
  q : (P.T ⧸ P.A) →* ∀ v, (L v).T ⧸ (L v).A
  onto : Function.Surjective q
  finite : Finite q.ker
  support : ∀ s, s ∈ P.S ↔ ∀ v, q s v ∈ (L v).S
  q' : ∀ s : ↥P.S, (P.Z ⧸ P.B s) →* ∀ v,
    (L v).Z ⧸ (L v).B ⟨q s.val v, (support s.val).mp s.property v⟩
  square : ∀ s z v, (L v).r ⟨q s.val v, (support s.val).mp s.property v⟩ (q z v) =
    q' s (P.r s z) v

namespace PlaceTransfer

variable {P : CentreTranslates W} {L : ∀ v, CentreTranslates (V v)} (X : PlaceTransfer P L)

def project (s : ↥P.S) (v : ι) : ↥(L v).S :=
  ⟨X.q s.val v, (X.support s.val).mp s.property v⟩

/-- The semi-global stable splitting factor on the common real spaces. -/
def e (d : ℝ) (s : ↥P.S) : ℂ := (d : ℂ) / Nat.card (X.q' s).ker

def product (f : ∀ v, ↥(L v).S → ℂ) (s : ↥P.S) := ∏ v, f v (X.project s v)

end PlaceTransfer

/-- MW X.4.7 (2), p. 1199. The coefficient calculation of VI.4.5 for a
fixed tuple, including the product of local invariant stable evaluations
integrated over a height fibre. -/
def PlaceTransferStatement : Prop :=
  ∀ {W : Type k} [Group W] [TopologicalSpace W]
    {ι : Type i} [Fintype ι] {V : ι → Type w} [∀ v, Group (V v)] [∀ v, TopologicalSpace (V v)]
    {P : CentreTranslates W} {L : ∀ v, CentreTranslates (V v)} (X : PlaceTransfer P L),
    (∀ s, Function.Surjective (X.q' s) ∧ Finite (X.q' s).ker ∧
      (P.G s).weight P.M * X.e 1 s = (Nat.card X.q.ker : ℂ)⁻¹ *
        ∏ v, ((L v).G (X.project s v)).weight (L v).M) ∧
    (∀ t : ∀ v, ↥(L v).S, (univ.filter fun s => X.project s = t).card = Nat.card X.q.ker) ∧
    (∀ (d : ℝ) (f : ∀ v, ↥(L v).S → ℂ), P.sum (fun s => X.e d s * X.product f s) =
      (d : ℂ) * ∏ v, (L v).sum (f v)) ∧
    ∀ (d : ℝ) {Y : Type y} [MeasurableSpace Y] (μ : Measure Y) (f : Y → ∀ v, ↥(L v).S → ℂ),
      (∀ s, Integrable (fun y => X.product (f y) s) μ) →
      Integrable (fun y => ∏ v, (L v).sum (f y v)) μ ∧
      P.sum (fun s => X.e d s * ∫ y, X.product (f y) s ∂μ) =
        (d : ℂ) * ∫ y, ∏ v, (L v).sum (f y v) ∂μ

end Langlands.Stabilization.Local.WeightedCharacters
