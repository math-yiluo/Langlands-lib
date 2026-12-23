import Langlands.Covering.KazhdanPatterson.KPJointScaledRows
import Langlands.Covering.KazhdanPatterson.KPSignedPacketMomentStatement

/-! # The fixed Weyl terms in a comparison of two cell integrals -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Real
namespace Langlands.KazhdanPatterson
open RankTwoMoments

/-- A scaled complementary integral with a single truncation formula on its
spectral rows. The numerator `c` records the first crossed Weyl term. -/
def KPCellLineRows {W I : Type} (v : I → ℝ → W → Pair) (c : I → ℝ → ℂ)
    (L : ℝ → List (W × ℕ × ℤ) → ℂ) : Prop :=
  let Words := List (W × ℕ × ℤ)
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : MeasurableSpace X) (_ : SecondCountableTopology X)
    (_ : BorelSpace X) (μ : Measure X) (_ : IsFiniteMeasure μ) (P : PeriodCells X)
    (_ : MeasurableSpace I) (_ : MeasurableSingletonClass I) (_ : Countable I)
    (hv : ∀ i w, UnitaryLine fun t => v i t w) (s : Words → ℂ)
    (T : Words → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (D : ℝ → Set X) (p q : X × I × ℝ → ℂ)
    (a b d : I → ℝ → ℂ),
    (∀ l, s l ≠ 0) ∧ (∀ R l, L R l = s l * ∫ x in D R, P.diagonal (T l) x ∂μ) ∧
    Nonempty (ScaledLineRows hv s T D p) ∧ Tendsto (fun R => μ (D R)ᶜ) atTop (𝓝 0) ∧
    Integrable q (μ.prod (Measure.count.prod volume)) ∧ IsPoleNumerator c ∧ IsPoleNumerator d ∧
    (∀ i, c i 0 = d i 0) ∧ ∀ᶠ R : ℝ in atTop, ∀ᵐ t ∂volume, ∀ i,
      lineRowTruncation μ (D R) p q i t = 2 * R * a i t + b i t + π * pairedPole (c i) (d i) (R / π) t

/-- Isolate the fixed Weyl contributions and test cancellation on each
outside system of traces and determinants, allowing atoms on the geometric side. -/
def KPCellWeylBalanceStatement : Prop :=
  ∀ (W I J : Type) (_w₀ : W) (n : ℂ) (v : I → ℝ → W → Pair) (u : J → ℝ → W → Pair)
    (c : I → ℝ → ℂ) (d : J → ℝ → ℂ),
  let Words := List (W × ℕ × ℤ)
  ∀ (F G : ℝ → Words → ℂ) (B T : Words → ℂ),
    KPCellLineRows v c F → KPCellLineRows u d G →
    (∀ l, ∃ a : ℂ, Tendsto (fun R : ℝ => F R l - n * G R l - (R : ℂ) * a)
      atTop (𝓝 (B l - T l))) →
    let pole := fun l => weylAtom v c 1 l - n * weylAtom u d 1 l
    LineTrace (fun l => T l - (B l - pole l)) ∧
    ∀ (A : Type) (z : A → W → Pair) (e : A → ℂ) (t : Words → ℂ),
      KPDiscreteWordSum z e t → LineTrace (fun l => B l - t l) →
      let Z := Sum.elim z (Sum.elim (fun i => v i 0) (fun j => u j 0))
      let h := Sum.elim e (Sum.elim (fun i => -((π : ℂ) * c i 0)) (fun j => n * ((π : ℂ) * d j 0)))
      let σ := fun k w => (RankTwoMoments.trace (Z k w), det (Z k w))
      (LineTrace T ↔ ∀ y : W → ℂ × ℂ, HasSum (fun k : {k // σ k = y} => h k.val) 0)

end Langlands.KazhdanPatterson
