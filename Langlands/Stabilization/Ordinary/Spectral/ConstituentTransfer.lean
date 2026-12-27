import Langlands.Stabilization.Ordinary.Spectral.OrbitInversion
import Langlands.Stabilization.Ordinary.Spectral.ContinuousInduction

/-! Pointwise transfer of proper induction, including exceptional constituents. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000

open MeasureTheory Set Langlands.TraceFormula.Ordinary
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral.OrbitMeasure

section Regroup

variable {J : Type*} {U V : J → Type*} {X : Type*}

private def swap : (Σ a : Sigma U, V a.1) ≃ (Σ b : Sigma V, U b.1) where
  toFun a := ⟨⟨a.1.1,a.2⟩,a.1.2⟩
  invFun b := ⟨⟨b.1.1,b.2⟩,b.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem regroup (label : Sigma U → X) (w : Sigma U → ℂ) (d : X → ℂ)
    (c : ∀ j, U j → V j → ℂ)
    (h : ∀ a : Sigma U, d (label a) = ∑' b : V a.1, c a.1 a.2 b)
    (hs : Summable fun p : Σ b : Sigma V, U b.1 =>
      w ⟨p.1.1,p.2⟩ * c p.1.1 p.2 p.1.2) :
    HasSum (fun x => (∑' a : ↥(label ⁻¹' {x}), w a.val) * d x)
      (∑' b : Sigma V, ∑' i, w ⟨b.1,i⟩ * c b.1 i b.2) := by
  let f (p : Σ b : Sigma V, U b.1) := w ⟨p.1.1,p.2⟩ * c p.1.1 p.2 p.1.2
  let e := swap (U := U) (V := V)
  have hf : Summable f := hs
  have he : Summable (f ∘ e) := e.summable_iff.mpr hf
  have ht : HasSum (fun a => w a * d (label a))
      (∑' b : Sigma V, ∑' i, w ⟨b.1,i⟩ * c b.1 i b.2) := by
    have heq : (fun a => w a * d (label a)) =
        (fun a : Sigma U => ∑' b : V a.1, (f ∘ e) ⟨a,b⟩) := by
      funext a
      rw [h, ← tsum_mul_left]
      rfl
    rw [heq]
    apply he.sigma.hasSum_iff.mpr
    exact he.tsum_sigma.symm.trans ((e.tsum_eq f).trans hf.tsum_sigma)
  convert ht.tsum_fiberwise label using 1
  funext x
  rw [← tsum_mul_right]
  refine tsum_congr fun a => ?_
  have ha : label a.val = x := a.property
  rw [ha]

end Regroup

open LeviInputs.Level

universe v w
variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
    {N : S.Levi} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (R : OrbitMeasure.{v} P N X) (T : OrbitMeasure.{w} P N Y)

/-- A pointwise decomposition refining the branch on the full-measure set
where induction is irreducible. -/
structure Constituents where
  parts : ∀ {M : S.Levi} (h : M ≤ N), T.disc M → L.RelativeTwists h → Multiset Y
  regular : ∀ {M : S.Levi} (h : M ≤ N) j, ∀ᵐ ξ ∂P.axis h, parts h j ξ = {T.branch h j ξ}

def ordinaryParts (P : L.InducingFamilies.{0}) (N : S.Levi) :
    (ordinary P N).Constituents where
  parts := P.constituents
  regular := P.regular

abbrev Parameter (L : B.Level) (N : S.Levi) :=
  Σ M : ↥(Iio N), L.RelativeTwists M.property.le

abbrev Sources := Σ z : Parameter L N, R.disc z.1.val

def inducedLabel (a : R.Sources) : X := R.branch a.1.1.property.le a.2 a.1.2

/-- The transpose for stable labels uses single induced elements. The
fibre can include distinct parameters with the same induced label. -/
def stableProper (w : R.Sources → ℂ) (φ : X) : ℂ :=
  ∑' a : ↥(R.inducedLabel ⁻¹' {φ}), S.weight N a.val.1.1.val * w a.val

theorem stableProper_zero {s : Set X} (w : R.Sources → ℂ)
    (h : ∀ a, w a ≠ 0 → R.inducedLabel a ∈ s) {φ : X} (hφ : φ ∉ s) :
    R.stableProper w φ = 0 := by
  unfold stableProper
  refine (tsum_congr (g := fun _ => (0 : ℂ)) fun a => ?_).trans tsum_zero
  have ha : R.inducedLabel a.val = φ := a.property
  have hz : w a.val = 0 := by
    by_contra hn
    exact hφ (ha ▸ h a.val hn)
  rw [hz, mul_zero]

variable {R T} [DecidableEq Y] (C : T.Constituents)

namespace Constituents

abbrev At (π : Y) (z : Parameter L N) :=
  Σ j : T.disc z.1.val, Fin ((C.parts z.1.property.le j z.2).count π)

abbrev Copies (π : Y) := Σ z, C.At π z

def proper (a : T.Sources → ℂ) (π : Y) : ℂ :=
  ∑' b : C.Copies π, S.weight N b.1.1.val * a ⟨b.1,b.2.1⟩

end Constituents

namespace Transfer

variable (D : R.Transfer T)

/-- Transfer after induction, with a summand for every occurrence,
at a single target coordinate. -/
def Induces (π : Y) : Prop :=
  ∀ a : R.Sources, D.factor (R.inducedLabel a) π =
    ∑' b : C.At π a.1, D.discrete a.1.1.val a.2 b.1

def onLevi (w : R.Sources → ℂ) (a : T.Sources) : ℂ :=
  ∑' i, w ⟨a.1,i⟩ * D.discrete a.1.1.val i a.2

def Absolute (w : R.Sources → ℂ) (π : Y) : Prop :=
  Summable fun p : Σ b : C.Copies π, R.disc b.1.1.val =>
    S.weight N p.1.1.1.val * w ⟨p.1.1,p.2⟩ * D.discrete p.1.1.1.val p.2 p.1.2.1

theorem absolute_of_finite (w : R.Sources → ℂ) (π : Y) [Finite (C.Copies π)]
    (hs : ∀ a : T.Sources, Summable fun i => w ⟨a.1,i⟩ * D.discrete a.1.1.val i a.2) :
    D.Absolute C w π := by
  apply Summable.of_norm
  let := Fintype.ofFinite (C.Copies π)
  refine (summable_sigma_of_nonneg fun _ => norm_nonneg _).mpr
    ⟨fun b => ?_, (hasSum_fintype _).summable⟩
  simp only [mul_assoc]
  exact ((hs ⟨b.1,b.2.1⟩).mul_left _).norm

theorem hasSum (w : R.Sources → ℂ) (π : Y)
    (h : D.Induces C π) (hs : D.Absolute C w π) :
    HasSum (fun φ => R.stableProper w φ * D.factor φ π) (C.proper (D.onLevi w) π) := by
  have ht := regroup (U := fun z : Parameter L N => R.disc z.1.val) (V := C.At π)
    R.inducedLabel (fun a => S.weight N a.1.1.val * w a) (fun φ => D.factor φ π)
    (fun z i b => D.discrete z.1.val i b.1) h hs
  convert ht using 1
  · rfl
  unfold Constituents.proper
  apply tsum_congr
  intro b
  rw [onLevi, ← tsum_mul_left]
  exact tsum_congr fun i => (mul_assoc _ _ _).symm

theorem column_proper (w : R.Sources → ℂ) (π : Y)
    (h : D.Induces C π) (hs : D.Absolute C w π) :
    D.column (R.stableProper w) π = C.proper (D.onLevi w) π :=
  (D.hasSum C w π h hs).tsum_eq

end Transfer

namespace OrdinaryParts

variable (P : L.InducingFamilies.{0}) (N : S.Levi)

def copies (π : L.Rep N) :
    (ordinaryParts P N).Copies π ≃ ↥((InducingSum.diagonalSet P N π)ᶜ : Set _) where
  toFun b := ⟨⟨b.1.1.val, b.1.1.property.le, b.2.1, b.1.2, b.2.2⟩, b.1.1.property.ne⟩
  invFun x := ⟨⟨⟨x.val.source, lt_of_le_of_ne x.val.le x.property⟩, x.val.twist⟩,
    x.val.rho, x.val.copy⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem proper (A : ContinuousInduction P N) (π : L.Rep N) :
    (ordinaryParts P N).proper (fun a => A.weight a.1.1.property.le a.2 a.1.2) π =
      A.proper π := by
  rw [ContinuousInduction.proper, ← (copies P N π).tsum_eq]
  rfl

end OrdinaryParts
end Langlands.Stabilization.Ordinary.Spectral.OrbitMeasure
