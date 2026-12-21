import Langlands.Endoscopy.Cover.TitsSystem
import Langlands.Endoscopy.Cover.Torus

/-! # The Weil cochains attached to a signed set -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality TransferFactor
open scoped Classical

universe u v w

namespace CoverDatum

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  (D : CoverDatum F K T R) {W : Type w} [Group W] [TopologicalSpace W]
  (q : W →ₜ* (K ≃ₐ[F] K))

/-- The Weil group fixing an index. -/
def weilFix (a : R) : Subgroup W where
  carrier := {w | D.act (q w) a = a}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change D.act (q (x * y)) a = a
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, show D.act (q y) a = a from hy]
    exact hx
  inv_mem' {x} hx := by
    change D.act (q x⁻¹) a = a
    apply (D.act (q x)).injective
    rw [← Equiv.Perm.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
    exact Eq.symm hx

/-- The Weil group fixing the unordered opposite pair. -/
def weilPairFix (a : R) : Subgroup W where
  carrier := {w | D.act (q w) a = a ∨ D.act (q w) a = D.neg a}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_mul, Equiv.Perm.mul_apply] at *
    rcases hy with hy | hy <;> rcases hx with hx | hx <;> simp [hy, D.commute, hx, D.invol a]
  inv_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq] at *
    rcases hx with h | h
    · left; exact (D.weilFix q a).inv_mem (x := x) h
    · right
      apply (D.act (q x)).injective
      rw [← Equiv.Perm.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one,
        D.commute, h, D.invol]
      rfl

/-- Properties of local reciprocity used on the subgroups `W_a`. For an element
interchanging `a` and `-a`, transfer of its class is represented by its square. -/
structure IsArtinFamily [TopologicalSpace K] (art : Subgroup W → W → Kˣ) : Prop where
  field : ∀ a, ∀ v ∈ D.weilFix q a, art (D.weilFix q a) v ∈ D.fieldUnits a
  mul : ∀ a, ∀ v ∈ D.weilFix q a, ∀ u ∈ D.weilFix q a,
    art (D.weilFix q a) (v * u) = art (D.weilFix q a) v * art (D.weilFix q a) u
  continuous : ∀ a, ContinuousOn (art (D.weilFix q a)) (D.weilFix q a : Set W)
  conjugate : ∀ a w, ∀ v ∈ D.weilFix q a,
    art (D.weilFix q (D.act (q w) a)) (w * v * w⁻¹) =
      Units.map (q w : K →* K) (art (D.weilFix q a) v)
  transfer : ∀ a v, D.act (q v) a = D.neg a →
    art (D.weilFix q a) (v * v) ∈ D.pairUnits a ∧ ¬ D.IsNorm a (art (D.weilFix q a) (v * v))

/-- Right coset representatives and their gauge as in Kaletha, Lemma 3.4.4 and
Definition 3.4.5. -/
structure WeilChoice where
  reps : Finset R
  trans : R → Finset W
  v₀ : R → W
  v₁ : R → W
  gauge : D.Gauge
  orbit : ∀ b, ∃! a, a ∈ reps ∧ ∃ w, b = D.act (q w) a ∨ b = D.neg (D.act (q w) a)
  transversal : ∀ a ∈ reps, IsRightTransversalIn (D.weilPairFix q a) Set.univ (trans a : Set W)
  v₀_mem : ∀ a ∈ reps, v₀ a ∈ D.weilFix q a
  pair_transversal : ∀ a ∈ reps,
    IsRightTransversalIn (D.weilFix q a) (D.weilPairFix q a) {v₀ a, v₁ a}
  positive : ∀ b, b ∈ gauge.pos ↔ ∃ a ∈ reps, ∃ t ∈ trans a, b = D.act (q t)⁻¹ a

variable {D q} (C : D.WeilChoice q) (art : Subgroup W → W → Kˣ)

/-- The orbit product with the nested coset cocycles `v₀(uᵢ(w))`. -/
def WeilChoice.product (χ : R → Kˣ → ℂˣ) (w : W) : AnalyticDual (torusAction F K T) :=
  (AnalyticDual.character _).symm <|
    ∏ a ∈ C.reps, ∏ t ∈ C.trans a,
      let u := cosetCocycle (D.weilPairFix q a) (C.trans a) t w
      let v := cosetCocycle (D.weilFix q a) {C.v₀ a, C.v₁ a} (C.v₀ a) u
      tensorPoint (latticePairing _) (χ a (art (D.weilFix q a) v)) (D.label (D.act (q t)⁻¹ a))

/-- The χ-data cochain in an arbitrary gauge. -/
def WeilChoice.chiParameter (p : D.Gauge) (χ : R → Kˣ → ℂˣ) (w : W) :
    AnalyticDual (torusAction F K T) :=
  D.gaugeChange p C.gauge (q w) * C.product art χ w

variable (D q) [TopologicalSpace K]

/-- The differential, independence of choices modulo conjugation, and change of χ-data. -/
def ParameterFormulas : Prop :=
  Nonempty (D.WeilChoice q) ∧
  (∀ ζ, D.IsZeta ζ → D.IsContinuous ζ → ∀ A : D.WeilChoice q,
    ∃ z : ordinaryCocycles (torusAction F K T) q, ∀ w, z.val w = A.product art ζ w) ∧
  (∀ χ, D.IsChi χ → D.IsContinuous χ →
    (∀ (P : D.TitsSystem) p (A : D.WeilChoice q), ∃ φ : ParameterLift (P.cocycle p) q,
      ∀ w, (φ.val w).left = A.chiParameter art p χ w) ∧
    (∀ (p r : D.Gauge) (A B : D.WeilChoice q), ∃ a : AnalyticDual (torusAction F K T), ∀ w,
      B.chiParameter art r χ w = a * (A.chiParameter art p χ w * D.gaugeChange p r (q w)) *
        (q w • a⁻¹)) ∧
    ∀ ζ, D.IsZeta ζ → D.IsContinuous ζ → ∀ (p : D.Gauge) (A : D.WeilChoice q) w,
      A.chiParameter art p (χ * ζ) w = A.chiParameter art p χ w * A.product art ζ w)

end CoverDatum

/-- The cochain computation for any continuous Weil projection onto a finite
Galois group, with the required local reciprocity properties explicit. -/
def ChiParameterStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]
    [TopologicalSpace K] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (R : Type v) [Finite R] (D : CoverDatum F K T R)
    (W : Type w) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (q : W →ₜ* (K ≃ₐ[F] K)) (_ : Function.Surjective q) (art : Subgroup W → W → Kˣ),
    D.IsArtinFamily q art → D.ParameterFormulas q art

end Langlands.Endoscopy.Cover
