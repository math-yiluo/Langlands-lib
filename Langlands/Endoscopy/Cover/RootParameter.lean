import Langlands.Endoscopy.Cover.ChiParameter

/-! # Parameters on the complement of a signed root subsystem -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.Cover
open _root_.AlgebraicGeometry GroupScheme LocalDuality
open scoped Classical

universe u v w

namespace CoverDatum

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {R J : Type v} [Finite R] [Finite J]

/-- A signed Galois subset with the same character labels on the common torus. -/
structure RootInclusion (H : CoverDatum F K T J) (D : CoverDatum F K T R) where
  index : J ↪ R
  act : ∀ s a, index (H.act s a) = D.act s (index a)
  neg : ∀ a, index (H.neg a) = D.neg (index a)
  label : ∀ a, D.label (index a) = H.label a

namespace RootInclusion
variable {H : CoverDatum F K T J} {D : CoverDatum F K T R} (i : H.RootInclusion D)

/-- Restriction of positive indices. -/
def gauge (p : D.Gauge) : H.Gauge where
  pos := i.index ⁻¹' p.pos
  flip a := by simp only [Set.mem_preimage, i.neg, p.flip]

/-- Restrict the orbit representatives and keep both levels of coset choices. -/
structure Restricts {W : Type w} [Group W] [TopologicalSpace W] {q : W →ₜ* (K ≃ₐ[F] K)}
    (A : D.WeilChoice q) (B : H.WeilChoice q) : Prop where
  reps : ∀ a, a ∈ B.reps ↔ i.index a ∈ A.reps
  trans : ∀ a, B.trans a = A.trans (i.index a)
  zero : ∀ a, B.v₀ a = A.v₀ (i.index a)
  one : ∀ a, B.v₁ a = A.v₁ (i.index a)
  positive : B.gauge = i.gauge A.gauge

end RootInclusion
end CoverDatum

/-- The complementary parameter is the quotient for restricted choices. For
unrelated Weil choices the quotient differs only by a principal cocycle. -/
def RootParameterStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [TopologicalSpace K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (R J S : Type v) [Finite R] [Finite J] [Finite S]
    (D : CoverDatum F K T R) (H : CoverDatum F K T J) (Q : CoverDatum F K T S)
    (i : H.RootInclusion D) (j : Q.RootInclusion D),
    (∀ a, a ∈ Set.range j.index ↔ a ∉ Set.range i.index) →
    (∀ (p : D.Gauge) sr, Q.titsValue (j.gauge p) sr = D.titsValue p sr / H.titsValue (i.gauge p) sr) ∧
    (∀ (p r : D.Gauge) s, Q.gaugeChange (j.gauge p) (j.gauge r) s =
      D.gaugeChange p r s / H.gaugeChange (i.gauge p) (i.gauge r) s) ∧
    ∀ (W : Type w) [Group W] [TopologicalSpace W] (q : W →ₜ* (K ≃ₐ[F] K))
      (A : D.WeilChoice q), (∃ B, i.Restricts A B) ∧ (∃ C, j.Restricts A C) ∧
    ∀ (art : Subgroup W → W → Kˣ) (χ : R → Kˣ → ℂˣ) (p : D.Gauge),
      let χH := χ ∘ i.index
      let χQ := χ ∘ j.index
      let rG := A.chiParameter art p χ
      let rH := fun B : H.WeilChoice q => B.chiParameter art (i.gauge p) χH
      let rQ := fun C : Q.WeilChoice q => C.chiParameter art (j.gauge p) χQ
      (∀ B C, i.Restricts A B → j.Restricts A C → ∀ w, rQ C w = rG w / rH B w) ∧
      (H.ParameterFormulas q art → Q.ParameterFormulas q art →
        H.IsChi χH → H.IsContinuous χH → Q.IsChi χQ → Q.IsContinuous χQ →
        ∀ B C, ∃ a : AnalyticDual (torusAction F K T), ∀ w,
          rG w / rH B w = a * rQ C w * (q w • a⁻¹))

end Langlands.Endoscopy.Cover
