import Langlands.Endoscopy.Cover.ChiParameter

/-! # Partition of the Tits factors and the Weil cochains -/

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality TransferFactor

universe u v r s w

namespace CoverDatum

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {I : Type r} {J : Type s} {R : Type v} [Finite I] [Finite J] [Finite R]
  (A : CoverDatum F K T I) (B : CoverDatum F K T J) (D : CoverDatum F K T R)
  (e : (I ⊕ J) ≃ R)

/-- An ordered partition of a signed set over a common torus, with all labels retained. -/
def IsPartition : Prop :=
  (∀ σ a, D.act σ (e (.inl a)) = e (.inl (A.act σ a))) ∧
  (∀ σ b, D.act σ (e (.inr b)) = e (.inr (B.act σ b))) ∧
  (∀ a, D.neg (e (.inl a)) = e (.inl (A.neg a))) ∧
  (∀ b, D.neg (e (.inr b)) = e (.inr (B.neg b))) ∧
  (∀ a, D.label (e (.inl a)) = A.label a) ∧
  (∀ b, D.label (e (.inr b)) = B.label b)

/-- The gauge of the union restricts to the indicated gauges. -/
def IsGaugePartition (a : A.Gauge) (b : B.Gauge) (p : D.Gauge) : Prop :=
  (∀ x, e (.inl x) ∈ p.pos ↔ x ∈ a.pos) ∧ (∀ y, e (.inr y) ∈ p.pos ↔ y ∈ b.pos)

end CoverDatum

/-- The subproduct step of Proposition 6.3.1 for a partition of signed sets. -/
def LeviPartitionStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [TopologicalSpace K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {I : Type r} {J : Type s} {R : Type v} [Finite I] [Finite J] [Finite R]
    (A : CoverDatum F K T I) (B : CoverDatum F K T J) (D : CoverDatum F K T R)
    (e : (I ⊕ J) ≃ R), A.IsPartition B D e →
    let left := fun x : I => e (.inl x)
    let right := fun y : J => e (.inr y)
    let gauges := A.IsGaugePartition B D e
    (∀ χ, (D.IsChi χ ↔ A.IsChi (χ ∘ left) ∧ B.IsChi (χ ∘ right)) ∧
      (D.IsZeta χ ↔ A.IsZeta (χ ∘ left) ∧ B.IsZeta (χ ∘ right)) ∧
      (D.IsContinuous χ ↔ A.IsContinuous (χ ∘ left) ∧ B.IsContinuous (χ ∘ right))) ∧
    (∀ a b, ∃! p, gauges a b p) ∧ (∀ p, ∃! h : A.Gauge × B.Gauge, gauges h.1 h.2 p) ∧
    (∀ a b p, gauges a b p →
      (∀ (U : A.TitsSystem) (V : B.TitsSystem) (P : D.TitsSystem),
        P.cocycle p = U.cocycle a * V.cocycle b) ∧
      ∀ a' b' p', gauges a' b' p' → ∀ σ,
        D.gaugeChange p p' σ = A.gaugeChange a a' σ * B.gaugeChange b b' σ) ∧
    ∀ {W : Type w} [Group W] [TopologicalSpace W] (q : W →ₜ* (K ≃ₐ[F] K))
      (U : A.WeilChoice q) (V : B.WeilChoice q),
      (∃ H : D.WeilChoice q, gauges U.gauge V.gauge H.gauge ∧
        ∀ art a b p, gauges a b p → ∀ χ w,
          H.chiParameter art p χ w = U.chiParameter art a (χ ∘ left) w *
            V.chiParameter art b (χ ∘ right) w) ∧
      ∀ art, D.ParameterFormulas q art → ∀ a b p, gauges a b p →
        ∀ χ, D.IsChi χ → D.IsContinuous χ → ∀ H : D.WeilChoice q,
        ∃ z : AnalyticDual (torusAction F K T), ∀ w,
          U.chiParameter art a (χ ∘ left) w * V.chiParameter art b (χ ∘ right) w =
            z * H.chiParameter art p χ w * (q w • z)⁻¹

end Langlands.Endoscopy.Cover
