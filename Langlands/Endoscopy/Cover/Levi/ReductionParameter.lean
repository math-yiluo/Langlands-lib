import Langlands.Endoscopy.Cover.Levi.ReductionDual
import Langlands.Endoscopy.Cover.Levi.ReductionInflation

/-! # Comparison of the actual Weil cochains under a signed reduction -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme AdmissibleSet LocalDuality
open scoped _root_.CategoryTheory.MonObj

universe u v w l

/-- The pulled χ-cochain differs from that of the inflated data by one
coboundary for all Weil elements. Twisting by ζ-data multiplies the witness
by a witness for the corresponding comparison of ordinary cochains. -/
def ReductionParameterStatement : Prop :=
  ∀ {F K : Type u} [NontriviallyNormedField F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} {A : Type w} [Finite R] [Finite A]
    (D : CoverDatum F K S R) (E : CoverDatum F K T A) (f : S ⟶ T)
    (π : Reduction D.toAdmissibleSet E.toAdmissibleSet), D.IsReduction E f π →
    ∀ {W : Type l} [Group W] [TopologicalSpace W] (q : W →ₜ* Gal(K/F)),
    Function.Surjective q → ∀ art : Subgroup W → W → Kˣ,
    D.IsArtinFamily q art → E.IsArtinFamily q art → IsStabilizerNorm q art →
    (∃ ψ, D.IsChi ψ) → ∀ χ, E.IsChi χ → ∀ (p : E.Gauge) (C : D.WeilChoice q) (H : E.WeilChoice q),
    ∃ z : AnalyticDual (torusAction F K S),
      (∀ w, analyticPull (torusLatticeHom F K f) (H.chiParameter art p χ w) =
        z * C.chiParameter art (π.pullGauge p) (π.inflate χ) w * (q w • z⁻¹)) ∧
      ∀ ζ, E.IsZeta ζ → ∃ t : AnalyticDual (torusAction F K S),
        (∀ w, analyticPull (torusLatticeHom F K f) (H.product art ζ w) =
          t * C.product art (π.inflate ζ) w * (q w • t⁻¹)) ∧
        ∀ w, analyticPull (torusLatticeHom F K f) (H.chiParameter art p (χ * ζ) w) =
          (z * t) * C.chiParameter art (π.pullGauge p) (π.inflate χ * π.inflate ζ) w *
            (q w • (z * t)⁻¹)

end Langlands.Endoscopy.Cover
