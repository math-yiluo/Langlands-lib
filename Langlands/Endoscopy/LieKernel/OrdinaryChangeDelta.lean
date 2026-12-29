import Langlands.Endoscopy.LieKernel.OrdinaryChange
import Langlands.Endoscopy.LieKernel.RelativeValueUnique

/-! # The change of the ordinary factor from a transport of diagrams -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieTrace HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- If every diagram at `(y, x)` has a companion at `(y', x')` whose relative values
against all diagrams are those of the original multiplied by `q`, then the factor
changes by `q` on the image relation. -/
theorem delta_eq_of_relativeValue_transport (hU : RelativeValueUniqueStatement.{u})
    {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K]
    [Algebra F K] [IsAlgClosure F K] {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (hG : IsConnectedReductive G) (hS : IsConnectedReductive S) (hH : IsConnectedReductive H)
    {C : OrdinaryContext K G S H} {D : OrdinaryData G H} (hgeo : OrdinaryGeometry C D)
    (hroot : C.CarriesRoots)
    {y : Space H} {x : Space G} {y' : Space H} {x' : Space G} (q : ℂ)
    (htr : ∀ d : C.Diagram y x, ∃ d' : C.Diagram y' x', ∀ {y₂ x₂} (d₂ : C.Diagram y₂ x₂) (v : ℂ),
      OrdinaryContext.RelativeValue d d₂ v → OrdinaryContext.RelativeValue d' d₂ (q * v))
    (hyx : D.image y x) : D.image y' x' ∧ D.Δ y' x' = q * D.Δ y x := by
  obtain ⟨-, himage, hrel⟩ := hgeo
  obtain ⟨d₁, d₂, h₁₂⟩ := hrel y x y x hyx hyx
  have hΔ : D.Δ y x ≠ 0 := (D.support y x).mpr hyx
  rw [div_self hΔ] at h₁₂
  obtain ⟨d', hd'⟩ := htr d₁
  have h' := hd' d₂ 1 h₁₂
  rw [mul_one] at h'
  have hy'x' : D.image y' x' := (himage y' x').mpr ⟨d'⟩
  refine ⟨hy'x', ?_⟩
  obtain ⟨e, e', hee'⟩ := hrel y' x' y x hy'x' hyx
  have hq := hU G S H hG hS hH C hroot y' x' y x d' e d₂ e' q _ h' hee'
  rw [hq, div_mul_cancel₀ _ hΔ]

end Langlands.Endoscopy.LieKernel
