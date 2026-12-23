import Langlands.Stabilization.Local.Weighted.TwistedHeight

/-! # The twisted height torsor and the height of a semisimple weighted orbital integral -/

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace twistedPointTotallyDisconnected

universe u v w

/-- MW II.1.6–7. The absolute value convention, height fibres in a rational
chart and support of the equisingular semisimple weighted orbital integral. -/
def TwistedHeightLaws : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (θ : G ≅ G),
    let C := twistedHeight θ
    (∀ g (χ : FixedCharacter θ), Real.exp ((C.height g).val χ) =
      LocalField.residueNormalizedAbsoluteValue F (rationalCharacterEval χ.val g : F)) ∧
    Function.Surjective C.height ∧
    (∀ x y, C.height x = C.height y ↔ x * y⁻¹ ∈ C.kernel) ∧
    (∀ g x, C.height ((rationalTwist θ).conj g x) = C.height x) ∧
    ∀ [IsAffineHom G.X.hom] {M : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
      {τ : M ≅ M} {I : Type v} [Finite I]
      {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [MeasurableSpace V] [BorelSpace V]
      (D : ParabolicHeights θ τ I V) (dV : Measure V) [dV.IsAddHaarMeasure]
      {p : rationalPoints M} (S : SemisimpleModel θ (D.point p)) (hs : D.Equisingular S)
      {dg : Measure (rationalPoints G)} (m : OrbitMeasure dg (neutralPoints S.i))
      (ω : rationalPoints G →* ℂˣ),
      let J := D.semisimpleJ dV S hs m ω
      let Jac := semisimpleAlmostJ θ D dV S hs m ω
      let a := C.height (D.point p)
      (∀ b f, J (C.compactCut b f) = b a * J f) ∧
      (∀ f, Jac (C.includeTest f) = J f) ∧
      (∀ (f : C.ac) (g : SchwartzBruhat (rationalPoints G)),
        (∀ x, C.height x = a → g x = f.val x) → J g = Jac f)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.TwistedHeightLaws
