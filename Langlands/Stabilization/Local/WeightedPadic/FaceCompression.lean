import Langlands.Stabilization.Local.WeightedPadic.DescentFromBlocks

/-! # Compressing the weighted trace on an aligned Levi face -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily HarmonicAnalysis
open TraceFormula.Ordinary.WeightedCharacter
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u w r

/-- After choosing the composite base over the inner base, the face chamber traces
agree near zero with the inner traces for the normalized constant term. -/
def FaceCompressionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X N : SourceSpace F}
    {P : SourceLevi X N} {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
    {d : Weighted.HeightImage N.α ≃+ Γ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} {C : RationalChambers P d R a}
    {Z : ↥(leviSpaces R a)} (Y : DescentFace C Z) (f : SchwartzBruhat (rationalPoints X.G)),
    ∃ J : OpenSubgroup (rationalPoints X.G), ∀ K : OpenSubgroup (rationalPoints X.G),
    ∃ J' : OpenSubgroup (rationalPoints Y.Y.G),
      K ≤ J → FullLattice Γ → AdmissibleCharacter X → AdmissibleCharacter Y.Y →
      ∀ {P' : SourceLevi X N} (C' : RationalChambers P' d R a),
        C'.A.base.val = Y.S ∪ Y.system.A.base.val → C'.A.parabolic = C.A.parabolic →
        C'.realize = C.realize → ∀ {τ : TemperedOmega.{u} N} {s : RealTorus Γ}
        {g : SchwartzBruhat (rationalPoints Y.Y.G)}, (∀ y, g y = Y.outer.L.chart.constant X.D.ω f y) →
        ∀ (A : C'.Compression τ s f) (T : Y.system.Compression τ s g),
          A.level = K → T.level ≤ J' → s ∈ A.S → s ∈ T.S →
          (∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ a), ∀ U ∈ parabolics (leviRoots R Y.S) a,
            A.raw (Y.S ∪ U) ℓ = T.raw U ℓ) ∧ faceWeight R a A.raw Y.S = T.value

#check FaceCompressionStatement

end Langlands.Stabilization.Local.WeightedPadic
