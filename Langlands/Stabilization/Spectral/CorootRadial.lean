import Langlands.TraceFormula.TwistedDiscrete.RankOneRadialPart

/-! # Normalized radial equations at all standard parabolics -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

/-- The normalized sections of eigenrows satisfy a Laplacian equation on the
whole relative coroot space and have a finite expansion on every line. -/
def CorootHeightEquation {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {n : ℕ} (X : Fin n → smoothModel F D.d)
    (fam : StandardParabolicFamily F G) (Q : StandardIndex F G fam.i fam.ν)
    (hK : IsIwasawaCompact (fam.p Q) D.K) {d : ℕ}
    (v : Module.Basis (Fin d) ℝ (fam.relativeSimpleRoots Q → ℝ)) : Prop :=
  ∀ {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
    {x : Lp ℂ 2 (canonicalMeasure F G)} {s : ℝ} {f : FinitePlotSmoothRationalFunctions F G},
    RepresentsEigenrow D X U x s f →
    let ψ := fam.constantTerm Q (evaluate F G f.val)
    let u := fun b => heightSection fam Q hK ψ (corootHeight fam Q b)
    let Kinf := D.K.comap (ofInfinite F G).toMonoidHom
    (∃ ha : ∀ b, fam.IsAutomorphicOn D.hsmooth Kinf D.rho Q (u b),
      ∀ b g, sliceEllipticAction D.hsmooth D.hcalc (normOneTangent D.hsmooth D.hG ∘ X)
          (ha b).2.1 g = (s : ℂ) * u b g +
            ∑ j, deriv (deriv (fun t : ℝ => u (b + t • v j) g)) 0) ∧
    (∀ b, IsSplitComponentEquivariant (fam.p Q) (fam.l Q) (u b)) ∧
    (∀ b a, a ∈ U → ofFinite F G a ∈ D.K → ∀ g, u b (g * ofFinite F G a) = u b g) ∧
    (∀ b (y : normOneSubgroup F (fam.M Q) × D.K),
      let z := AdelicGroupPoints.map F (fam.M Q) G (fam.l Q ≫ fam.p Q) y.1.val * y.2.val
      u b z = Real.sqrt (fam.relativeSplitCoordinateDensity Q b).toReal •
        ψ (fam.relativeSplitAdelicPoint Q b * z)) ∧
    ∀ (b w : fam.relativeSimpleRoots Q → ℝ) (V : Submodule ℂ (AdelicGroupPoints F G → ℂ))
      (h : ∀ t : ℝ, u (b + t • w) ∈ V),
      ∃ (r : Finset ℂ) (m : ℕ), HasRadialFamily (fun i : r => i.val) m
        (fun t => (⟨u (b + t • w), h t⟩ : V))

/-- One adapted frame works for all standard families. The basis in the
relative coroot space of each parabolic is chosen before the eigenrows. -/
def CorootRadialStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (D : InductionData F G),
    ∃ (n : ℕ) (X : Fin n → smoothModel F D.d) (J : Finset (Fin n)),
      AdaptedFrame D.hsmooth (D.K.comap (ofInfinite F G).toMonoidHom) X J ∧
      ∀ (fam : StandardParabolicFamily F G) (Q : StandardIndex F G fam.i fam.ν)
        (hK : IsIwasawaCompact (fam.p Q) D.K),
        IsIwasawaCompact (fam.p fam.bot) D.K →
        (∀ L, IsMaximalCompactSubgroup F (fam.M L)
          (D.K.comap (AdelicGroupPoints.map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom)) →
        ∃ (d : ℕ) (v : Module.Basis (Fin d) ℝ (fam.relativeSimpleRoots Q → ℝ)),
          CorootHeightEquation (D := D) X fam Q hK v

end Langlands.Stabilization.Spectral
