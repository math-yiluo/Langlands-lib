import Langlands.TraceFormula.TwistedDiscrete.RankOneRadialPart

/-! # Normalized radial equations at all maximal standard parabolics -/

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

/-- Properties of the normalized sections of a represented eigenrow along an
oriented coroot line. The expansion holds in any submodule containing the line. -/
def MaximalHeightEquation {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {n : ℕ} (X : Fin n → smoothModel F D.d)
    (fam : StandardParabolicFamily F G) (Q : StandardIndex F G fam.i fam.ν)
    (hK : IsIwasawaCompact (fam.p Q) D.K) (w : ℝ) : Prop :=
  ∀ (b : fam.relativeSimpleRoots Q → ℝ) {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
    {x : Lp ℂ 2 (canonicalMeasure F G)} {s : ℝ} {f : FinitePlotSmoothRationalFunctions F G},
    RepresentsEigenrow D X U x s f →
    let ψ := fam.constantTerm Q (evaluate F G f.val)
    let c := fun t : ℝ => b + t • (fun _ => w)
    let u := fun t => heightSection fam Q hK ψ (corootHeight fam Q (c t))
    let Kinf := D.K.comap (ofInfinite F G).toMonoidHom
    (∃ ha : ∀ t, fam.IsAutomorphicOn D.hsmooth Kinf D.rho Q (u t),
      ∀ t g, sliceEllipticAction D.hsmooth D.hcalc (normOneTangent D.hsmooth D.hG ∘ X)
          (ha t).2.1 g = (s : ℂ) * u t g + deriv (deriv (fun a => u a g)) t) ∧
    (∀ t, IsSplitComponentEquivariant (fam.p Q) (fam.l Q) (u t)) ∧
    (∀ t a, a ∈ U → ofFinite F G a ∈ D.K → ∀ g, u t (g * ofFinite F G a) = u t g) ∧
    (∀ t (y : normOneSubgroup F (fam.M Q) × D.K),
      let z := AdelicGroupPoints.map F (fam.M Q) G (fam.l Q ≫ fam.p Q) y.1.val * y.2.val
      u t z = Real.sqrt (fam.relativeSplitCoordinateDensity Q (c t)).toReal •
        ψ (fam.relativeSplitAdelicPoint Q (c t) * z)) ∧
    ∀ (V : Submodule ℂ (AdelicGroupPoints F G → ℂ)) (h : ∀ t, u t ∈ V),
      ∃ (r : Finset ℂ) (m : ℕ), HasRadialFamily (fun i : r => i.val) m
        (fun t => (⟨u t, h t⟩ : V))

/-- A common adapted frame gives a normalized radial part and the height
equation of every represented eigenrow simultaneously for all standard
parabolics with one relative simple root. -/
def MaximalRadialStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (D : InductionData F G),
    ∃ (n : ℕ) (X : Fin n → smoothModel F D.d) (J : Finset (Fin n)),
      AdaptedFrame D.hsmooth (D.K.comap (ofInfinite F G).toMonoidHom) X J ∧
      ∀ (fam : StandardParabolicFamily F G) (Q : StandardIndex F G fam.i fam.ν)
        (hK : IsIwasawaCompact (fam.p Q) D.K),
        Nonempty ↥(fam.relativeSimpleRoots Q) → Subsingleton ↥(fam.relativeSimpleRoots Q) →
        IsIwasawaCompact (fam.p fam.bot) D.K →
        (∀ L, IsMaximalCompactSubgroup F (fam.M L)
          (D.K.comap (AdelicGroupPoints.map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom)) →
        ∃ w : ℝ, 0 < w ∧
          (∀ b, HasEllipticRadialPart (𝓓 := D) fam Q hK (normOneTangent D.hsmooth D.hG ∘ X)
            (fun t => b + t • corootHeight fam Q (fun _ => w))) ∧
          MaximalHeightEquation (D := D) X fam Q hK w

end Langlands.Stabilization.Spectral
