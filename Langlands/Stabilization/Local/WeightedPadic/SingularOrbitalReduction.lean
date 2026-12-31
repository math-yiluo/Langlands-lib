import Langlands.Stabilization.Local.WeightedPadic.TwistedDensityReduction
import Langlands.Endoscopy.LieTrace.OrbitalEscape
import Langlands.HarmonicAnalysis.UnitConjugation.FourierDilationDensity

/-! # Singular twisted orbital integrals via dilation on the derived Lie algebra -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open Endoscopy.Weighted.RationalLie (Space)
open scoped GroupScheme.Lie.FieldLie Endoscopy.Weighted.RationalLie Endoscopy.LieKernel.Instances

namespace AdjointDescent

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A connected reductive group and a continuous unitary character for adjoint descent. -/
structure Datum where
  G : GroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffineHom G.X.hom]
  [ft : LocallyOfFiniteType G.X.hom]
  reductive : IsConnectedReductive G
  χ : rationalPoints G →* ℂˣ
  continuous : Continuous (fun g => (χ g : ℂ))
  unitary : ∀ g, ‖(χ g : ℂ)‖ = 1

attribute [instance] Datum.affine Datum.ft

namespace Datum
variable {F} (A : Datum F)

/-- The derived Lie algebra, with the subspace topology. -/
abbrev V := ↥(LieAlgebra.derivedSeries F (Space A.G) 1)

/-- Rational conjugation restricted to the derived algebra. -/
def action (g : rationalPoints A.G) : A.V ≃ₗ⁅F⁆ A.V :=
  let e := Endoscopy.Weighted.RationalLie.conjugation A.G g
  { toFun := fun v => ⟨e v.val, LieIdeal.derivedSeries_map_le (f := e.toLieHom) 1
      (LieIdeal.mem_map (f := e.toLieHom) v.property)⟩
    invFun := fun v => ⟨e.symm v.val, LieIdeal.derivedSeries_map_le (f := e.symm.toLieHom) 1
      (LieIdeal.mem_map (f := e.symm.toLieHom) v.property)⟩
    left_inv := fun _ => Subtype.ext (e.left_inv _)
    right_inv := fun _ => Subtype.ext (e.right_inv _)
    map_add' := fun _ _ => Subtype.ext (e.map_add _ _)
    map_smul' := fun c _ => Subtype.ext (e.map_smul c _)
    map_lie' := fun {_ _} => Subtype.ext (e.map_lie _ _) }

/-- The null cone, using all continuous scalar invariants on the ambient Lie algebra. -/
def cone : Set A.V := {v | LieTrace.NullDirection A.G v.val}

/-- Covariance for pullback by the adjoint action. -/
def Covariant (T : Distribution A.V) : Prop :=
  ∀ g : rationalPoints A.G, ∀ f h : SchwartzBruhat A.V,
    (∀ v, h v = f (A.action g v)) → T h = (A.χ g : ℂ) * T f

/-- Forms on single regular semisimple orbits, allowing scalar reindexing. -/
def RegularForm (T : Distribution A.V) : Prop :=
  A.Covariant T ∧ ∃ v : A.V, LieKernel.Regular A.G v.val ∧ ∃ a : Fˣ,
    T ∈ Distribution.supportedOn (Set.range fun g => a • A.action g v)

/-- Test annihilation on all these individual orbits. -/
def RegularKernel (f : SchwartzBruhat A.V) : Prop :=
  ∀ T, A.RegularForm T → T f = 0

/-- Density for this character on the derived algebra. -/
def Density : Prop :=
  ∀ f, A.RegularKernel f → ∀ T, A.Covariant T → T f = 0

/-- Sequential application of the factors `Dₛ - c` to a test. -/
def differences (s : Fˣ) (cs : List ℂ) (f : SchwartzBruhat A.V) : SchwartzBruhat A.V :=
  cs.foldl (fun h c => UnitConjugation.scalarDilation s h - c • h) f

end Datum
end AdjointDescent

open AdjointDescent

/-- A common annihilating polynomial on distributions supported on the null cone.
The roots have modulus strictly above the square root of the ambient Haar modulus. -/
def AdjointNullHomogeneityStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (A : Datum F),
    0 < Module.finrank F A.V → ∃ (s : Fˣ) (cs : List ℂ),
      Tendsto (fun n : ℕ => (s : F) ^ n) atTop (𝓝 0) ∧
      (∀ c ∈ cs, ((distribHaarChar F s : ℝ) ^ Module.finrank F A.V) < ‖c‖ ^ 2) ∧
      ∀ T ∈ Distribution.supportedOn A.cone, A.Covariant T →
        ∀ f, T (A.differences s cs f) = 0

/-- Semisimple descent outside the null cone, including the zero-dimensional base. -/
def AdjointOffNullStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (A : Datum F),
    (∀ B : Datum F, Module.finrank F B.V < Module.finrank F A.V → B.Density) →
    ∀ f, A.RegularKernel f → (0 < Module.finrank F A.V → ∀ v ∈ A.cone, f v = 0) →
      ∀ T, A.Covariant T → T f = 0

section Twisted
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] Endoscopy.TwistedSpace.quotientMeasurableSpace
attribute [local instance] Endoscopy.TwistedSpace.quotientBorelSpace

/-- Local finiteness of the unweighted orbital measure, including nonclosed orbits. -/
def TwistedOrbitMassStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F) (x : rationalPoints M.G),
    ∃ (H : Subgroup (rationalPoints M.G)) (h : H ≤ (rationalTwist M.α).centralizer x)
      (m : OrbitMeasure M.D.dg H), ∀ K, IsCompact K →
        m.ν (cosetOrbit (rationalTwist M.α) x h ⁻¹' K) < ⊤

/-- A slice for twisted descent. Regular evaluations on a finite set of tests match
one regular row up to scale. Covariant distributions on the chosen orbit factor
through this same test map by covariant distributions on the null cone. -/
def TwistedRegularSliceStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    AdmissibleCharacter M → ∀ x : rationalPoints M.G, ¬ Nonempty (RegularModel M.α x) →
    (rationalTwist M.α).centralizer x ≤ M.D.ω.ker →
    ∃ (A : Datum F) (L : SchwartzBruhat (rationalPoints M.G) →ₗ[ℂ] SchwartzBruhat A.V),
      (∀ S, A.RegularForm S → ∀ W : Finset (SchwartzBruhat (rationalPoints M.G)),
        ∃ (p : Regular M.α) (c : ℂ), ∀ f ∈ W, S (L f) = c * M.D.normalized M.d p f) ∧
      ∀ T ∈ Distribution.supportedOn (Set.range fun g => (rationalTwist M.α).conj g x),
        (∀ (g : rationalPoints M.G) (f : SchwartzBruhat (rationalPoints M.G)),
          T (Hecke.TestFunction.pullback
            (BaseChange.twistedConjugationHomeomorph (rationalPoints.map M.α.hom) g) f) =
            (M.D.ω g : ℂ) * T f) →
        ∃ S ∈ Distribution.supportedOn A.cone, A.Covariant S ∧ T = S.comp L

end Twisted

/-- Dilation and descent criterion for singular twisted orbital integrals. -/
def SingularOrbitalReductionStatement : Prop :=
  AdjointNullHomogeneityStatement → AdjointOffNullStatement → TwistedOrbitMassStatement →
    TwistedRegularSliceStatement → TwistedSingularOrbitalStatement

#check AdjointNullHomogeneityStatement
#check AdjointOffNullStatement
#check TwistedOrbitMassStatement
#check TwistedRegularSliceStatement
#check SingularOrbitalReductionStatement

end Langlands.Stabilization.Local.WeightedPadic
