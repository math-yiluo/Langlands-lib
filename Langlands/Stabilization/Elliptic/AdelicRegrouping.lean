import Langlands.Stabilization.Elliptic.AdelicFibre
import Langlands.Global.AdelicGroupHaarMeasure
import Langlands.BaseChange.RegularOrbitalProfiles
import Langlands.BaseChange.TwistedOrbitalConjugation

/-! # The rational sum and the obstruction character expansion in one geometric class -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open Langlands.BaseChange Langlands.Global Langlands.GroupScheme Langlands.TraceFormula
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Stabilization.Elliptic

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Orbital

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] {dg : Measure H} {S : Set H}

/-- Centralizer measures on the locus `S` are carried to each other by conjugation. -/
def CentralizerMeasuresConjugate (m : RegularOrbitalMeasures (MonoidHom.id H) dg S) : Prop :=
  ∀ (x : S) (g : H) (h : twistedConj (MonoidHom.id H) g x.val ∈ S),
    m.centralizer ⟨_, h⟩ =
      (m.centralizer x).map (twistedCentralizerConj (MonoidHom.id H) x.val g)

/-- The ordinary orbital integral with the quotient measure of the family at `x`. -/
def orbitalValue (m : RegularOrbitalMeasures (MonoidHom.id H) dg S) (f : H → ℂ) (x : S) : ℂ :=
  orbitalIntegral x.val (m.quotient x) f

end Orbital

variable (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  (z : GeometricClass F G)

/-- All adelic points in the geometric adelic class induced by `z`. -/
def adelicLocus : Set (AdelicGroupPoints F G) :=
  {y | fromAdeles F G (ConjClasses.mk y) = fromClosure F G z}

/-- Representatives for the rational conjugacy classes in `z`. -/
abbrev RationalRepresentatives :=
  (c : RationalClasses F G z) → {x : SectionPoints F G // ConjClasses.mk x = c.val}

/-- Representatives for the adelic conjugacy classes in `z`. -/
abbrev AdelicRepresentatives :=
  (a : AdelicClasses F G z) → {y : AdelicGroupPoints F G // ConjClasses.mk y = a.val}

/-- The diagonal image of the chosen rational representative. -/
def diagonalPoint (r : RationalRepresentatives F G z) (c : RationalClasses F G z) :
    adelicLocus F G z :=
  ⟨extendSection F G (Adeles F) (r c).val, by
    change fromAdeles F G (ConjClasses.map (extendSection F G (Adeles F))
      (ConjClasses.mk (r c).val)) = fromClosure F G z
    rw [(r c).property]
    exact (localize F G z c).property⟩

/-- The chosen adelic representative, viewed as a point of the locus of integration. -/
def adelicPoint (s : AdelicRepresentatives F G z) (a : AdelicClasses F G z) :
    adelicLocus F G z :=
  ⟨(s a).val, (congrArg (fromAdeles F G) (s a).property).trans a.property⟩

/-- The count and the Tamagawa ratio at each rational lift, after clearing denominators. -/
def CentralizerCount (τI τG : ℝ) (k : ℕ) : Prop :=
  ∀ x : SectionPoints F G, ConjClasses.mk (extendSection F G (AlgebraicClosure F) x) = z →
    ∃ (I : GroupScheme (Spec (CommRingCat.of F))) (i : I ⟶ G),
      (G.pointCentralizer x).IsRepresentedBy i ∧ Smooth I.X.hom ∧ GeometricallyConnected I.X.hom ∧
      Finite (NumberFieldHasseKernel.Relative (F := F) i) ∧
      τI * (Nat.card (NumberFieldHasseKernel.Relative (F := F) i) : ℝ) = τG * (k : ℝ)

/-- The obstruction character average and the change of index in Kottwitz (9.6.1)–(9.6.5)
for a fixed geometric class. Only the support of the adelic orbital integrals is assumed finite. -/
def AdelicRegroupingStatement (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsSeparated G.X.hom] [QuasiCompact G.X.hom] (z : GeometricClass F G)
    (dg : Measure (AdelicGroupPoints F G)) [dg.IsHaarMeasure]
    (m : RegularOrbitalMeasures (MonoidHom.id (AdelicGroupPoints F G)) dg (adelicLocus F G z))
    (_hm : CentralizerMeasuresConjugate m)
    (f : AdelicGroupPoints F G → ℂ)
    (_hf : ∀ y : adelicLocus F G z,
      Integrable (twistedOrbitFunction (MonoidHom.id _) y.val f) (m.quotient y))
    (r : RationalRepresentatives F G z) (s : AdelicRepresentatives F G z)
    (_hfin : (Function.support (orbitalValue m f ∘ adelicPoint F G z s)).Finite)
    (K : Type v) [CommGroup K] [Fintype K]
    (obs : AdelicClasses F G z → K →* ℂˣ)
    (_hobs : ∀ a, obs a = 1 ↔ a ∈ Set.range (localize F G z))
    (e : AdelicClasses F G z → ℂ) (_he : ∀ c, e (localize F G z c) = 1)
    (τI τG : ℝ) (_hcount : CentralizerCount F G z τI τG (Fintype.card K)) : Prop :=
  let O := orbitalValue m f ∘ adelicPoint F G z s
  let R := orbitalValue m f ∘ diagonalPoint F G z r
  let W := fun (a : AdelicClasses F G z) (κ : K) => (obs a κ : ℂ) * e a * O a
  (∀ a, (Fintype.card K : ℂ)⁻¹ * (∑ κ : K, (obs a κ : ℂ)) =
    (Set.range (localize F G z)).indicator (fun _ => (1 : ℂ)) a) ∧
  (Function.support R).Finite ∧
  (Function.support (Function.uncurry W)).Finite ∧
  (τI : ℂ) * (∑ᶠ c, R c) = (τG : ℂ) * (∑ᶠ a, ∑ κ : K, W a κ)

end Langlands.Stabilization.Elliptic
