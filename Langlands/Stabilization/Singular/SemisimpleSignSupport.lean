import Langlands.Stabilization.Singular.SignedRegrouping
import Langlands.Stabilization.Singular.AdelicReductiveModel

/-! # Finite support of the signs in the adelic geometric class -/

noncomputable section
namespace Langlands.Stabilization.Singular

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Global NumberField IsDedekindDomain
open Geometric.Descent
open scoped _root_.CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- The group over the adele ring after scalar extension -/
abbrev adelicBase {F : Type} [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) :=
  (GroupScheme.baseChange (Spec.algebraMap F (Adeles F))).obj G

/-- The full centralizer over the adele ring. -/
def adelicPointCentralizer {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (a : AdelicGroupPoints F G) :
    SubgroupFunctor (adelicBase G) :=
  (adelicBase G).pointCentralizer
    ((baseChangeBasePointsEquiv (Spec.algebraMap F (Adeles F)) G).symm a)

/-- A reductive adelic centralizer, identification of its evaluations, and
quasi-splitness outside a finite set imply finite sign support. -/
def SemisimpleSignSupportStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : SemisimpleDatum F G),
    (∀ a : AdelicGroupPoints F G, r.InClass a →
      let C := fun v : HeightOneSpectrum (𝓞 F) => neutralCentralizer
        (connectedReductiveFieldExtensionStatement F (v.adicCompletion F) G r.hG)
        (adelicSection G (adeleFiniteEvaluation F v) a)
      (∃ (I : GroupScheme (Spec (CommRingCat.of (Adeles F)))) (i : I ⟶ adelicBase G),
        (adelicPointCentralizer a).IsRepresentedBy i ∧ IsReductive I ∧
          ∀ v, Nonempty (finiteFibre I v ≅ C v)) ∧
      ∀ᶠ v in Filter.cofinite, IsQuasiSplit (C v) ∧ signAt r.hG a (adeleFiniteEvaluation F v) = 1) ∧
    r.FiniteSigns ∧ ∀ a ε, r.HasClassSign a ε ↔ ε = r.classSign a

end Langlands.Stabilization.Singular
