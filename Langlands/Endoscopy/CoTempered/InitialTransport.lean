import Langlands.Endoscopy.Classification.LocalAubertInvolution
import Langlands.Representation.Aubert.General.CanonicalRationalTheorem17Targets
import Langlands.Representation.Smooth.IrreducibleGrothendieckProof

/-! # Connected Aubert transport of individual multiplicities -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification SmoothRep SmoothRep.IrreducibleGrothendieckProof
open SmoothRep.FiniteLengthGrothendieckGroup Aubert.General Aubert.General.RationalPointFamily
open GroupScheme Group.RelativeWeylIndexing
open scoped Classical CategoryTheory.MonObj

universe u g r
set_option maxHeartbeats 2000000

/-- Coefficients on the actual rational points. The first equality tests induction at
an ambient label and its dual. The second tests restriction at corresponding Levi
labels, with conjugation from the associated Levi included in the signed map. -/
def InitialTransportStatement : Prop :=
  ∀ {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (D : LocalGroup.RationalChart k) {L : LocalGroup.{g}}
    (e : D.X ≃ₜ* L.X) (hc : ∀ x, x ∈ L.identity) (π : L.Irr.{g,max (u+1) r})
    (J : Finset D.Roots),
    let C := D.system.{u,r} (D.pointMeasure e)
    let dual := (D.atGroup e hc).dual π
    let ind := inductionK0.{u,max (u+1) r} (C.h J) (C.closed J) (C.finite J).1 (C.finite J).2.1
    let DL := canonicalRationalLeviAlternatingOperator.{u,r} D.reductive D.i D.ν D.maximal
      D.generic dynamicInductionFiniteLength dynamicJacquetFiniteLength
    (∀ q q', DL J q = q' ∨ DL J q = -q' →
      (factorMap (ind q) ((D.change e hc).label π).val).natAbs =
        (factorMap (ind q') ((D.change e hc).label dual).val).natAbs) ∧
    (∀ [Fintype (Weyl D.i)],
      let cs := canonicalCoxeterSystem D.reductive D.i D.maximal D.ν D.generic
      ∀ (n : Group.RelativeWeyl.normalizer (torusPoints D.i))
        (hn : QuotientGroup.mk n = longestRep cs J),
        let J' := associatedSubset cs J
        let jac := fun I => jacquetK0.{u,max (u+1) r} (C.h I) (C.closed I)
          (C.finite I).2.2.1 (C.finite I).2.2.2
        let conj := conjugationK0.{u,max (u+1) r} (n : D.X)
          (conjugationMembership_of_map_eq _
            (canonicalAssociatedLeviConjugation D.reductive D.i D.maximal D.ν D.generic J n hn))
        let A := conj.comp (DL J')
        let basis := fun {G : Type u} [Group G] [TopologicalSpace G]
          (c : IrreducibleIsoClass.{0,u,max (u+1) r} ℂ G) => ofClass ℂ G c.toFiniteLengthIsoClass
        Function.Injective A →
        (∀ c, ∃ d, A (basis c) = basis d ∨ A (basis c) = -basis d) →
        ∀ y' y, A (basis y') = basis y ∨ A (basis y') = -basis y →
          (factorMap (jac J' (D.pointClass e π)) y').natAbs =
            (factorMap (jac J (D.pointClass e dual)) y).natAbs)

end Langlands.Endoscopy.CoTempered
