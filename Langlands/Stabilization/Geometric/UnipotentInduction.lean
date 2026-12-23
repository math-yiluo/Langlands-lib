import Langlands.Stabilization.Geometric.UnipotentContraction

/-! # Semisimple support under Levi induction -/

open Langlands.Global

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

namespace LeviInduction

variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
  (I : LeviInduction A)

/-- The two stable parts have representatives which, after the Levi embedding,
are geometrically conjugate in the ambient group at every place. -/
def MatchesParts (p : I.M.ζ.Part I.M.V) (q : A.ζ.Part A.V) : Prop :=
  ∃ c ∈ p.val, ∃ d ∈ q.val, ∃ (x : I.M.G.Points I.M.V) (y : A.G.Points A.V),
    x ∈ c.val ∧ y ∈ d.val ∧ ∀ v : I.M.V,
      let w : A.V := ⟨v.val, I.places ▸ v.property⟩
      let l := I.embedding.localLevi v.val
      (A.G.localGroup v.val).toMultipleGroup.GeometricallyConjugate
        (i := l.index (x.1 v)) (j := y.1 w) (l.toComponentMap.onPoints (x.1 v) (x.2 v)) (y.2 w)

/-- A nonzero projected induction preserves the image of the semisimple
part, up to geometric conjugacy and choice of central lift. -/
def SemisimpleSupport : Prop :=
  ∀ e q, I.indΓ e q ≠ 0 → I.MatchesParts e.1 q

end LeviInduction

/-- Detection of the identity part by the Levi embedding, and construction
of the identity parts and induction support needed on an enlarged level. -/
def UnipotentInductionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F},
    (∃! p, A.ζ.IsUnipotentPart A.V p) ∧
    (∀ (I : LeviInduction A) p q, I.MatchesParts p q →
      (I.M.ζ.IsUnipotentPart I.M.V p ↔ A.ζ.IsUnipotentPart A.V q)) ∧
    ∀ [DecidableEq (Place F)] {S : Finset (Place F)} {L : OrbitalLevis A} (X : L.Level S),
      X.full.EllipticInputs → (∀ i, (X.sub i).EllipticInputs) →
      (∀ i, (L.levi i).SemisimpleSupport) →
      ∀ p, A.ζ.IsUnipotentPart A.V p → Nonempty (X.IdentityParts p) ∧
        ∀ i e, e ∈ (L.levi i).M.D.Γunip → ∀ q, q ≠ p → (L.levi i).indΓ e q = 0

end Langlands.Stabilization.Geometric
