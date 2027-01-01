import Langlands.Stabilization.Descent.ParameterTests
import Langlands.Stabilization.Descent.ParameterSupport

/-! # Localization of the ordinary stable-class injection -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.PrenormParameters

open GroupScheme TwistedElliptic StableParameters StableCorrespondence Global GeometricCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The local representative rule at a chosen torus transporter. The lifts
need only correct the translated cochain by the neutral centralizer. -/
structure LocalEvaluation {k : Type} [Field k] [CharZero k] (S : Space k) (B : Coordinates k)
    (χ : ↥S.Class ↪ Stab B) where
  L : QuasiSplitChart k
  D : TwistedInnerForm S.twist L
  T : EndoscopicTorus L
  geometric : T.Geometric
  mu : B.Mu ≃ T.Target
  weyl : B.W ≃* T.weyl
  central : ∀ (m : B.Mu) q, T.Represents q (mu m) → ∀ w n, n ∈ L.connectedPoints q →
    T.Carries T n (weyl w).val → w ∈ B.central m
  evaluate : ∀ (b : S.Point) y,
    let q := D.translate y (geometricPoint b.val)
    q ∈ T.incl.range → ∃ p : Pair B, p.classOf = χ ⟨_, Set.mem_range_self b⟩ ∧
      T.Represents q (mu p.mu) ∧ ∀ σ : Gal k, ∃ n, T.Carries T n (weyl (p.omega σ)).val ∧
        n * (D.translatedCochain y σ)⁻¹ ∈ L.connectedPoints q

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {I : Input F V}
  {L : QuasiSplitChart F} {A : MW.Frame L} {D : TwistedInnerForm I.X.twist L} {M : Model A D}

/-- Geometric data at a place in charts obtained by extending the same
origin, torus and cochain along the chosen embedding of algebraic closures. -/
structure CommonPlace {B : Coordinates F} (e : M.coords = B) (v : Place F)
    {U : Coordinates (Geometric.AtPlace F v)} (r : Change B U)
    (χ : ↥(atCompletion I.X.space v).Class ↪ Stab U) where
  data : LocalEvaluation (atCompletion I.X.space v) U χ
  restriction : r.restrict = (I.X.base.G.localization v).closure.res.toMonoidHom
  extend : Geom L.group →* Geom data.L.group
  injective : Function.Injective extend
  gal : ∀ (σ : Gal (Geometric.AtPlace F v)) x, extend ((show Gal F from r.restrict σ) • x) = σ • extend x
  twist : ∀ x, extend (geomAut L.twist x) = geomAut data.L.twist (extend x)
  cochain : ∀ σ, extend (D.u (r.restrict σ)) = data.D.u σ
  point : ∀ (a : I.Point) (b : (atCompletion I.X.space v).Point),
    I.coord v b.val = I.diagonal a v →
    extend (D.phi (geometricPoint a.val)) = data.D.phi (geometricPoint b.val)
  torus : A.T.Points →* data.T.Points
  incl : ∀ t, extend (A.T.incl t) = data.T.incl (torus t)
  conorm : ∀ t, data.T.conorm (torus t) = data.mu (r.torus (reindexMu e (A.T.conorm t)))
  carries : ∀ (w : A.T.weyl) n, A.T.Carries A.T n w.val →
    data.T.Carries data.T (extend n) (data.weyl (r.weyl (reindexW e w))).val
  connected : ∀ q n, n ∈ L.connectedPoints q → extend n ∈ data.L.connectedPoints (extend q)

/-- The square on rational points, the class condition in `RationalLocalization`
and the outside-place condition `RationalPlaces`, independently of coefficients. -/
def ParameterRestrictionsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {I : Input F V}
    (P : I.Parameters) {L : QuasiSplitChart F} {A : MW.Frame L}
    {D : TwistedInnerForm I.X.twist L} {M : Model A D} {C : Comparison M}
    (J : ClassComparison I.X.group.reductive C) (e : M.coords = P.source),
    let Q := withClasses P J e
    (∀ (v : Place F) {U : Coordinates (Geometric.AtPlace F v)} (r : Change P.source U)
      (χ : ↥(atCompletion I.X.space v).Class ↪ Stab U), r.IsRestriction →
      CommonPlace e v r χ → ∀ a : I.Point,
      ∃ b : (atCompletion I.X.space v).Point, I.coord v b.val = I.diagonal a v ∧
        χ ⟨_, Set.mem_range_self b⟩ = r.onStab (Q.chi (orbitClass a))) ∧
    ((∀ v : V, Nonempty (CommonPlace e v.val (P.restriction v) (P.localChi v))) →
      ∀ (c : I.GlobalClass) (O : I.Class),
        (Q.atV c).val ∈ rationalClasses O ↔ Q.label c ∈ Q.fibre O) ∧
    ∀ R : Q.Outside,
      (∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V →
        Nonempty (CommonPlace e (.inr v) (R.restriction v) (R.chi v))) → R.RationalPlaces

end Langlands.Stabilization.Descent.PrenormParameters
