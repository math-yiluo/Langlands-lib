import Langlands.Stabilization.Descent.DescentSimple
import Langlands.Stabilization.Descent.DescentExtension

/-! # The modified Galois action on geometric centralizer points -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent
open GroupScheme TwistedElliptic DescentBased DescentSimple

namespace DescentPinned

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {A : MW.Frame L} {D : TwistedInnerForm θ L}
  {H : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))} [IsAffineHom H.X.hom]
  {q : Geom L.group}

/-- The model identifies the pinned torus with the intersection of the
connected centralizer and the ambient torus. -/
def Torus (A : MW.Frame L) (P : SplitPinning H) (e : rationalPoints H ≃* L.connectedPoints q) :
    Prop := ∀ y, (e y).val ∈ A.T.incl.range ↔ ∃ t, rationalPoints.map P.inclusion t = y

/-- Based lifts permute the torus orbits of the chosen points. -/
def Orbits (p : MW.Parameter A D) (q : Geom L.group) (P : SplitPinning H)
    (e : rationalPoints H ≃* L.connectedPoints q) (x : P.base.support → rationalPoints H) : Prop :=
  ∀ σ n, Lift p q σ n → ∃ w : Equiv.Perm P.base.support,
    ∀ i, ∃ t, move σ n (e (x i)).val = (e (act P t (x (w i)))).val

/-- Actions on labels and on the two centralizers given by normalized lifts. -/
def Actions {J : Type} (p : MW.Parameter A D) (q : Geom L.group) (b : J → Geom L.group) : Prop :=
  ∃ (n : Gal F → Geom L.group) (π : Gal F →* Equiv.Perm J)
    (α : Gal F →* MulAut (L.connectedPoints q)) (β : Gal F →* MulAut (L.I q)),
    IsLocallyConstant n ∧ (∀ σ, Lift p q σ (n σ) ∧ ∀ i, move σ (n σ) (b i) = b (π σ i)) ∧
    (∀ x, IsLocallyConstant fun σ => α σ x) ∧ (∀ i, IsLocallyConstant fun σ => β σ i) ∧
    ∀ σ m, Lift p q σ m →
      (∀ x : L.connectedPoints q, x.val ∈ A.T.incl.range → (α σ x).val = move σ m x.val) ∧
      (∀ i : L.I q, i.val ∈ A.T.incl.range → (β σ i).val = move σ m i.val) ∧
      ∀ w : Equiv.Perm J, (∀ i, move σ m (b i) = b (w i)) →
        w = π σ ∧ (∀ x, (α σ x).val = move σ m x.val) ∧ ∀ i, (β σ i).val = move σ m i.val

end DescentPinned

open DescentPinned

/-- A split model with marked simple points and compatible based transport
suffices to construct the modified actions, independently of normalized lifts. -/
def DescentPinnedStatement : Prop :=
  DescentBasedStatement → DescentSimpleStatement.{0} → DescentExtensionStatement →
  ∀ {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
    {A : MW.Frame L} {D : TwistedInnerForm θ L}
    (p : MW.Parameter A D) (q : Geom L.group), A.T.Represents q p.val.mu →
    ∀ {H : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))} [IsAffineHom H.X.hom]
      (P : SplitPinning H) (e : rationalPoints H ≃* L.connectedPoints q)
      (x : P.base.support → rationalPoints H),
      Torus A P e → Marks P x → Orbits p q P e x → Actions p q (fun i => (e (x i)).val)

end Langlands.Stabilization.Descent
