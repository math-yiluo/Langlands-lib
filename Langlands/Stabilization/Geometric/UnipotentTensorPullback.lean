import Langlands.Stabilization.Geometric.UnipotentTensorChange
import Langlands.Stabilization.Geometric.UnipotentMeasuredTransport

/-! # Tensor comparison for pullback through a global central extension -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F] {V W : Finset (Place F)}

namespace StableLeviLabel

/-- Equality up to scale on the distribution space of the specified part
is itself a test change for that part. -/
def onPart (a : StableLeviLabel.{0,0,0,0} F W) : a.TestChange a where
  matchTest f g k := ∀ d : a.Space, k * d.val f = d.val g
  total g := ⟨g,1,fun _ => one_mul _⟩
  ordinary := Equiv.refl _
  extended := Equiv.refl _
  selected := rfl
  orbital _ _ _ h i := h (a.B.D.A _ i)
  endoscopic _ _ _ h i := h (a.B.D.B _ i)
  elliptic _ _ _ h := h (a.B.C.ellipticVector _)

variable [DecidableEq (Place F)]

namespace Presentation

variable (a b : Presentation V W)

theorem compatible_on {t u : a.Y.T.space}
    (h : Set.EqOn t.val u.val (a.Z.originalDomain a.Y.P.subset)) :
    Compatible (a := a.label) (b := a.label) t u := by
  apply Compatible.change (onPart a.label)
  intro d
  rw [one_mul]
  exact DistributionBasis.eval_originalDomain (E := a.Y.D) a.Y.P.subset a.T.arch a.d.property d t u h

variable (q : GlobalCentralExtension b.G a.G)
    (P : Descent.BasisTransport a.D b.D) (Q : Descent.BasisTransport a.Y.D b.Y.D)
    (hp : P.PullsTests q) (hq : Q.PullsTests q)

/-- Test at the extra places obtained by composing with the localized
quotient maps. -/
def pullExtra (g : a.Y.P.tests) (x : b.G.Points (W \ V)) : ℂ :=
  g.val ⟨q.indicesAt _ x.1,q.pointsAt _ x.1 x.2⟩

include hp hq in
theorem pull_tensor (f : a.T.space) (g : a.Y.P.tests) (u : b.Y.P.tests)
    (hu : u.val = pullExtra a b q g) :
    Set.EqOn (Q.test (a.Y.P.tensor f g)).val (b.Y.P.tensor (P.test f) u).val
      (b.Z.originalDomain b.Y.P.subset) := by
  intro x hx
  let y := b.G.restrictPoints b.Y.P.subset (GeometricTests.forgetHeight b.Z W x)
  have hy : y.2 ∈ b.Z.domain V y.1 := hx
  have hz := hp.height ⟨y.1,⟨y.2,hy⟩⟩
  let z : a.Z.Domain W := ⟨q.indicesAt W x.1,q.onHeight hq.height x.1 x.2⟩
  have he : (a.G.restrictPoints a.Y.P.subset (GeometricTests.forgetHeight a.Z W z)).2 ∈
      a.Z.domain V (a.G.restrictPoints a.Y.P.subset (GeometricTests.forgetHeight a.Z W z)).1 := hz
  rw [hq.pullback,a.Y.P.tensor_apply,b.Y.P.tensor_apply,dite_eq_left he,dite_eq_left hy,
    hp.pullback,hu]
  rfl

include hp hq in
/-- Compatibility of enlarged labels for pullback gives a tensor change
without a reverse implication on the height domains. -/
def tensorChangeOfPullback
    (hi : ∀ p, a.ζ.IsUnipotentPart V p → b.ζ.IsUnipotentPart V (P.part p))
    (hc : ∀ t, Compatible (a := a.label) (b := b.label) t (Q.test t))
    (hm : ∀ g, pullExtra a b q g ∈ b.Y.P.tests) : a.TensorChange b where
  old := P
  identity := hi
  extra g := ⟨_,hm g⟩
  tensor f g := (hc _).trans (b.compatible_on (pull_tensor a b q P Q hp hq f g _ rfl))

end Presentation
end StableLeviLabel

variable [DecidableEq (Place F)]

/-- Use the actual enlargement at a stable index of the identity block. -/
def CoefficientCase.Enlargement.present {A : CoefficientCase.{0,0,0,0} F}
    (Y : A.Enlargement W) (hr : Y.Coverage) (hs : Y.StableTensor)
    (hq : A.G.toMultipleGroup.IsQuasiSplit) {p : A.ζ.Part W} (hp : A.ζ.IsUnipotentPart W p)
    (i : Y.atLevel.StableIndices p) : StableLeviLabel.Presentation A.V W :=
  ⟨A.G,A.Z,A.ζ,A.T,A.D,A.C,Y,hr,hs,hq,⟨⟨⟨p,i.val⟩,i.property.2⟩,hp⟩,i.property⟩

namespace Descent.EllipticTransport

open GeometricRange GlobalCentralTorus.UnramifiedProduct.Indexed

variable {M : CoefficientSystem.{0,0,0,0} F} (R : M.Resolved)
    {G H : GlobalKGroup F} {Z : GlobalCentralTorus G} {Y : GlobalCentralTorus H}
    {ζ : Z.Character} {ξ : Y.Character} {T : GeometricTests ζ V} {U : GeometricTests ξ V}
    {T' : GeometricTests ζ W} {U' : GeometricTests ξ W}
    {D : DistributionBasis ζ V T} {E : DistributionBasis ξ V U}
    {D' : DistributionBasis ζ W T'} {E' : DistributionBasis ξ W U'}
    (P : EllipticTransport M D E) (Q : EllipticTransport M D' E')
    {L : GlobalCentralTorus.UnramifiedProduct D D'} {K : GlobalCentralTorus.UnramifiedProduct E E'}
    (I : L.Indexed) (J : K.Indexed)

/-- Apply the pullback comparison to the whole measured change of
stable elliptic labels. The change at the original level is used only
to transport basis indices and the identity part. -/
def measuredTensorChange (A : R.RawFamilies) (hl : UnipotentRawLiftsStatement.{0,0,0,0,0})
    (hc : ConjugacyMeasureStatement.{0}) {q : GlobalCentralExtension H G}
    (hp : P.basis.PullsTests q) (hq : Q.basis.PullsTests q)
    (hI : ∀ f ∈ T'.adm, (Q.left R.b).invariantForm elliptic f =
      (Q.right R.b).invariantForm elliptic (Q.basis.test f))
    (hr : (I.withCoefficients (P.left R.b) (Q.left R.b)).Coverage)
    (hs : (I.withCoefficients (P.left R.b) (Q.left R.b)).StableTensor)
    (hr' : (J.withCoefficients (P.right R.b) (Q.right R.b)).Coverage)
    (hs' : (J.withCoefficients (P.right R.b) (Q.right R.b)).StableTensor)
    (hm : ∀ g : L.tests, (fun x : H.Points (W \ V) =>
      g.val ⟨q.indicesAt _ x.1,q.pointsAt _ x.1 x.2⟩) ∈ K.tests)
    (hu : G.toMultipleGroup.IsQuasiSplit) (p : ζ.Part W) (h : ζ.IsUnipotentPart W p)
    (i : (Q.sourceBlock R hu p h).Index) :
    ((I.withCoefficients (P.left R.b) (Q.left R.b)).present hr hs hu h i).TensorChange
      ((J.withCoefficients (P.right R.b) (Q.right R.b)).present hr' hs' (Q.quasi.mp hu)
        ((Q.measuredKernels R A hl hc hq).identity Q.weyl Q.variation h)
        ((Q.measuredChange R A hl hc hq hI hu p h).matching.index i)) :=
  StableLeviLabel.Presentation.tensorChangeOfPullback _ _ q P.basis Q.basis hp hq
    (fun _ ha => (P.measuredKernels R A hl hc hp).identity P.weyl P.variation ha)
    ((Q.measuredChange R A hl hc hq hI hu p h).compatible i) hm

end Descent.EllipticTransport
end Langlands.Stabilization.Geometric
