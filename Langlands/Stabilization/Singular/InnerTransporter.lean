import Langlands.Stabilization.Singular.CentralizerChart
import Langlands.Stabilization.Singular.DiscrepancyLift

/-! # The class of the transporter for an inner identification -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Singular

open GroupScheme Global Elliptic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Reference element, inner identification and represented centralizers for §6.2.
Here `P` and `D` are the derived groups of `J` and `G` respectively. -/
structure SemisimpleDatum (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) where
  J : GroupScheme (Spec (CommRingCat.of F))
  P : GroupScheme (Spec (CommRingCat.of F))
  D : GroupScheme (Spec (CommRingCat.of F))
  H : GroupScheme (Spec (CommRingCat.of F))
  I : GroupScheme (Spec (CommRingCat.of F))
  p : P ⟶ J
  d : D ⟶ G
  j : H ⟶ J
  i : I ⟶ P
  x : SectionPoints F J
  e : InnerIdentification J G
  hJ : IsConnectedReductive J
  hG : IsConnectedReductive G
  hH : IsConnectedReductive H
  hp : IsDerivedSubgroup p
  hd : IsDerivedSubgroup d
  hj : (J.pointCentralizer x).IsRepresentedBy j
  hi : ((J.pointCentralizer x).comap p).IsRepresentedBy i
  hD : IsSimplyConnected D

namespace SemisimpleDatum

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} (r : SemisimpleDatum F G)

/-- Reference point on the inner form. -/
def geometricPoint : Lie.AffinePoints G (AlgebraicClosure F) :=
  r.e.ψ.toFun (𝟙 _) (extendSection F r.J (AlgebraicClosure F) r.x)

/-- The geometric class under consideration. -/
def InClass (γA : AdelicGroupPoints F G) : Prop :=
  fromAdeles F G (ConjClasses.mk γA) = fromClosure F G (ConjClasses.mk r.geometricPoint)

/-- Coordinates over the embedding given by the inner identification. -/
def Compatible (c : TransporterChart r.d r.geometricPoint r.I) : Prop :=
  let a := (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom
    (Algebra.TensorProduct.includeLeft :
      AlgebraicClosure F →ₐ[F] AlgebraicClosure F ⊗[F] Adeles F)).op
  ∀ t, c.i t ≫ r.d.hom.hom = r.e.ψ.toFun a (t ≫ r.i.hom.hom ≫ r.p.hom.hom)

/-- Cohomology class before applying the duality map of §2.2. -/
def HasClass (γA : AdelicGroupPoints F G) (a : AdelicCentreH1 F r.I) : Prop :=
  ∃ c, r.Compatible c ∧ c.HasClass γA a

/-- The derived adelic orbit contains a rational point. -/
def MeetsByDerived (γA : AdelicGroupPoints F G) : Prop :=
  ∃ (h : AdelicGroupPoints F r.D) (x : SectionPoints F G),
    let b := r.D.affinePointsTarget r.d (CommAlgCat.of F (Adeles F))
    b h * γA * (b h)⁻¹ = extendSection F G (Adeles F) x

end SemisimpleDatum

/-- Existence and uniqueness of the class in §6.2 and its diagonal image criterion. -/
def InnerTransporterStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : SemisimpleDatum F G) (γA : AdelicGroupPoints F G), r.InClass γA →
      (∃! a, r.HasClass γA a) ∧
      ∀ a, r.HasClass γA a → (a ∈ Set.range (diagonalH1 F r.I) ↔ r.MeetsByDerived γA)

end Langlands.Stabilization.Singular
