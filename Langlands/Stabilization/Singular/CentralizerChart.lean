import Langlands.Stabilization.Singular.TransporterClass
import Langlands.Stabilization.Singular.GeometricProduct
import Langlands.Stabilization.Singular.CentralizerRank
import Langlands.GroupScheme.Dynamic.Functoriality

/-! # Geometric transporters for a represented semisimple centralizer -/

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Singular

open GroupScheme Global Elliptic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The represented centralizer in the derived group gives coordinates on
the geometric transporter. Every adelic member of the geometric class admits
a transporter in the derived group over the geometric adeles. -/
def CentralizerChartStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (J G P D H I : GroupScheme (Spec (CommRingCat.of F)))
    (p : P ⟶ J) (d : D ⟶ G) (j : H ⟶ J) (i : I ⟶ P) (x : SectionPoints F J),
    IsConnectedReductive J → IsConnectedReductive G → IsConnectedReductive H →
    IsDerivedSubgroup p → IsDerivedSubgroup d →
    (J.pointCentralizer x).IsRepresentedBy j →
    ((J.pointCentralizer x).comap p).IsRepresentedBy i →
    ∀ e : LocalGroupIso J G ((algSpec (CommRingCat.of F)).obj
        (op (CommAlgCat.of F (AlgebraicClosure F)))),
      let y := e.toFun (𝟙 _) (extendSection F J (AlgebraicClosure F) x)
      let a := (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom
        (Algebra.TensorProduct.includeLeft :
          AlgebraicClosure F →ₐ[F] AlgebraicClosure F ⊗[F] Adeles F)).op
      (∃! c : TransporterChart d y I, ∀ t : OverAdeles F I,
        c.i t ≫ d.hom.hom = e.toFun a (t ≫ i.hom.hom ≫ p.hom.hom)) ∧
      ∀ γA : AdelicGroupPoints F G,
        fromAdeles F G (ConjClasses.mk γA) = fromClosure F G (ConjClasses.mk y) →
        ∃ g, TransporterChart.Transports d y γA g

end Langlands.Stabilization.Singular
