import Langlands.Stabilization.Elliptic.TorusShaBridge
import Langlands.Stabilization.Elliptic.TorusShaFinite
import Langlands.Stabilization.Elliptic.TorusShaLattice

/-! # The duality for one torus, from the Galois description of `ker¹` -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.TorusShaAssembly

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme NumberField
open Langlands.ClassFieldTheory.Global Langlands.Stabilization.Coefficient
open GroupScheme.NumberFieldHasseKernel

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]

/-- The Galois description of `ker¹` as an equivalence. -/
def hasseGaloisEquiv (hS1 : NumberFieldHasseKernelGaloisStatement)
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [Smooth G.X.hom] :
    NumberFieldHasseKernel F G ≃ GaloisKernel G :=
  (Equiv.ofInjective _ (hS1 F G).1).trans (Equiv.subtypeEquivProp (hS1 F G).2)

/-- **Duality for one torus**, given the Galois description of `ker¹`, the comparison at real
places and a splitting field `K ⊂ F̄`. -/
def torusCharEquiv (hS1 : NumberFieldHasseKernelGaloisStatement)
    (hreal : RealFundamentalClassStatement.{0})
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (K : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F K] [IsGalois F K]
    [NumberField K]
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
    (hτ : IsOpen ((cocharacterLattice.galoisRepresentation F (AlgebraicClosure F) T).ker :
      Set Gal(AlgebraicClosure F/F))) :
    NumberFieldHasseKernel F T.toGrp ≃
      AddChar (kerOne (cocharacterLattice.galoisRepresentation F (AlgebraicClosure F) T) hτ) ℂ :=
  haveI : IsAffine T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  haveI : Smooth T.toGrp.X.hom := hT.smooth
  haveI : Module.Free (ULift.{0} ℤ) (TorusPointsTensorGalois.latticeRepresentation F K T) :=
    TorusPointsTensorGalois.latticeRepresentation_free F K T hs
  haveI : Module.Finite (ULift.{0} ℤ) (TorusPointsTensorGalois.latticeRepresentation F K T) :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F K T hs
  (hasseGaloisEquiv hS1 T.toGrp).trans
    ((TorusShaBridge.galoisKernelEquiv T K hs hT).symm.trans
      (TorusShaFinite.cokernelCharEquiv K hreal
        (TorusPointsTensorGalois.latticeRepresentation F K T) hτ
        (TorusShaLattice.latticeEquiv_galois K T hs) (TorusShaLattice.res_ker_le K T hs)))

end Langlands.Stabilization.Elliptic.TorusShaAssembly
