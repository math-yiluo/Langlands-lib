import Langlands.ClassFieldTheory.Global.Artin.FiniteArtin
import Langlands.Global.AdelicFunctoriality.IdeleClassNorm
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.IdeleNorm

/-! # The norm and the arithmetic Artin map on adele-ring units -/

set_option autoImplicit false

open NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality

namespace Langlands.ClassFieldTheory.Global.Artin

universe u v w x

/-- The unit and class comparisons preserve the idèle norm. For finite abelian
extensions, the arithmetic Artin map has the resulting class norm image as
kernel and carries norms in the base field to restriction of automorphisms. -/
def IdeleNormArtinComparison
    (K : Type u) (L : Type v) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] : Prop :=
  (∀ a : _root_.IdeleGroup L,
    _root_.IdeleGroup.equivAdeleRingUnits (_root_.IdeleGroup.norm K L a) =
      ideleNorm (K := K) (_root_.IdeleGroup.equivAdeleRingUnits a)) ∧
  (∀ a : _root_.IdeleClassGroup L,
    nyllIdeleClassEquiv K (_root_.ideleClassNorm K L a) =
      AdelicFunctoriality.ideleClassNorm (K := K) (nyllIdeleClassEquiv L a)) ∧
  (∀ [FiniteDimensional K L] [IsAbelianGalois K L],
    (arithmeticFiniteArtin K L).ker =
      (AdelicFunctoriality.ideleClassNorm (K := K) (L := L)).toMonoidHom.range) ∧
  (∀ [FiniteDimensional K L] [IsAbelianGalois K L]
      (M : Type w) (N : Type x) [Field M] [NumberField M] [Field N] [NumberField N]
      [Algebra K M] [Algebra M N] [Algebra K N] [IsScalarTower K M N]
      [Algebra L N] [IsScalarTower K L N] [FiniteDimensional M N] [IsAbelianGalois M N]
      (a : IdeleClasses M),
    ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K))
      (arithmeticFiniteArtin M N a) =
        arithmeticFiniteArtin K L (AdelicFunctoriality.ideleClassNorm (K := K) a))

end Langlands.ClassFieldTheory.Global.Artin
