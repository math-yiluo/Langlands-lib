import Langlands.Correspondence.Laumon.EulerPoincare

/-! # Properties of open subschemes over a field -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] (X : Over (Spec (.of k))) (U : X.left.Opens)

theorem openOver_locallyOfFiniteType [LocallyOfFiniteType X.hom] :
    LocallyOfFiniteType (openOver X U).hom :=
  inferInstance

theorem openOver_quasiCompact [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] :
    QuasiCompact (openOver X U).hom :=
  inferInstance

theorem openOver_isSeparated [IsSeparated X.hom] : IsSeparated (openOver X U).hom :=
  inferInstance

theorem openOver_compactSpace [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] :
    CompactSpace (openOver X U).left :=
  inferInstance

theorem openOver_quasiSeparatedSpace [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] :
    QuasiSeparatedSpace (openOver X U).left :=
  inferInstance

end Langlands.Henniart.Laumon
