import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.EulerPoincare

/-! # Local terms of an extension by zero from the well-definedness of the local terms

The local terms of the extension by zero `j_!F` of a lisse sheaf `F` on a dense open `U` of a
curve (`ZeroExtensionLocalTermsStatement`, Laumon (2.2.1), p. 155, with the boundary terms of
(2.2.1.2), p. 156) follow from the well-definedness of the local terms of constructible complexes
on curves (`LocalTermsStatement`, Laumon (2.2.1), pp. 155–156). -/

universe u

namespace Langlands.Henniart.Laumon

/-- `LocalTermsStatement` implies `ZeroExtensionLocalTermsStatement`. The cohomology sheaves of
`j_!F` are lisse on `U`, where `H^0(j_!F)` restricts to `F` and the others vanish. The terms at a
closed point of `U` are then the clause of `LocalTermsStatement` for an open on which all
cohomology sheaves are lisse, and the Swan term at a closed point off `U` is computed on `U`. The
generic rank, the vanishing of the stalk rank off `U` and the equality
`χ_c(X_k̄, j_!F) = χ_c(U_k̄, F)` use nothing from `LocalTermsStatement`. -/
def ZeroExtensionLocalTermsReductionStatement : Prop :=
  LocalTermsStatement.{u} → ZeroExtensionLocalTermsStatement.{u}

end Langlands.Henniart.Laumon
