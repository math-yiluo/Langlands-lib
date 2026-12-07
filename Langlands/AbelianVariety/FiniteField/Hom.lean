import Langlands.AbelianScheme.GroupScheme
import WeilConjectures.AlgebraicGeometry.AbelianVariety.Basic

/-! # Homomorphisms of abelian varieties over a field -/

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands.AbelianVariety

variable {k : Type u} [Field k]

/-- An abelian variety with its given group law, viewed as a commutative group scheme. -/
abbrev commGroupScheme (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A] :
    CommGroupScheme (Spec (.of k)) :=
  { X := A, comm := inferInstance }

variable {A B : Over (Spec (.of k))} [GrpObj A] [GrpObj B]
  [IsAbelianVariety A] [IsAbelianVariety B]

/-- The additive group of homomorphisms of abelian varieties over `k`. -/
abbrev Hom (A B : Over (Spec (.of k))) [GrpObj A] [GrpObj B]
    [IsAbelianVariety A] [IsAbelianVariety B] :=
  commGroupScheme A ⟶ commGroupScheme B

/-- The morphism over `Spec k` underlying a homomorphism of abelian varieties. -/
abbrev Hom.overHom (f : Hom A B) : A ⟶ B :=
  (CommGroupScheme.groupHom f).hom.hom

instance (f : Hom A B) : IsMonHom f.overHom :=
  (CommGroupScheme.groupHom f).hom.isMonHom_hom

end Langlands.AbelianVariety
