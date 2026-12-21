import Langlands.Stabilization.Elliptic.RegularInnerForm
import Langlands.Stabilization.Elliptic.RegularClassCount

/-! # The size of an adelic fibre in the inner form -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry GroupScheme Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

namespace RegularSetting

variable (S : RegularSetting F G) (z : StrongClass F S.J)

/-- The rational classes with localization `a`. -/
abbrev Fibre (a : AdelicClasses F G (S.e.image z)) :=
  {c : RationalClasses F G (S.e.image z) // localize F G (S.e.image z) c = a}

/-- The dual cokernel at the reference torus of (9.6.3). -/
abbrev Cokernel := TorusSha z.rep.a ⧸ (centreToTorusSha z.rep.a).range

end RegularSetting

/-- The fibre count in the inner form, with the dual cokernel computed in
the quasi-split group. -/
def RegularFibreCountStatement : Prop :=
  TorusShaDualityStatement →
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (S : RegularSetting F G) (z : StrongClass F S.J),
    Finite (S.Cokernel z) ∧ Finite (kottwitzGroup z.rep.a) ∧
    (Nat.card (S.Cokernel z) : ℚ) / Nat.card (kottwitzGroup z.rep.a) =
      groupTau S.a / Coefficient.tauOne (torusAction z.rep.a) (torusAction_open z.rep.a) ∧
    ∀ (a : AdelicClasses F G (S.e.image z)) (r : StrongRepresentative F G),
      ConjClasses.mk (extendSection F G (Adeles F) r.element) = a.val →
      let R := NumberFieldHasseKernel.Relative (F := F) r.a.inclusion
      Finite (S.Fibre z a) ∧ Nonempty (S.Fibre z a ≃ R) ∧
        Nat.card (S.Fibre z a) = Nat.card (S.Cokernel z)

end Langlands.Stabilization.Elliptic
