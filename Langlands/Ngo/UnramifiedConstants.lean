import Langlands.Galois.Local.SeparableUnramifiedArithmeticStatement

/-! # Constants over the algebraic unramified integers -/

noncomputable section
set_option autoImplicit false
open IsLocalRing ValuativeRel

namespace Langlands.Ngo
open LocalGalois.Separable
universe u

/-- A residue section over the given finite constants, with the residue
field and its units as required for the geometric centre calculation. -/
def UnramifiedConstantsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k]
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Algebra k ↥𝒪[F]],
    let R := fixedFieldIntegers F
    let L := ResidueField R
    let i := (integerToFixedField F).comp (algebraMap k ↥𝒪[F])
    letI := ((residue R).comp i).toAlgebra
    IsAlgClosure k L ∧ (∀ z : Lˣ, IsOfFinOrder z) ∧
      ∃ l : L →+* R, (residue R).comp l = RingHom.id L ∧ l.comp (algebraMap k L) = i

end Langlands.Ngo
