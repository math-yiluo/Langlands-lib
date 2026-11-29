import Langlands.Correspondence.HenniartLadicTransport
import Langlands.Correspondence.HenniartLadicWeilTransportProof
import Langlands.Weil.Representation.IsomorphismInvarianceProof
import Langlands.Weil.Representation.SubquotientContinuity

/-! # Representatives of irreducible ℓ-adic Galois classes -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Henniart.LocalNumerical

open FiniteRepresentation Weil.Local.SepClosed
open scoped MonoidAlgebra ValuativeRel

universe uK uΩ uV

variable (K : Type uK) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  (Ω : Type uΩ) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  (ℓ : ℕ) [Fact ℓ.Prime]

local notation "E" => PadicAlgCl ℓ
local notation "Γ" => Ω ≃ₐ[K] Ω

/-- The class of an actual continuous irreducible ℓ-adic action with a finite coefficient model. -/
def irreducibleLadicClassOf {n : ℕ+} (A : FiniteRepresentation.{0, uΩ, uV} E Γ)
    (hc : IsLadicContinuous ℓ A) (hf : IsLadicDefinedOverFiniteExtension ℓ A)
    (hi : A.representation.IsIrreducible) (hr : A.rank = n) :
    IrreducibleLadicClass.{uK, uΩ, uV} K Ω ℓ n :=
  ⟨Quotient.mk _ ⟨A, hc, hf, hi⟩, hr⟩

@[simp]
theorem ladicClassForget_irreducibleLadicClassOf {n : ℕ+}
    (A : FiniteRepresentation.{0, uΩ, uV} E Γ)
    (hc : IsLadicContinuous ℓ A) (hf : IsLadicDefinedOverFiniteExtension ℓ A)
    (hi : A.representation.IsIrreducible) (hr : A.rank = n) :
    ladicClassForget K Ω ℓ (irreducibleLadicClassOf K Ω ℓ A hc hf hi hr) = classOf A :=
  rfl

/-- Every representative of a certified class has its rank, continuity, finite model,
and irreducibility. -/
theorem irreducibleLadicClass_rep_properties {n : ℕ+}
    (ρ : IrreducibleLadicClass.{uK, uΩ, uV} K Ω ℓ n)
    {A : FiniteRepresentation.{0, uΩ, uV} E Γ}
    (hA : classOf A = ladicClassForget K Ω ℓ ρ) :
    IsLadicContinuous ℓ A ∧ IsLadicDefinedOverFiniteExtension ℓ A ∧
      A.representation.IsIrreducible ∧ A.rank = n := by
  obtain ⟨B, hB⟩ := Quotient.exists_rep ρ.val
  have hB' : classOf B.val = ladicClassForget K Ω ℓ ρ :=
    congrArg (forgetPropertyClass _) hB
  obtain ⟨e⟩ := (classOf_eq_iff B.val A).mp (hB'.trans hA.symm)
  exact ⟨B.property.1.of_equiv ℓ e, B.property.2.1.of_equiv ℓ e,
    isIrreducible_of_equiv ℓ e B.property.2.2, (congrArg classRank hA).trans ρ.property⟩

/-- For `ℓ` away from the residue characteristic, restriction and scalar
extension of the given irreducible representative yield a continuous irreducible
complex Weil action. -/
theorem ladicScalarExtension_restrict_isContinuous_isIrreducible
    (hℓ : (ℓ : 𝓀[K]) ≠ 0) (ι : E →+* ℂ)
    (A : FiniteRepresentation.{0, uΩ, uV} E Γ)
    (hc : IsLadicContinuous ℓ A) (hf : IsLadicDefinedOverFiniteExtension ℓ A)
    (hi : A.representation.IsIrreducible) :
    let := IsSepClosure.sep_closed K (K := Ω)
    let B := ladicScalarExtension ℓ ι (A.restrict (localProjection K Ω).toMonoidHom)
    B.IsContinuous ∧ B.IsIrreducible := by
  let := IsSepClosure.sep_closed K (K := Ω)
  let : A.representation.IsIrreducible := hi
  let : Nontrivial A := IsSimpleModule.nontrivial E[Γ] A.representation.asModule
  have hpos : 0 < A.rank := Module.finrank_pos
  let k := A.rank - 1
  have hr : A.rank = (k.succPNat : ℕ) := by
    change A.rank = A.rank - 1 + 1
    omega
  let ρ := irreducibleLadicClassOf K Ω ℓ A hc hf hi hr
  obtain ⟨σ, hσ⟩ := Langlands.Henniart.ladicWeilTransport K Ω ℓ hℓ ι k ρ
  obtain ⟨C, hC⟩ := Quotient.exists_rep σ.val
  let B := ladicScalarExtension ℓ ι (A.restrict (localProjection K Ω).toMonoidHom)
  have hB : weilClassForget K Ω σ = classOf B := hσ
  have hC' : classOf C.val = weilClassForget K Ω σ :=
    congrArg (forgetPropertyClass _) hC
  obtain ⟨e⟩ := (classOf_eq_iff C.val B).mp (hC'.trans hB)
  exact ⟨(isContinuous_iff_of_equiv e).mp C.property.1,
    (Weil.IsomorphismInvariance.irreducible_iff e).mp C.property.2⟩

end Langlands.Henniart.LocalNumerical
