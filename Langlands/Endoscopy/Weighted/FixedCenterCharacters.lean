import Langlands.Endoscopy.Nonstandard.CorootOrbit
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # The integral character images of a nonstandard pair in rational coinvariants -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard

namespace FixedCenterCharacters

variable {Γ : Type*} [Group Γ] (E : BasedDatum) (s : Γ →* E.datum.Aut)

/-- Rational action differences and the coroots of the Levi centralizer. -/
def relations : Submodule ℚ E.YQ :=
  Submodule.span ℚ {z | ∃ (γ : Γ) (y : E.YQ),
    z = y - (s γ).coweightEquiv.symm.baseChange ℤ ℚ _ _ y} ⊔
  Submodule.span ℚ (E.coroots Set.univ)

/-- The integral map to the rational quotient, with saturated kernel. -/
def project : E.Y →ₗ[ℤ] (E.YQ ⧸ relations E s) :=
  ((relations E s).mkQ.restrictScalars ℤ).comp (ratMap E.Y)

/-- The lattice in the quotient, including any surviving central directions. -/
abbrev X := LinearMap.range (project E s)

/-- Integral quotient onto the character lattice. -/
def restrict : E.Y →+ X E s := (project E s).rangeRestrict.toAddMonoidHom

/-- Image of the integral coroot lattice in the character lattice, using
`j_*⁻¹` in the map `a` when the source is the second datum. -/
def image (A : BasedDatum) (a : A.Y →+ E.Y) : AddSubgroup (X E s) :=
  (Submodule.span ℤ (A.datum.coroot '' Set.univ)).toAddSubgroup.map ((restrict E s).comp a)

/-- The integral image is finitely generated and lies in a rational vector space. -/
instance free : Module.Free ℤ (X E s) := by
  let : Module.IsTorsionFree ℤ (E.YQ ⧸ relations E s) := Module.IsTorsionFree.trans ℚ
  infer_instance

end FixedCenterCharacters

open FixedCenterCharacters

/-- On the sum of the integral character images, passage to the second
rational cocharacter space modulo the Levi and action differences is
injective. No condition on the other central directions is required. -/
def CorootCharacterImagesStatement {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    (E : BasedDatum) (s : Γ →* E.datum.Aut) : Prop :=
  ∀ (a : A.Y →+ E.Y) (b : B.Y →+ E.Y), Function.Injective a →
    (∀ γ y, a ((ρ.first γ).coweightEquiv.symm y) = (s γ).coweightEquiv.symm (a y)) →
    a '' (A.datum.coroot '' M.first) = Set.range E.datum.coroot →
    (∀ y, a.toIntLinearMap.baseChange ℚ (ψ.push.symm (ratMap B.Y y)) = ratMap E.Y (b y)) →
    let S₁ := image E s A a
    let S₂ := image E s B b
    ∃ e : ↥(S₁ ⊔ S₂) →+ (B.YQ ⧸ M.relations), Function.Injective e ∧
      (S₁.addSubgroupOf (S₁ ⊔ S₂)).map e = M.S₁ ∧
      (S₂.addSubgroupOf (S₁ ⊔ S₂)).map e = M.S₂

end Langlands.Endoscopy.Weighted
