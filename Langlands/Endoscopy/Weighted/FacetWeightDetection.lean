import Langlands.Endoscopy.Weighted.FacetWeightImageProof
import Langlands.Endoscopy.Weighted.GoodPrime
import Langlands.Algebra.FiniteOrderCongruenceProof

/-! # Detection of the weight transport by the toral Lie action -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard FiniteOrderCongruence

universe i x y r u

/-- The contragredient representation of character lattice automorphisms on
field-valued toral Lie vectors. -/
def toralRepresentation (D : BasedDatum.{i,x,y}) (L : Type r) [Field L] :
    (D.X ≃ₗ[ℤ] D.X) →* (ToralPoint D L ≃ₗ[L] ToralPoint D L) where
  toFun := LinearEquiv.congrLeft L L
  map_one' := rfl
  map_mul' _ _ := rfl

variable {D : BasedDatum.{i,x,y}}

private theorem exists_nsmul_of_toral_zero {L : Type r} [Field L]
    {χ : D.X} (h : ∀ X : ToralPoint D L, X χ = 0) :
    ∃ ψ : D.X, χ = ringChar L • ψ := by
  let e := (Module.finBasis ℤ D.X).equivFun
  have hd (j : Fin (Module.finrank ℤ D.X)) : (ringChar L : ℤ) ∣ e χ j := by
    apply (CharP.intCast_eq_zero_iff L (ringChar L) _).mp
    exact h ((Algebra.linearMap ℤ L).comp ((LinearMap.proj j).comp e.toLinearMap))
  choose w hw using hd
  refine ⟨e.symm w, e.injective ?_⟩
  rw [map_nsmul, LinearEquiv.apply_symm_apply]
  funext j
  change e χ j = ringChar L • w j
  rw [nsmul_eq_mul, hw]

/-- In characteristic at least three the toral representation is faithful
on every finite subgroup of integral lattice automorphisms. -/
theorem toralRepresentation_injective (L : Type r) [Field L] (hp : 3 ≤ ringChar L)
    (H : Subgroup (D.X ≃ₗ[ℤ] D.X)) [Finite H] :
    Function.Injective ((toralRepresentation D L).comp H.subtype) := by
  apply (injective_iff_map_eq_one _).mpr
  intro w hw
  have hw' (X : ToralPoint D L) (χ : D.X) : X (w.val.symm χ) = X χ :=
    DFunLike.congr_fun (DFunLike.congr_fun hw X) χ
  let σ := w.val.toAddEquiv
  have : AddGroup.FG D.X := Module.Finite.iff_addGroup_fg.mp inferInstance
  have hs : σ = AddEquiv.refl D.X := by
    apply finiteOrderCongruenceDetection D.X (ringChar L) hp ?_ σ ?_ ?_
    · rintro χ ⟨n, hn, hz⟩
      rw [← Nat.cast_smul_eq_nsmul ℤ] at hz
      have hχ : χ = 0 := (smul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
      rw [hχ, smul_zero]
    · refine ⟨orderOf w, orderOf_pos w, ?_⟩
      let f : H →* Equiv.Perm D.X :=
        { toFun := fun g => g.val.toEquiv
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      change (f w) ^ orderOf w = 1
      rw [← map_pow, pow_orderOf_eq_one, map_one]
    · intro χ
      have hz (X : ToralPoint D L) : X (w.val χ - χ) = 0 := by
        rw [map_sub, ← hw' X (w.val χ), LinearEquiv.symm_apply_apply, sub_self]
      obtain ⟨ψ, hψ⟩ := exists_nsmul_of_toral_zero hz
      exact ⟨ψ, sub_eq_iff_eq_add'.mp hψ⟩
  exact Subtype.ext (LinearEquiv.ext fun χ => DFunLike.congr_fun hs χ)

/-- Two realized weight transports coincide if their quotient acts trivially
on the toral Lie vectors over the algebraic closure of the residue field. -/
theorem Transport.weight_eq_of_toral {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
    {P : TameGrading B} {C : Chart R P} {t : Transport R k} {N : ℕ}
    (hg : WaldspurgerGood N (ringChar k)) (hrk : Module.finrank ℤ D.X ≤ N)
    (ht : C.Realizes t) {τ₁ τ₂ : TameOperator k}
    (he : ∀ (X : ToralPoint D (AlgebraicClosure k)) (χ : D.X),
      X ((t.weight τ₁).symm (t.weight τ₂ χ)) = X χ) : t.weight τ₁ = t.weight τ₂ := by
  by_cases h0 : Module.finrank ℤ D.X = 0
  · have : Subsingleton D.X := Module.finrank_zero_iff.mp h0
    exact LinearEquiv.ext fun _ => Subsingleton.elim _ _
  have hp : 3 ≤ ringChar (AlgebraicClosure k) := by
    rw [← Algebra.ringChar_eq k (AlgebraicClosure k)]
    have := hg.2.1
    omega
  obtain ⟨H, hH, hfin⟩ := weightImageStatement ht
  have hmem (τ : TameOperator k) : t.weight τ ∈ H := by
    rw [← SetLike.mem_coe, hH]
    exact ⟨τ, rfl⟩
  suffices (⟨_, hmem τ₁⟩ : H) = ⟨_, hmem τ₂⟩ from congrArg Subtype.val this
  apply toralRepresentation_injective (AlgebraicClosure k) hp H
  apply LinearEquiv.ext
  intro X
  apply LinearMap.ext
  intro χ
  change X ((t.weight τ₁).symm χ) = X ((t.weight τ₂).symm χ)
  simpa only [LinearEquiv.apply_symm_apply] using he X ((t.weight τ₂).symm χ)

end Langlands.Endoscopy.Weighted.Facet
