import Langlands.Global.Arithmetic.HarrisProposition48SingletonMonomialProof
import Langlands.Galois.HeckeCharacterCoefficientRealization
import Langlands.Galois.HeckeInduction.GoodPlace

/-!
# Restriction to `D` of the induced representation with general coefficients

Let `ψ` be a compatible `λ`-adic realization of `ξ · ‖·‖^{b/2}` on `E'`, and let
`χ = f ∘ ψ_λ` be one of its members composed with a continuous ring homomorphism
`f : L_λ → C`. In the situation of the Proposition 4.8 descent with a single Mackey
double coset, the restriction to `Gal(D̄/D)` of the representation of `Gal(Ē/E)` induced from
`χ` is irreducible, has scalar endomorphisms, and is equivalent to the representation of
`Gal(D̄/D)` induced from the restriction of `χ` to the absolute Galois group of the
compositum `M = D · E'` (`pullbackAlongClosure_inducedObject_spec`).

The proof is the Mackey argument of `pullbackAlongClosure_induced_spec` with coefficients in
`C`: a single double coset gives the restriction as an induction from `Gal(M̄/M)`, and the
separation of the conjugates of the inducing character on the image of `Gal(L̄/L)` follows
from `mem_range_of_transportConj_invariant`, since `f` is injective.
-/

noncomputable section

universe uF

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Langlands.Global.Harris

open Langlands.GaloisRepresentation Langlands.FiniteRepresentation
open Langlands.Global.AdelicFunctoriality

namespace Proposition48Problem

variable (Q : Proposition48Problem.{uF}) (D : IntermediateField Q.E Q.L)

attribute [local instance 1100] DivisionSemiring.to_moduleIsTorsionFree in
/-- The restriction to the absolute Galois group of `D` of the representation induced from
`f ∘ ψ_λ` is irreducible, has scalar endomorphisms, and is equivalent to the representation
induced from the restriction of `f ∘ ψ_λ` along `E' → M`. -/
theorem pullbackAlongClosure_inducedObject_spec
    [Algebra D (Q.mackeyField D 1)] [Algebra Q.E' (Q.mackeyField D 1)]
    (hDM : ∀ d : D, ((algebraMap D (Q.mackeyField D 1) d : Q.mackeyField D 1) : Q.L) = d)
    (hE'M : ∀ a : Q.E', ((algebraMap Q.E' (Q.mackeyField D 1) a : Q.mackeyField D 1) : Q.L) =
      algebraMap Q.E' Q.L a)
    (hcard : Nat.card (Q.MackeyIndex D) = 1) [Normal Q.E Q.L] [Normal Q.E D]
    (hreg : IsRelativelyRegular Q.E Q.ξ) (hconj : IsConjugateInverse Q.ξ) (b : ℕ)
    {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (ψ : (lam : FinitePlace L) → LambdaAdicCharacter Q.E' L lam)
    (hψ : IsCompatibleLambdaAdicRealization ι
      (Q.ξ * HeckeCharacter.normPower Q.E' ((b : ℂ) / 2)) ψ)
    (e : AlgebraicClosure Q.E →ₐ[Q.E] AlgebraicClosure Q.E')
    (eD : AlgebraicClosure Q.E →ₐ[Q.E] AlgebraicClosure D)
    (eM : AlgebraicClosure D →ₐ[D] AlgebraicClosure (Q.mackeyField D 1))
    (ej : AlgebraicClosure Q.E' →ₐ[Q.E'] AlgebraicClosure (Q.mackeyField D 1))
    (lam : FinitePlace L) {C : Type} [Field C] [TopologicalSpace C] [IsTopologicalRing C]
    (f : FiniteCompletion L lam →+* C) (hf : Continuous f) :
    (pullbackAlongClosure eD
        (HeckeInduction.inducedObject e (mapCoefficients f hf (ψ lam)))).val.representation.IsIrreducible ∧
      HasScalarEndomorphisms (pullbackAlongClosure eD
        (HeckeInduction.inducedObject e (mapCoefficients f hf (ψ lam)))).val ∧
      Nonempty (FiniteRepresentation.Equiv
        (pullbackAlongClosure eD
          (HeckeInduction.inducedObject e (mapCoefficients f hf (ψ lam)))).val
        (HeckeInduction.inducedObject eM
          ((mapCoefficients f hf (ψ lam)).comp (restrictionAlongClosure ej))).val) := by
  classical
  set χ := mapCoefficients f hf (ψ lam) with hχdef
  have : IsScalarTower Q.E D (Q.mackeyField D 1) := Q.isScalarTower_mackeyD D hDM
  have : IsScalarTower Q.E Q.E' (Q.mackeyField D 1) := Q.isScalarTower_mackeyE' D hE'M
  have : IsScalarTower D (Q.mackeyField D 1) Q.L := Q.isScalarTower_mackeyL D hDM
  have : Algebra.IsAlgebraic D (Q.mackeyField D 1) :=
    Algebra.IsAlgebraic.tower_top (K := Q.E) D
  have : Normal D Q.L := Normal.tower_top_of_normal Q.E D Q.L
  let H := (restrictionAlongClosure e).toMonoidHom.range
  let S := (restrictionAlongClosure eM).toMonoidHom.range
  have : H.FiniteIndex := finiteIndex_range_restrictionAlongClosure e
  have : S.FiniteIndex := finiteIndex_range_restrictionAlongClosure eM
  let rD := (restrictionAlongClosure eD).toMonoidHom
  let x := mackeyElement e eD eM ej
  have hconjM (y : Field.absoluteGaloisGroup (Q.mackeyField D 1)) :
      x * rD (restrictionAlongClosure eM y) * x⁻¹ =
        restrictionAlongClosure e (restrictionAlongClosure ej y) :=
    mackeyElement_conj e eD eM ej y
  have hκmem : ∀ s : S, (MulAut.conj x).toMonoidHom (rD.comp S.subtype s) ∈ H := by
    rintro ⟨_, y, rfl⟩
    exact ⟨restrictionAlongClosure ej y, (hconjM y).symm⟩
  let κ : S →* H := ((MulAut.conj x).toMonoidHom.comp (rD.comp S.subtype)).codRestrict H hκmem
  have hS : ∀ ℓ, x * rD ℓ * x⁻¹ ∈ H → ℓ ∈ S := fun ℓ hℓ =>
    mem_range_of_conj_mem e eD eM ej
      (fun φ₁ φ₂ h => Q.mackeyField_algHom_ext D hDM hE'M φ₁ φ₂ h) ℓ hℓ
  have : rD.range.Normal := range_restrictionAlongClosure_normal eD
  have hcover : ∀ g, ∃ (h : H) (ℓ : Field.absoluteGaloisGroup D), g = h * (x * rD ℓ) :=
    fun g => exists_mul_mul_of_mul_cover H rD
      (fun g => exists_mul_of_galois_mul e eD (Q.exists_mul_of_card_mackeyIndex_eq_one D hcard) g)
      x g
  let φ : H →* Cˣ := HeckeInduction.descended e χ
  let A0 := FiniteRepresentation.twist φ (FiniteRepresentation.of (1 : Representation C H C))
  let E1 : FiniteRepresentation.Equiv
      (pullbackAlongClosure eD (HeckeInduction.inducedObject e χ)).val
      (restrict rD (induce H A0)) :=
    { toLinearEquiv := LinearEquiv.refl _ _
      isIntertwining' := fun _ => rfl }
  let E3 : FiniteRepresentation.Equiv (restrict rD (induce H A0)) (induce S (restrict κ A0)) :=
    restrictInduceEquivOfOneCoset H rD x S κ (fun _ => rfl) hS hcover A0
  let E4 := induceEquiv S (restrictTwistLineEquiv κ φ)
  let Echain := E1.trans (E3.trans E4)
  have hφκ : (φ.comp κ).comp (restrictionAlongClosure eM).toMonoidHom.rangeRestrict =
      (χ.comp (restrictionAlongClosure ej)).toMonoidHom := by
    refine MonoidHom.ext fun y => ?_
    have h1 : κ ((restrictionAlongClosure eM).toMonoidHom.rangeRestrict y) =
        (restrictionAlongClosure e).toMonoidHom.rangeRestrict (restrictionAlongClosure ej y) :=
      Subtype.ext (hconjM y)
    change φ (κ ((restrictionAlongClosure eM).toMonoidHom.rangeRestrict y)) = _
    rw [h1]
    exact HeckeInduction.descended_apply e χ _
  have hval : ∀ (s : S) (w : Field.absoluteGaloisGroup (Q.mackeyField D 1)),
      (s : Field.absoluteGaloisGroup D) = restrictionAlongClosure eM w →
        (φ.comp κ) s = χ (restrictionAlongClosure ej w) := fun s w hs => by
    rw [show s = (restrictionAlongClosure eM).toMonoidHom.rangeRestrict w from Subtype.ext hs]
    exact DFunLike.congr_fun hφκ w
  have hinj : Function.Injective (Units.map f.toMonoidHom) := fun a a' h =>
    Units.ext (f.injective (congrArg Units.val h))
  -- the normal subgroup coming from the absolute group of `L`
  let κ' : AlgebraicClosure (Q.mackeyField D 1) →ₐ[Q.mackeyField D 1] AlgebraicClosure Q.L :=
    IsAlgClosed.lift
  let rL := (restrictionAlongClosure (closureThroughM eM κ')).toMonoidHom
  have : rL.range.Normal := range_restrictionAlongClosure_closureThroughM_normal eM κ'
  have hNS : rL.range ≤ S := range_closureThroughM_le eM κ'
  have separate : ∀ x' y' : Field.absoluteGaloisGroup D,
      Induction.coset S x' ≠ Induction.coset S y' →
        ∃ n : rL.range,
          ((φ.comp κ).comp (Subgroup.inclusion hNS)) (MulAut.conjNormal x' n) ≠
          ((φ.comp κ).comp (Subgroup.inclusion hNS)) (MulAut.conjNormal y' n) := by
    intro x' y' hne
    by_contra hall
    push Not at hall
    apply hne
    apply Quotient.sound
    change QuotientGroup.rightRel S x' y'
    rw [QuotientGroup.rightRel_apply]
    apply Q.mem_range_of_transportConj_invariant D hDM hE'M hreg hconj b ι ψ hψ eM ej κ' lam
    intro z
    let m := restrictionAlongClosure (closureThroughM eM κ') z
    have hm : y'⁻¹ * m * y'⁻¹⁻¹ ∈ rL.range :=
      (inferInstance : rL.range.Normal).conj_mem m ⟨z, rfl⟩ y'⁻¹
    have h := hall ⟨y'⁻¹ * m * y'⁻¹⁻¹, hm⟩
    have h1 : ((Subgroup.inclusion hNS (MulAut.conjNormal x' ⟨y'⁻¹ * m * y'⁻¹⁻¹, hm⟩) : S) :
        Field.absoluteGaloisGroup D) = restrictionAlongClosure eM
          (restrictionAlongClosure κ' (transportConj eM κ' (y' * x'⁻¹) z)) := by
      refine Eq.trans ?_ (restrictionAlongClosure_closureThroughM eM κ' _)
      refine Eq.trans ?_ (conj_restrictionAlongClosure_closureThroughM eM κ' _ z)
      simp only [Subgroup.coe_inclusion, MulAut.conjNormal_apply, m]
      group
    have h2 : ((Subgroup.inclusion hNS (MulAut.conjNormal y' ⟨y'⁻¹ * m * y'⁻¹⁻¹, hm⟩) : S) :
        Field.absoluteGaloisGroup D) =
          restrictionAlongClosure eM (restrictionAlongClosure κ' z) := by
      refine Eq.trans ?_ (restrictionAlongClosure_closureThroughM eM κ' z)
      simp only [Subgroup.coe_inclusion, MulAut.conjNormal_apply, m]
      group
    exact hinj ((hval _ _ h1).symm.trans (h.trans (hval _ _ h2)))
  obtain ⟨hirr, hscal⟩ := induce_twist_irreducible_scalar_of_separation S rL.range hNS
    (φ.comp κ) separate
  have hφeq : φ.comp κ = HeckeInduction.descended eM (χ.comp (restrictionAlongClosure ej)) :=
    (MonoidHom.cancel_right (MonoidHom.rangeRestrict_surjective _)).mp
      (hφκ.trans (descendedCharacter_comp_rangeRestrict eM _).symm)
  exact ⟨isIrreducible_of_equiv Echain.symm hirr,
    hasScalarEndomorphisms_of_equiv Echain.symm hscal,
    ⟨Echain.trans (induceEquiv S (twistLineEquivOfEq hφeq))⟩⟩

end Proposition48Problem

end Langlands.Global.Harris
