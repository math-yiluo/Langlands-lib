import Langlands.Shimura.PEL.HarrisKottwitzOrderReflection
import Langlands.AbelianScheme.Tate.PrimeToPIntegralLatticeReflection
import Langlands.AbelianScheme.PolarizedFiniteLevel.RationalDualWitnessPullback
import Langlands.AbelianScheme.PrimeToPDual

/-! # Prime-local actions and Rosati compatibility under a rational marking -/

open CategoryTheory AlgebraicGeometry
open Langlands.PrimeLocalIntegers Langlands.AbelianScheme.PolarizedFiniteLevel

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u v
namespace Langlands.AbelianScheme

variable {S : Scheme.{u}} (p : ℕ) [Fact p.Prime] {X Y : AbelianScheme S}

/-- Rationalization is faithful on prime-local homomorphisms over an arbitrary base. -/
theorem homPToHom0_injective_of_multiplicationIsogeny (X Y : AbelianScheme S) :
    Function.Injective (homPToHom0 p X Y) := by
  let _ : Module.IsTorsionFree ℤ (X ⟶ Y) := .of_smul_eq_zero (by
    intro n f hf
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      apply Tate.hom_nsmul_injective_of_pos (Int.natAbs_pos.mpr hn)
      change n.natAbs • f = n.natAbs • (0 : X ⟶ Y)
      rw [nsmul_zero]
      exact natAbs_nsmul_eq_zero.mpr hf)
  exact Module.Flat.rTensor_preserves_injective_linearMap
    (PrimeLocalIntegers.toRat p).toAddMonoidHom.toIntLinearMap
    (PrimeLocalIntegers.toRat_injective (p := p))

/-- Elementwise prime-local realizations of a rational order action assemble into an
algebra homomorphism, including in residue characteristic `p`. -/
theorem exists_orderAction_of_primeLocal {A : Type v} [Ring A] [Algebra ℚ A]
    (O : Subalgebra (PrimeLocalIntegers p) A) (ρ : A →ₐ[ℚ] End0 X)
    (h : ∀ b : O, ∃ g : HomP p X X, homPToHom0 p X X g = (ρ b).asHom) :
    ∃ j : O →ₐ[PrimeLocalIntegers p] EndP p X, ∀ b : O, endPToEnd0 p X (j b) = ρ b := by
  let f (b : O) : EndP p X := CategoryTheory.End.of (h b).choose
  have hf (b : O) : endPToEnd0 p X (f b) = ρ b :=
    CategoryTheory.End.ext (h b).choose_spec
  have hinj : Function.Injective (endPToEnd0 p X) := fun _ _ hfg =>
    congrArg CategoryTheory.End.of <| homPToHom0_injective_of_multiplicationIsogeny p X X
      (congrArg CategoryTheory.End.asHom hfg)
  refine ⟨{ toFun := f
            map_one' := ?_
            map_mul' := ?_
            map_zero' := ?_
            map_add' := ?_
            commutes' := ?_ }, hf⟩
  · apply hinj
    rw [hf, map_one, Subalgebra.coe_one, map_one]
  · intro b c
    apply hinj
    rw [map_mul, hf, hf, hf, Subalgebra.coe_mul, map_mul]
  · apply hinj
    rw [hf, map_zero, Subalgebra.coe_zero, map_zero]
  · intro b c
    apply hinj
    rw [(endPToEnd0 p X).map_add, hf, hf, hf, Subalgebra.coe_add]
    exact ρ.map_add (b : A) (c : A)
  · intro r
    apply hinj
    rw [hf, endPToEnd0_algebraMap, Subalgebra.coe_algebraMap, algebraMap_eq_rat, AlgHom.commutes]

section Order
variable {A : Type v} [Ring A] [Algebra ℚ A]
  (O : Subalgebra (PrimeLocalIntegers p) A) (ρ : A →ₐ[ℚ] End0 X)
  (h : ∀ b : O, ∃ g : HomP p X X, homPToHom0 p X X g = (ρ b).asHom)

/-- The prime-local order action induced by an elementwise realizable rational action. -/
def orderActionOfPrimeLocal : O →ₐ[PrimeLocalIntegers p] EndP p X :=
  (exists_orderAction_of_primeLocal p O ρ h).choose

@[simp] theorem endPToEnd0_orderActionOfPrimeLocal (b : O) :
    endPToEnd0 p X (orderActionOfPrimeLocal p O ρ h b) = ρ b :=
  (exists_orderAction_of_primeLocal p O ρ h).choose_spec b
end Order

variable (e : Rationalization.of X ≅ Rationalization.of Y)

theorem rationalEndConj_intertwine (a : End0 Y) :
    comp0 X X Y (rationalEndConj e a).asHom e.hom = comp0 X Y Y e.hom a.asHom := by
  change (e.hom ≫ a.asHom ≫ e.inv) ≫ e.hom = e.hom ≫ a.asHom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem rationalEndConj_intertwine_inv (a : End0 Y) :
    comp0 Y Y X a.asHom e.inv = comp0 Y X X e.inv (rationalEndConj e a).asHom := by
  change a.asHom ≫ e.inv = e.inv ≫ e.hom ≫ a.asHom ≫ e.inv
  rw [Iso.inv_hom_id_assoc]

variable [QuasiSeparatedSpace S] (P : Prerequisites.{u}) (WX : DualWitness X) (WY : DualWitness Y)

/-- A Rosati relation is preserved under simultaneous conjugation of endomorphisms
and pullback of any rational multiple of the form. -/
theorem rationalEndConj_rosati (μ : Hom0 Y (WY.dual P)) (r : ℚ) (a b : End0 Y)
    (h : comp0 _ _ _ a.asHom μ = comp0 _ _ _ μ (WY.rationalMap P WY b.asHom)) :
    comp0 _ _ _ (rationalEndConj e a).asHom (WX.rationalPullback P WY e.hom (r • μ)) =
      comp0 _ _ _ (WX.rationalPullback P WY e.hom (r • μ))
        (WX.rationalMap P WX (rationalEndConj e b).asHom) := by
  have hd := congrArg (WX.rationalMap P WY) (rationalEndConj_intertwine e b)
  rw [DualWitness.rationalMap_comp P WX WX WY, DualWitness.rationalMap_comp P WX WY WY] at hd
  rw [DualWitness.rationalPullback_smul, map_smul, map_smul, LinearMap.smul_apply]
  congr 1
  unfold DualWitness.rationalPullback
  simp only [comp0_assoc]
  rw [← comp0_assoc, rationalEndConj_intertwine, comp0_assoc, ← comp0_assoc a.asHom,
    h, comp0_assoc, hd]

/-- Descend the rational Rosati relation to prime-local endomorphisms and form. -/
theorem rosatiP_of_rational (μ : HomP p X (WX.dual P)) (a b : EndP p X)
    (h : comp0 _ _ _ (endPToEnd0 p X a).asHom (homPToHom0 p _ _ μ) =
      comp0 _ _ _ (homPToHom0 p _ _ μ) (WX.rationalMap P WX (endPToEnd0 p X b).asHom)) :
    compP p _ _ _ a.asHom μ = compP p _ _ _ μ (WX.dualP P p WX b.asHom) := by
  apply homPToHom0_injective_of_multiplicationIsogeny p X (WX.dual P)
  rw [homPToHom0_compP, homPToHom0_compP, DualWitness.homPToHom0_dualP P p WX WX]
  exact h

end Langlands.AbelianScheme
