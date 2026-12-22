import Langlands.Stabilization.Elliptic.RegularClassCount
import Langlands.Stabilization.Elliptic.RegularTorusQuotientProof
import Langlands.Stabilization.Elliptic.KottwitzBoundaryProof

/-! # Counting rational classes for a maximal torus by duality -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open GroupScheme.AlgebraicFundamentalGroup Coefficient
open scoped QuotientGroup

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Characters

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)

/-- Complex characters trivial on the image of `f` are the characters of its cokernel. -/
def charactersTrivialOnRange :
    {ψ : AddChar B ℂ // ∀ x, ψ (f x) = 1} ≃ AddChar (B ⧸ f.range) ℂ where
  toFun ψ := AddChar.toAddMonoidHomEquiv.symm
    (QuotientAddGroup.lift f.range ψ.1.toAddMonoidHom (by
      rintro _ ⟨x, rfl⟩
      rw [AddMonoidHom.mem_ker, AddChar.toAddMonoidHom_apply, ψ.2 x, ofMul_one]))
  invFun χ := ⟨χ.compAddMonoidHom (QuotientAddGroup.mk' f.range), fun x => by
    rw [AddChar.compAddMonoidHom_apply, QuotientAddGroup.mk'_apply,
      (QuotientAddGroup.eq_zero_iff (f x)).mpr (AddMonoidHom.mem_range.mpr ⟨x, rfl⟩),
      AddChar.map_zero_eq_one]⟩
  left_inv ψ := Subtype.ext (DFunLike.ext _ _ fun _ => rfl)
  right_inv χ := by
    refine DFunLike.ext _ _ fun y => ?_
    induction y using QuotientAddGroup.induction_on
    rfl

end Characters

section Kernel

variable {F : Type} [Field F] [NumberField F]

private theorem hasseKernel_mk_congr {G : GroupScheme (Spec (CommRingCat.of F))}
    {ξ η : Langlands.GroupScheme.Cocycle G (Over.mk (algebraBaseMap F (AlgebraicClosure F)))}
    (h : ξ = η) (hξ : ξ.LocallyTrivial) (hη : η.LocallyTrivial) :
    NumberFieldHasseKernel.mk ξ hξ = NumberFieldHasseKernel.mk η hη := by
  subst h
  rfl

/-- The map on everywhere locally trivial classes is functorial. -/
theorem hasseKernel_map_comp {G H L : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ H) (g : H ⟶ L) (x : NumberFieldHasseKernel F G) :
    NumberFieldHasseKernel.map (f ≫ g) x =
      NumberFieldHasseKernel.map g (NumberFieldHasseKernel.map f x) := by
  revert x
  refine Quot.ind ?_
  rintro ⟨ξ, hξ⟩
  change NumberFieldHasseKernel.map (f ≫ g) (NumberFieldHasseKernel.mk ξ hξ) =
    NumberFieldHasseKernel.map g (NumberFieldHasseKernel.map f (NumberFieldHasseKernel.mk ξ hξ))
  rw [NumberFieldHasseKernel.map_mk, NumberFieldHasseKernel.map_mk,
    NumberFieldHasseKernel.map_mk]
  refine hasseKernel_mk_congr ?_ _ _
  cases ξ
  simp only [Langlands.GroupScheme.Cocycle.map]
  congr 1

end Kernel

/-- The class count, conditional on the torus quotient of Kottwitz (1984), Lemma 4.3.1,
and on the connecting map of Kottwitz (1986), p. 395. -/
theorem regularClassCount_of (hQ : RegularTorusQuotientStatement)
    (hB : KottwitzBoundaryStatement) : RegularClassCountStatement := by
  intro hdual F _ _ G a hG hsc R C
  obtain ⟨D, q, p, hD, -, hp, ⟨e, he, hep⟩, hfib⟩ := hQ a hG hsc
  have hf : ∀ (χ : a.atChoice (AlgebraicClosure F) →ₗ[ℤ] Additive ℂˣ)
      (x : TorusLattice F a.torus),
      let y : TorusLattice F a.torus →ₗ[ℤ] Additive ℂˣ := (centreToTorusRep a).hom χ
      y x = χ (e.symm (x ≫ (CommGroupScheme.baseChange
        (algebraBaseMap F (AlgebraicClosure F))).map p)) := by
    intro χ x y
    rw [← hep x, LinearEquiv.symm_apply_apply]
    rfl
  obtain ⟨-, hfin, u, v, -, hv, hadj⟩ := hdual F a.torus D p a.isMaximal.1 hD
    (a.atChoice (AlgebraicClosure F)) (centreAction a) e he (centreAction_open a)
    (torusAction_open a) (centreToTorusRep a) hf
  have hker : ∀ x : NumberFieldHasseKernel F a.torus.toGrp,
      NumberFieldHasseKernel.map a.inclusion x = NumberFieldHasseKernel.trivial ↔
        ∀ b : CentreSha a, u x (centreToTorusSha a b) = 1 := by
    intro x
    have h₁ : NumberFieldHasseKernel.map a.inclusion x = NumberFieldHasseKernel.trivial ↔
        NumberFieldHasseKernel.map (CommGroupScheme.groupHom p) x =
          NumberFieldHasseKernel.trivial := by
      rw [hp, hasseKernel_map_comp]
      constructor
      · intro h
        rw [h, NumberFieldHasseKernel.map_trivial]
      · exact hfib _
    rw [h₁]
    constructor
    · intro h b
      rw [← hadj x b (centreToTorusSha a b) rfl, h, hv]
      rfl
    · intro h
      apply v.injective
      rw [hv]
      refine DFunLike.ext _ _ fun b => ?_
      rw [hadj x b (centreToTorusSha a b) rfl, h b]
      rfl
  have hC : Finite C := Finite.of_surjective _ (QuotientAddGroup.mk'_surjective _)
  let w : R ≃ AddChar C ℂ :=
    (u.subtypeEquiv hker).trans (charactersTrivialOnRange (centreToTorusSha a))
  have hcard : Nat.card (AddChar C ℂ) = Nat.card C := by
    have := Fintype.ofFinite C
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]
  have hR : Nat.card R = Nat.card C := (Nat.card_congr w).trans hcard
  refine ⟨Finite.of_equiv _ w.symm, hC, ⟨w⟩, hR, fun hell => ?_⟩
  obtain ⟨-, -, -, hratio⟩ := hB a hell
  rw [hR]
  exact hratio

/-- The regular elliptic class count and the ratio of relative Tamagawa numbers. -/
theorem regularClassCount : RegularClassCountStatement :=
  regularClassCount_of regularTorusQuotient kottwitzBoundary

end Langlands.Stabilization.Elliptic
