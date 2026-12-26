import Langlands.Stabilization.Elliptic.KerOneFiniteLevel
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Langlands.Cohomology.Tate.PGroupTateVanishingProof

/-! # Pontryagin duality between first homology modulo corestrictions and the localization
kernel of the dual torus -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.TorusShaPairing

open CharacterDuality

set_option autoImplicit false

section Units

variable {Q : Type*} [AddCommGroup Q]

/-- A homomorphism to `ℂˣ`, viewed as a complex additive character. -/
def unitsToChar : (Q →+ Additive ℂˣ) →+ AddChar Q ℂ where
  toFun χ :=
    { toFun := fun q => ((Additive.toMul (χ q) : ℂˣ) : ℂ)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b => by simp }
  map_zero' := by
    ext q
    simp
  map_add' χ χ' := by
    ext q
    simp [AddChar.add_apply]

@[simp] theorem unitsToChar_apply (χ : Q →+ Additive ℂˣ) (q : Q) :
    unitsToChar χ q = ((Additive.toMul (χ q) : ℂˣ) : ℂ) :=
  rfl

/-- The unit-valued map attached to a complex additive character. -/
def charToUnits (ψ : AddChar Q ℂ) : Q →+ Additive ℂˣ where
  toFun q := Additive.ofMul
    (⟨ψ q, ψ (-q), by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one],
      by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]⟩ : ℂˣ)
  map_zero' := by
    apply Additive.toMul.injective
    apply Units.ext
    exact AddChar.map_zero_eq_one ψ
  map_add' a b := by
    apply Additive.toMul.injective
    apply Units.ext
    exact AddChar.map_add_eq_mul ψ a b

theorem unitsToChar_bijective : Function.Bijective (unitsToChar (Q := Q)) := by
  constructor
  · intro χ χ' h
    ext1 q
    apply Additive.toMul.injective
    apply Units.ext
    exact DFunLike.congr_fun h q
  · intro ψ
    exact ⟨charToUnits ψ, DFunLike.ext _ _ fun q => rfl⟩

/-- `Hom(Q, ℂˣ)` and the complex additive characters of `Q`. -/
def unitsCharEquiv : (Q →+ Additive ℂˣ) ≃+ AddChar Q ℂ :=
  AddEquiv.ofBijective unitsToChar unitsToChar_bijective

/-- Precomposition with an additive equivalence on additive characters. -/
def precompose {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    AddChar B ℂ ≃ AddChar A ℂ where
  toFun ψ := ψ.compAddMonoidHom e.toAddMonoidHom
  invFun φ := φ.compAddMonoidHom e.symm.toAddMonoidHom
  left_inv ψ := DFunLike.ext _ _ fun b => by
    change ψ (e (e.symm b)) = ψ b
    rw [AddEquiv.apply_symm_apply]
  right_inv φ := DFunLike.ext _ _ fun a => by
    change φ (e.symm (e a)) = φ a
    rw [AddEquiv.symm_apply_apply]

@[simp] theorem precompose_apply {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B)
    (ψ : AddChar B ℂ) (a : A) : precompose e ψ a = ψ (e a) :=
  rfl

end Units

section Duality

variable {k G : Type} [CommRing k] [Group G] (A : Rep.{0} k G) {ι : Type} (H : ι → Subgroup G)

/-- The classes trivial on all `H i` are the characters of first homology modulo the
corestrictions. -/
def shaCharEquiv :
    sha A (Additive ℂˣ) H ≃+ AddChar (groupHomology.H1 A ⧸ coresRange A H) ℂ :=
  (AddEquiv.ofBijective _ (shaChar_bijective A (Additive ℂˣ) H (Module.Baer.of_divisible _))).trans
    unitsCharEquiv

theorem shaCharEquiv_apply (c : sha A (Additive ℂˣ) H) (y : groupHomology.H1 A) :
    shaCharEquiv A H c (QuotientAddGroup.mk y) =
      ((Additive.toMul (toChar A (Additive ℂˣ) c.1 y) : ℂˣ) : ℂ) :=
  rfl

variable [Finite (groupHomology.H1 A ⧸ coresRange A H)]

/-- **Pontryagin duality.** First homology modulo corestrictions is the character group of the
classes trivial on all `H i`. -/
def homologyPairing :
    (groupHomology.H1 A ⧸ coresRange A H) ≃ AddChar (sha A (Additive ℂˣ) H) ℂ :=
  (AddChar.doubleDualEquiv (α := groupHomology.H1 A ⧸ coresRange A H)).toEquiv.trans
    (precompose (shaCharEquiv A H))

theorem homologyPairing_apply (q : groupHomology.H1 A ⧸ coresRange A H)
    (c : sha A (Additive ℂˣ) H) :
    homologyPairing A H q c = shaCharEquiv A H c q :=
  rfl

end Duality

section Finiteness

open Langlands.Tate

/-- First group homology of a finite group with coefficients in a finitely generated integral
representation is finite: it is finitely generated and killed by the group order. -/
theorem finite_H1 {G : Type} [Group G] [Fintype G] (X : Rep.{0} IntegralScalar.{0} G)
    [Module.Finite IntegralScalar.{0} X] : Finite (groupHomology.H1 X) := by
  classical
  let _ : Module.Finite ℤ X := Module.Finite.trans IntegralScalar.{0} X
  let e : (G →₀ X) ≃+ (G → X) := Finsupp.addEquivFunOnFinite
  let Z : AddSubgroup (G → X) := (groupHomology.cycles₁ X).toAddSubgroup.map e.toAddMonoidHom
  have hZ : (AddSubgroup.toIntSubmodule Z).FG := IsNoetherian.noetherian _
  have : Module.Finite ℤ (AddSubgroup.toIntSubmodule Z) := Module.Finite.iff_fg.mpr hZ
  have hmem : ∀ z : AddSubgroup.toIntSubmodule Z, e.symm z.1 ∈ groupHomology.cycles₁ X := by
    rintro ⟨z, x, hx, rfl⟩
    change e.symm (e x) ∈ _
    rw [AddEquiv.symm_apply_apply]
    exact hx
  let f : AddSubgroup.toIntSubmodule Z →+ groupHomology.H1 X :=
    { toFun := fun z => groupHomology.H1π X ⟨e.symm z.1, hmem z⟩
      map_zero' := by
        rw [← map_zero (groupHomology.H1π X).hom]
        congr 1
        exact Subtype.ext (map_zero e.symm)
      map_add' := fun z z' => by
        rw [← map_add (groupHomology.H1π X).hom]
        congr 1
        exact Subtype.ext (map_add e.symm z.1 z'.1) }
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := CharacterDuality.H1π_surjective X y
    refine ⟨⟨e x.1, x.1, x.2, rfl⟩, ?_⟩
    change groupHomology.H1π X ⟨e.symm (e x.1), _⟩ = _
    congr 1
    exact Subtype.ext (AddEquiv.symm_apply_apply e x.1)
  have : Module.Finite ℤ (groupHomology.H1 X) := Module.Finite.of_surjective f.toIntLinearMap hf
  apply Module.finite_of_fg_torsion
  intro y
  refine ⟨⟨(Fintype.card G : ℤ), mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, ?_⟩
  let i := (TateCohomology.isoGroupHomology (-((1 : ℕ) + 1 : ℤ)) 1 rfl).app X
  let y' : (groupHomology.functor IntegralScalar.{0} G 1).obj X := y
  obtain ⟨x, hx⟩ : ∃ x, i.hom x = y' := ⟨i.inv y', CategoryTheory.Iso.inv_hom_id_apply i y'⟩
  change (Fintype.card G : ℤ) • y = 0
  rw [natCast_zsmul]
  change Fintype.card G • y' = 0
  rw [← hx, ← map_nsmul, PGroupVanishing.card_smul_eq_zero, map_zero]

end Finiteness

end Langlands.Stabilization.Elliptic.TorusShaPairing
