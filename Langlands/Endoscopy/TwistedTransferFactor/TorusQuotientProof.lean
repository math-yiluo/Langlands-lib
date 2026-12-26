import Langlands.Endoscopy.TwistedTransferFactor.TorusQuotient
import Langlands.GroupScheme.Torus.HomKernelDiagonalizable
import Langlands.Representation.CommutatorTwistModel

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor
open Langlands.GroupScheme

universe u
variable {K : Type u} [Field K] {T U : CommGroupScheme (Spec (CommRingCat.of K))}

/-- Evaluation of all characters, written additively on the lattice side. -/
private def evaluate (hT : IsSplitTorus T.toGrp) : rationalPoints T.toGrp ≃*
    Multiplicative (characterLattice T →+ Additive Kˣ) :=
  ((characterLattice.pointCharactersEquiv T hT (Over.mk (𝟙 (Spec (CommRingCat.of K))))).trans
    (MulEquiv.monoidHomCongrRight (Units.mapEquiv
      (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toMulEquiv))).trans
    MonoidHom.toAdditiveRightMulEquiv

private theorem evaluate_map (hT : IsSplitTorus T.toGrp) (hU : IsSplitTorus U.toGrp)
    (ξ : T ⟶ U) (t : rationalPoints T.toGrp) (χ : characterLattice U) :
    (evaluate hU (rationalPoints.map (CommGroupScheme.groupHom ξ) t)).toAdd χ =
      (evaluate hT t).toAdd (ξ ≫ χ) := by
  let e := Units.mapEquiv (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toMulEquiv
  exact congrArg (fun z => Additive.ofMul (e z))
    (characterLattice.pointCharacters_comp_hom (CommGroupScheme.groupHom ξ) _ t χ)

private theorem evaluate_ext (hT : IsSplitTorus T.toGrp) {t s : rationalPoints T.toGrp}
    (h : ∀ χ, (evaluate hT t).toAdd χ = (evaluate hT s).toAdd χ) : t = s := by
  apply (evaluate hT).injective
  exact congrArg Multiplicative.ofAdd (AddMonoidHom.ext h)

variable [IsAlgClosed K]

/-- Extend a character of the image of an additive map to the whole codomain. -/
private theorem factor_extend {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (d : A →+ B) (l : A →+ Additive Kˣ) (hl : ∀ x, d x = 0 → l x = 0) :
    ∃ m : B →+ Additive Kˣ, ∀ x, m (d x) = l x := by
  let := CommutatorTwistModel.divisibleBy_additive_units (E := K)
  have eq {x y : A} (h : d x = d y) : l x = l y := by
    rw [← sub_eq_zero, ← map_sub]
    exact hl _ (by rw [map_sub, h, sub_self])
  choose p hp using (fun z : d.range => (show ∃ x, d x = z.val from z.property))
  let m : d.range →+ Additive Kˣ := {
    toFun z := l (p z)
    map_zero' := by apply hl; exact hp 0
    map_add' z w := by
      rw [← map_add]
      apply eq
      rw [map_add, hp, hp, hp]
      rfl }
  obtain ⟨M, hM⟩ := (Module.Baer.of_divisible (Additive Kˣ)).extension_property_addMonoidHom
    d.range.subtype Subtype.val_injective m
  refine ⟨M, fun x => ?_⟩
  let z : d.range := ⟨d x, x, rfl⟩
  exact (DFunLike.congr_fun hM z).trans (eq (hp z))

private theorem quotient_onto (hT : IsSplitTorus T.toGrp) (hU : IsSplitTorus U.toGrp)
    {f : characterLattice U →+ characterLattice T} (hf : Function.Injective f)
    (ξ : T ⟶ U) (hξ : ∀ χ, ξ ≫ χ = f χ) :
    Function.Surjective (rationalPoints.map (CommGroupScheme.groupHom ξ)) := by
  intro u
  obtain ⟨m, hm⟩ := factor_extend f (evaluate hU u).toAdd fun χ hχ => by
    rw [hf (hχ.trans (map_zero f).symm), map_zero]
  refine ⟨(evaluate hT).symm (.ofAdd m), evaluate_ext hU fun χ => ?_⟩
  rw [evaluate_map hT hU, hξ, MulEquiv.apply_symm_apply]
  exact hm χ

private theorem quotient_kernel (hT : IsSplitTorus T.toGrp) (hU : IsSplitTorus U.toGrp)
    {a : T ≅ T} {f : characterLattice U →+ characterLattice T} (hf : InvariantLatticeMap a f)
    (ξ : T ⟶ U) (hξ : ∀ χ, ξ ≫ χ = f χ) (t : rationalPoints T.toGrp) :
    rationalPoints.map (CommGroupScheme.groupHom ξ) t = 1 ↔
      ∃ s, t = s * (rationalPoints.map (CommGroupScheme.groupHom a.hom) s)⁻¹ := by
  let d := AddMonoidHom.id (characterLattice T) -
    characterLattice.comapHom (CommGroupScheme.groupHom a.hom)
  have hd (χ) : d χ = χ - a.hom ≫ χ := rfl
  constructor
  · intro ht
    have hz (χ) (hχ : d χ = 0) : (evaluate hT t).toAdd χ = 0 := by
      rw [hd, sub_eq_zero] at hχ
      obtain ⟨ψ, rfl⟩ := (hf.2 χ).mpr hχ.symm
      rw [← hξ, ← evaluate_map hT hU, ht, map_one]
      rfl
    obtain ⟨m, hm⟩ := factor_extend d (evaluate hT t).toAdd hz
    let s := (evaluate hT).symm (.ofAdd m)
    refine ⟨s, evaluate_ext hT fun χ => ?_⟩
    rw [map_mul, map_inv, toAdd_mul, toAdd_inv,
      AddMonoidHom.add_apply, AddMonoidHom.neg_apply, evaluate_map hT hT]
    rw [← hm χ, hd, map_sub]
    simp only [s, MulEquiv.apply_symm_apply, toAdd_ofAdd, sub_eq_add_neg]
  · rintro ⟨s, rfl⟩
    apply evaluate_ext hU
    intro χ
    rw [evaluate_map hT hU, hξ, map_mul, map_inv, toAdd_mul,
      toAdd_inv, AddMonoidHom.add_apply, AddMonoidHom.neg_apply,
      evaluate_map hT hT, (hf.2 _).mp ⟨χ, rfl⟩, add_neg_cancel, map_one]
    rfl

omit [IsAlgClosed K] in
private theorem quotient_universal
    {a : T ≅ T} {f : characterLattice U →+ characterLattice T} (hf : InvariantLatticeMap a f)
    (ξ : T ⟶ U) (hξ : ∀ χ, ξ ≫ χ = f χ)
    (V : CommGroupScheme (Spec (CommRingCat.of K))) (hV : IsSplitTorus V.toGrp)
    (g : T ⟶ V) (hg : a.hom ≫ g = g) : ∃! j : U ⟶ V, ξ ≫ j = g := by
  choose p hp using fun χ : characterLattice V =>
    (hf.2 (g ≫ χ)).mpr (by rw [← Category.assoc, hg])
  let P : characterLattice V →+ characterLattice U :=
    { toFun := p
      map_zero' := hf.1 (by rw [hp, map_zero, Limits.comp_zero])
      map_add' := fun χ ψ => hf.1 (by rw [hp, map_add, hp, hp, Preadditive.comp_add]) }
  obtain ⟨j, hj, hu⟩ := hV.existsUnique_hom_of_characterMap P
  refine ⟨j, hV.hom_ext_of_characters (fun χ => ?_), fun k hk => hu k (fun χ => ?_)⟩
  · rw [Category.assoc, hj, hξ]
    exact hp χ
  · apply hf.1
    rw [← hξ, ← Category.assoc, hk]
    exact (hp χ).symm

/-- The torus with the invariant character lattice represents the quotient by `1 − a`. -/
theorem torusQuotient : TorusQuotientStatement.{u} := by
  intro K _ _ T U hT hU a f hf
  obtain ⟨ξ, hξ, hu⟩ := hU.existsUnique_hom_of_characterMap f
  refine ⟨ξ, ⟨hξ, ?_, quotient_universal hf ξ hξ, quotient_onto hT hU hf.1 ξ hξ,
    quotient_kernel hT hU hf ξ hξ⟩, fun j hj => hu j hj.1⟩
  apply hU.hom_ext_of_characters
  intro χ
  rw [Category.assoc, hξ]
  exact (hf.2 _).mp ⟨χ, rfl⟩

end Langlands.Endoscopy.TwistedTransferFactor
