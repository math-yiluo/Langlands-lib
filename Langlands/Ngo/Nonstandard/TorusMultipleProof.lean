import Langlands.Ngo.Nonstandard.TorusRealization
import Langlands.Ngo.Nonstandard.DenominatorProof
import Langlands.GroupScheme.Torus.MultiplicativeTypeAbsoluteEquivalenceProof

/-! # Cross multiplication of representatives on field tori -/

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

universe u

variable {F : Type u} [Field F] {T U : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "BC" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- Two homomorphisms of field tori agree if they have the same pullback on all
characters over the separable closure. -/
theorem torusHom_ext (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp) {f g : T ⟶ U}
    (h : ∀ χ : geometricCharacters U, (BC).map f ≫ χ = (BC).map g ≫ χ) : f = g := by
  let T' : MultiplicativeTypeGroup F := ⟨T, hT.isMultiplicativeType⟩
  let U' : MultiplicativeTypeGroup F := ⟨U, hU.isMultiplicativeType⟩
  let X := MultiplicativeTypeGroup.characterFunctor F
  have he : ∀ {A B : FGDiscreteGaloisModule.{u,u} F} {a b : A ⟶ B},
      (∀ χ, FGDiscreteGaloisModule.hom a χ = FGDiscreteGaloisModule.hom b χ) → a = b :=
    fun H => congrArg FGDiscreteGaloisModule.ofHom
      (Representation.IntertwiningMap.ext (LinearMap.ext H))
  have eq : X.map (ObjectProperty.homMk f : T' ⟶ U').op =
      X.map (ObjectProperty.homMk g : T' ⟶ U').op := he h
  exact congrArg (fun a : op U' ⟶ op T' => a.unop.hom) (X.map_injective eq)

/-- Representatives of two multiples of the same rational pullback agree after
cross multiplication, with no restriction on the multipliers. -/
theorem torusMultiple {A B : BasedDatum} (ψ : Isogeny A B)
    {F : Type u} [Field F] {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (e : A.X ≃ₗ[ℤ] geometricCharacters T) (d : B.X ≃ₗ[ℤ] geometricCharacters U) :
    TorusMultipleStatement ψ e d := by
  intro hT hU m n f g hf hg
  apply torusHom_ext hT hU
  intro χ
  obtain ⟨y, rfl⟩ := d.surjective χ
  apply e.symm.injective
  apply characterRatMap_injective A
  simp only [RepresentsMultiple, characterLattice.pullback_apply] at hf hg
  rw [Functor.map_nsmul, Functor.map_nsmul, Preadditive.nsmul_comp, Preadditive.nsmul_comp,
    map_nsmul, map_nsmul, map_nsmul, map_nsmul, hf, hg, smul_comm]

end Langlands.Ngo.Nonstandard
