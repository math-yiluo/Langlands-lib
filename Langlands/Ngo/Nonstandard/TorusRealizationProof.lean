import Langlands.Ngo.Nonstandard.TorusMultipleProof

/-! # Descent of the two integral multiples to morphisms of field tori -/

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

universe u

section Descent

variable {F : Type u} [Field F] {T U : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "Ω" => SeparableClosure F
local notation "BC" => CommGroupScheme.baseChange (algebraBaseMap F Ω)

/-- Fullness of the absolute character functor realizes an integral intertwiner
as pullback by a field homomorphism in the opposite direction. -/
private theorem exists_torusHom (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)
    (L : geometricCharacters U →ₗ[ℤ] geometricCharacters T)
    (hL : ∀ (σ : Ω ≃ₐ[F] Ω) χ, L (characterLattice.galoisRepresentation F Ω U σ χ) =
      characterLattice.galoisRepresentation F Ω T σ (L χ)) :
    ∃ f : T ⟶ U, ∀ χ : geometricCharacters U, (BC).map f ≫ χ = L χ := by
  let T' : MultiplicativeTypeGroup F := ⟨T, hT.isMultiplicativeType⟩
  let U' : MultiplicativeTypeGroup F := ⟨U, hU.isMultiplicativeType⟩
  let X := MultiplicativeTypeGroup.characterFunctor F
  let a : X.obj (op U') ⟶ X.obj (op T') :=
    FGDiscreteGaloisModule.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ L hL)
  refine ⟨(X.preimage a).unop.hom, fun χ => ?_⟩
  exact congrArg (fun b => FGDiscreteGaloisModule.hom b χ) (X.map_preimage a)

/-- The rational equivariance square also holds for any integral lift of a multiple. -/
private theorem exists_representative (A B : BasedDatum)
    (e : A.X ≃ₗ[ℤ] geometricCharacters T) (d : B.X ≃ₗ[ℤ] geometricCharacters U)
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp) (φ : B.XQ ≃ₗ[ℚ] A.XQ)
    (hsq : ∀ σ x, (latticeAction e σ).baseChange ℚ (φ x) =
      φ ((latticeAction d σ).baseChange ℚ x))
    (n : ℕ) (l : B.X →ₗ[ℤ] A.X) (hl : ∀ y, ratMap A.X (l y) = n • φ (ratMap B.X y)) :
    ∃ f : T ⟶ U, RepresentsMultiple e d φ n f := by
  have equiv (σ : Ω ≃ₐ[F] Ω) (y : B.X) : l (latticeAction d σ y) = latticeAction e σ (l y) := by
    apply characterRatMap_injective A
    rw [hl]
    change n • φ ((latticeAction d σ).baseChange ℚ (ratMap B.X y)) =
      (latticeAction e σ).baseChange ℚ (ratMap A.X (l y))
    rw [hl, map_nsmul, hsq]
  let L := e.toLinearMap.comp (l.comp d.symm.toLinearMap)
  have hL (σ : Ω ≃ₐ[F] Ω) (χ : geometricCharacters U) :
      L (characterLattice.galoisRepresentation F Ω U σ χ) =
        characterLattice.galoisRepresentation F Ω T σ (L χ) := by
    obtain ⟨y, rfl⟩ := d.surjective χ
    change e (l (latticeAction d σ y)) =
      characterLattice.galoisRepresentation F Ω T σ (e (l (d.symm (d y))))
    rw [equiv, LinearEquiv.symm_apply_apply]
    exact e.apply_symm_apply _
  obtain ⟨f, hf⟩ := exists_torusHom hT hU L hL
  refine ⟨f, fun y => ?_⟩
  rw [characterLattice.pullback_apply, hf]
  change ratMap A.X (e.symm (e (l (d.symm (d y))))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hl]

/-- Representatives of a rational map and its inverse, with common multiplier `n`,
compose to the `n²`-power homomorphism. -/
private theorem comp_representatives (A B : BasedDatum)
    (e : A.X ≃ₗ[ℤ] geometricCharacters T) (d : B.X ≃ₗ[ℤ] geometricCharacters U)
    (hT : IsTorus T.toGrp) (φ : B.XQ ≃ₗ[ℚ] A.XQ) (n : ℕ) (f : T ⟶ U) (g : U ⟶ T)
    (hf : RepresentsMultiple e d φ n f) (hg : RepresentsMultiple d e φ.symm n g) :
    f ≫ g = (n ^ 2 : ℕ) • 𝟙 T := by
  apply torusHom_ext hT hT
  intro χ
  obtain ⟨x, rfl⟩ := e.surjective χ
  simp only [RepresentsMultiple, characterLattice.pullback_apply] at hf hg
  have hx := hf (d.symm ((BC).map g ≫ e x))
  rw [LinearEquiv.apply_symm_apply, hg, map_nsmul, LinearEquiv.apply_symm_apply] at hx
  apply e.symm.injective
  apply characterRatMap_injective A
  rw [Functor.map_comp, Category.assoc, hx, Functor.map_nsmul, (BC).map_id,
    Preadditive.nsmul_comp, Category.id_comp, map_nsmul, LinearEquiv.symm_apply_apply,
    map_nsmul, pow_two, mul_smul]

end Descent

/-- At a good prime, the paired rational pullbacks admit a common prime-to-`p`
multiple realized in both directions over the field. -/
theorem torusRealization {A B : BasedDatum} (ψ : Isogeny A B) (p : ℕ)
    {F : Type u} [Field F] {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (e : A.X ≃ₗ[ℤ] geometricCharacters T) (d : B.X ≃ₗ[ℤ] geometricCharacters U) :
    TorusRealizationStatement ψ p e d := by
  intro hT hU hp hc
  obtain ⟨n, l, r, hn, hl, hr⟩ := denominator ψ p hp
  obtain ⟨f, hf⟩ := exists_representative A B e d hT hU ψ.pull hc n l hl
  have rev (σ) (x : A.XQ) : (latticeAction d σ).baseChange ℚ (ψ.pull.symm x) =
      ψ.pull.symm ((latticeAction e σ).baseChange ℚ x) := by
    apply ψ.pull.injective
    rw [← hc σ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  obtain ⟨g, hg⟩ := exists_representative B A d e hU hT ψ.pull.symm rev n r hr
  exact ⟨n, f, g, hp.1.coprime_iff_not_dvd.mpr hn, hf, hg,
    comp_representatives A B e d hT ψ.pull n f g hf hg,
    comp_representatives B A d e hU ψ.pull.symm n g f hg hf⟩

end Langlands.Ngo.Nonstandard
