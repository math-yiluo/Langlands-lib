import Langlands.GroupScheme.Reductive.RootDatum
import Langlands.GroupScheme.Rational.RelativeWeylCharacterAction
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-! # Weyl group elements of a root datum of a torus are realized by normalizing points -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

variable {k : Type u} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] {J : Type*}

/-- Precomposition by an endomorphism of `T` on characters is transpose to postcomposition on
cocharacters. -/
theorem latticePairing_comp_left (f : T ⟶ T) (χ : characterLattice T)
    (ν : cocharacterLattice T) :
    latticePairing T (f ≫ χ) ν = latticePairing T χ (ν ≫ f) := by
  rw [latticePairing_apply, latticePairing_apply, Category.assoc]

/-- If an automorphism `θ` of `T` acts on characters, by `χ ↦ θ⁻¹ ≫ χ`, as the reflection of a
root datum `P` with pairing `latticePairing T`, then it acts on cocharacters, by `ν ↦ ν ≫ θ`, as
the corresponding coreflection. -/
theorem comp_hom_eq_coreflection_of_characterAut
    {P : RootDatum J (characterLattice T) (cocharacterLattice T)}
    (hpair : P.toLinearMap = latticePairing T) {θ : T ≅ T} {α : J}
    (hθ : characterAut θ = P.reflection α) (ν : cocharacterLattice T) :
    ν ≫ θ.hom = P.coreflection α ν := by
  have hχ : ∀ χ : characterLattice T, θ.hom ≫ χ = P.reflection α χ := by
    intro χ
    have h := congrArg (fun e : characterLattice T ≃ₗ[ℤ] characterLattice T => e (θ.hom ≫ χ)) hθ
    simp only [characterAut_apply, Iso.inv_hom_id_assoc] at h
    rw [← RootPairing.reflection_same P α (θ.hom ≫ χ), ← h]
  apply (LinearMap.IsPerfPair.bijective_right P.toLinearMap).injective
  apply LinearMap.ext
  intro χ
  rw [LinearMap.flip_apply, LinearMap.flip_apply]
  have h1 := LinearMap.congr_fun
    (LinearMap.congr_fun (P.reflection_dualMap_eq_coreflection α) ν) χ
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply,
    LinearEquiv.coe_coe, LinearEquiv.dualMap_apply] at h1
  rw [← h1, hpair, ← hχ, latticePairing_comp_left]

/-- Every element `g` of the Weyl group of a root datum `P` of `i : T ⟶ G` is realized by a
point `n` of `G` normalizing `i` through an automorphism `θ` of `T` whose action
`ν ↦ ν ≫ θ` on cocharacters is the coweight map of `g`. -/
theorem IsRootDatumOf.exists_isNormalizingPoint_comp_eq_coweightEquiv {i : T.toGrp ⟶ G}
    {P : RootDatum J (characterLattice T) (cocharacterLattice T)} (hP : IsRootDatumOf i P)
    {g : RootPairing.Aut P} (hg : g ∈ P.weylGroup) :
    ∃ (n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X) (θ : T ≅ T),
      IsNormalizingPoint i n θ ∧ ∀ ν : cocharacterLattice T, ν ≫ θ.hom = g.coweightEquiv ν := by
  induction hg using RootPairing.weylGroup.induction with
  | mem α =>
    obtain ⟨n, θ, hn, hθ⟩ := hP.2.2 α
    refine ⟨n, θ, hn, fun ν => ?_⟩
    rw [RootPairing.Equiv.reflection_coweightEquiv]
    exact comp_hom_eq_coreflection_of_characterAut hP.1 hθ ν
  | one =>
    refine ⟨1, Iso.refl T, IsNormalizingPoint.one, fun ν => ?_⟩
    rw [Iso.refl_hom, Category.comp_id]
    rfl
  | mul x y _ _ hx hy =>
    obtain ⟨n, θ, hn, hθ⟩ := hx
    obtain ⟨m, φ, hm, hφ⟩ := hy
    refine ⟨m * n, θ ≪≫ φ, hm.mul hn, fun ν => ?_⟩
    rw [RootPairing.Equiv.mul_eq_comp, RootPairing.Equiv.coweightEquiv_comp_toLin,
      LinearEquiv.trans_apply, ← hθ, ← hφ, Iso.trans_hom, Category.assoc]

/-- On a split torus, an automorphism acting trivially on cocharacters is the identity, given a
root datum `P` of `T` with pairing `latticePairing T`. -/
theorem eq_refl_of_comp_hom_eq {P : RootDatum J (characterLattice T) (cocharacterLattice T)}
    (hpair : P.toLinearMap = latticePairing T) (hT : IsSplitTorus T.toGrp) {θ : T ≅ T}
    (hθ : ∀ ν : cocharacterLattice T, ν ≫ θ.hom = ν) : θ = Iso.refl T := by
  rw [← hT.characterAut_eq_one_iff]
  apply LinearEquiv.ext
  intro χ
  rw [characterAut_apply]
  change θ.inv ≫ χ = χ
  apply (LinearMap.IsPerfPair.bijective_left P.toLinearMap).injective
  apply LinearMap.ext
  intro ν
  have hν : ν ≫ θ.inv = ν := by
    have h := hθ (ν ≫ θ.inv)
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    exact h.symm
  rw [hpair, latticePairing_comp_left, hν]

end Langlands.GroupScheme
