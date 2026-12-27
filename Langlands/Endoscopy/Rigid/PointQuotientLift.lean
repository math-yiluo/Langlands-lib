import Langlands.Endoscopy.Rigid.ProductQuotientTorus
import Langlands.Endoscopy.Rigid.TorusPointFactorization

/-! # Homomorphisms over `K` out of the torus cut out by a lattice of characters

Let `B` be a torus over `F`, `L ⊆ X^*(B_K)` a submodule and `p : B → V` the homomorphism to the
torus with `X_*(V_K) = Hom(L, ℤ)` (module `Langlands.Endoscopy.Rigid.CharacterQuotientTorus`). A
homomorphism `m : B_K → Y_K` over `K` to a torus whose pullbacks of characters lie in `L` factors
as `p_K ≫ φ̄`; in particular this holds when `L` is the lattice of characters trivial on a set
`A ⊆ B(K)` and `m` kills `A`. Every element of `Hom(L, ℤ)` has a fixed nonzero multiple that
is a restriction of a cocharacter of `B_K`. -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- The value of the character `m ≫ ψ` at a rational point `x` of `B_K` is the value of `ψ` at
`m(x)`, for a homomorphism `m : B_K → Y_K` over `K`. -/
theorem rationalCharacterEval_comp_baseChange {B Y : CommGroupScheme (Spec (CommRingCat.of F))}
    (m : baseChanged F K B ⟶ baseChanged F K Y) (ψ : characterLattice (baseChanged F K Y))
    (x : rationalPoints (baseChanged F K B).toGrp) :
    rationalCharacterEval ((rationalCharacters.equivCharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj B)).symm (m ≫ ψ)) x =
      rationalCharacterEval ((rationalCharacters.equivCharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj Y)).symm ψ)
        (rationalPoints.map (CommGroupScheme.groupHom m) x) := by
  rw [rationalCharacterEval, rationalCharacterEval, MonoidHom.comp_apply, MonoidHom.comp_apply]
  congr 1

variable [IsSepClosure F K]

/-- **Lifting through the quotient cut out by `L`.** Let `p : B → V` have cocharacter map
`ν ↦ e(χ ↦ ⟨χ, ν⟩)` for `e : Hom(L, ℤ) ≃ X_*(V_K)`, and let `m : B_K → Y_K` be a homomorphism
over `K` to a torus with `m ≫ ψ ∈ L` for every character `ψ` of `Y_K`. Then `m = p_K ≫ φ̄` for a
homomorphism `φ̄ : V_K → Y_K`. -/
theorem exists_baseChange_lift_of_characterQuotient (B : CommGroupScheme (Spec (CommRingCat.of F)))
    (hB : IsTorus B.toGrp) (L : Submodule ℤ (characterLattice (baseChanged F K B)))
    {V : CommGroupScheme (Spec (CommRingCat.of F))} (hV : IsTorus V.toGrp) (p : B ⟶ V)
    (e : Module.Dual ℤ L ≃+ Ylat F K V)
    (hp : ∀ ν : Ylat F K B, latticeMap p ν = e (characterRestriction B L ν))
    {Y : CommGroupScheme (Spec (CommRingCat.of F))} (hY : IsTorus Y.toGrp)
    (m : baseChanged F K B ⟶ baseChanged F K Y)
    (hm : ∀ ψ : characterLattice (baseChanged F K Y), m ≫ ψ ∈ L) :
    ∃ φb : baseChanged F K V ⟶ baseChanged F K Y,
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map p ≫ φb = m := by
  have hBK : IsSplitTorus (baseChanged F K B).toGrp :=
    AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure B hB
  have hVK : IsSplitTorus (baseChanged F K V).toGrp :=
    AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure V hV
  have hYK : IsSplitTorus (baseChanged F K Y).toGrp :=
    AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure Y hY
  let mL : characterLattice (baseChanged F K Y) →ₗ[ℤ] L :=
    { toFun := fun ψ => ⟨m ≫ ψ, hm ψ⟩
      map_add' := fun a b => Subtype.ext (Preadditive.comp_add _ _ _ _ _ _)
      map_smul' := fun c a => Subtype.ext (Preadditive.comp_zsmul _ _ _) }
  obtain ⟨s, hs⟩ := exists_cocharacterMap_of_pairing hYK mL.dualMap
  let l : Ylat F K V →ₗ[ℤ] Ylat F K Y := s ∘ₗ e.symm.toIntLinearEquiv.toLinearMap
  obtain ⟨φb, hφb⟩ := hVK.exists_hom_of_cocharacterMap l
  refine ⟨φb, ?_⟩
  apply hBK.hom_ext_of_cocharacters_over_field
  intro ν
  rw [← Category.assoc, hφb]
  change s (e.symm (ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map p)) = ν ≫ m
  rw [← latticeMap_apply, hp, AddEquiv.symm_apply_apply]
  apply hYK.isPerfPair_latticePairing.bijective_right.injective
  ext ψ
  rw [LinearMap.flip_apply, LinearMap.flip_apply, hs, LinearMap.dualMap_apply,
    characterRestriction_apply]
  change latticePairing (baseChanged F K B) (m ≫ ψ) ν = latticePairing (baseChanged F K Y) ψ (ν ≫ m)
  rw [latticePairing_apply, latticePairing_apply, Category.assoc]

/-- **Lifting through the quotient by a set of points.** If `p : B → V` is the homomorphism of
`exists_pointQuotient` for a set `A ⊆ B(K)` and `m : B_K → Y_K` is a homomorphism over `K` to a
torus that kills `A`, then `m = p_K ≫ φ̄` for a homomorphism `φ̄ : V_K → Y_K`. -/
theorem exists_baseChange_lift_of_pointQuotient (B : CommGroupScheme (Spec (CommRingCat.of F)))
    (hB : IsTorus B.toGrp) (A : Set (affinePoints B.toGrp (CommAlgCat.of F K)))
    {V : CommGroupScheme (Spec (CommRingCat.of F))} (hV : IsTorus V.toGrp) (p : B ⟶ V)
    (e : Module.Dual ℤ (pointAnnihilator B A) ≃+ Ylat F K V)
    (hp : ∀ ν : Ylat F K B, latticeMap p ν = e (characterRestriction B (pointAnnihilator B A) ν))
    {Y : CommGroupScheme (Spec (CommRingCat.of F))} (hY : IsTorus Y.toGrp)
    (m : baseChanged F K B ⟶ baseChanged F K Y)
    (hm : ∀ a ∈ A, rationalPoints.map (CommGroupScheme.groupHom m)
      ((basePointsEquiv F K B).symm a) = 1) :
    ∃ φb : baseChanged F K V ⟶ baseChanged F K Y,
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map p ≫ φb = m := by
  refine exists_baseChange_lift_of_characterQuotient B hB (pointAnnihilator B A) hV p e hp hY m
    (fun ψ => ?_)
  rw [mem_pointAnnihilator]
  intro a ha
  rw [rationalCharacterEval_comp_baseChange, hm a ha, map_one]

/-- **Restrictions of cocharacters have finite index.** For a torus `B` and a submodule
`L ⊆ X^*(B_K)` there is `k ≠ 0` such that `k • f` is the restriction `χ ↦ ⟨χ, ν⟩` of a cocharacter
`ν` of `B_K`, for every `f ∈ Hom(L, ℤ)`. -/
theorem exists_characterRestriction_eq_zsmul (B : CommGroupScheme (Spec (CommRingCat.of F)))
    (hB : IsTorus B.toGrp) (L : Submodule ℤ (characterLattice (baseChanged F K B))) :
    ∃ k : ℤ, k ≠ 0 ∧ ∀ f : Module.Dual ℤ L, ∃ ν : Ylat F K B, characterRestriction B L ν = k • f := by
  have hBK : IsSplitTorus (baseChanged F K B).toGrp :=
    AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure B hB
  obtain ⟨_, _⟩ := TorusSurjectionIsogenySection.characterLattice_free_finite hBK
  obtain ⟨_, _⟩ := characterSubmodule_free_finite hBK L
  obtain ⟨k, hk, r, hr⟩ :=
    TorusSurjectionIsogenySection.exists_leftInverse_zsmul_of_injective L.subtype
      L.injective_subtype
  refine ⟨k, hk, fun f => ?_⟩
  obtain ⟨s, hs⟩ := exists_cocharacterMap_of_pairing hBK
    ((LinearMap.lsmul ℤ (Module.Dual ℤ (characterLattice (baseChanged F K B))) 1).comp
      (r.dualMap.comp (LinearMap.id : Module.Dual ℤ L →ₗ[ℤ] Module.Dual ℤ L)))
  refine ⟨s f, ?_⟩
  ext χ
  rw [characterRestriction_apply, hs]
  change (1 : ℤ) • f (r χ) = (k • f) χ
  rw [one_smul, LinearMap.smul_apply]
  have := hr χ
  rw [Submodule.subtype_apply] at this
  rw [this, map_zsmul]

end Langlands.Endoscopy.Rigid
