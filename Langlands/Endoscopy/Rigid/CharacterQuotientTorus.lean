import Langlands.GroupScheme.Torus.GaloisCocharacterRealizationProof
import Langlands.GroupScheme.Derived.TorusIntersectionTorsion
import Langlands.GroupScheme.Absolute.CocharacterAveraging
import Langlands.GroupScheme.Torus.LatticeGaloisContinuityProof
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof
import Langlands.Endoscopy.Rigid.TorusLevelEvaluation
import Langlands.Geometry.Building.KPApartmentGaloisTransport
import Langlands.Endoscopy.Rigid.TorusTateNakayama.LevelHoms

/-! # The quotient of a torus cut out by a Galois-stable lattice of characters

Let `B` be a torus over `F` and `K` a separable closure of `F`. A Galois-stable submodule
`L ⊆ X^*(B_K)` determines a torus `V` over `F` with `X_*(V_K) = Hom(L, ℤ)` and a homomorphism
`p : B → V` whose map on cocharacters restricts the pairing to `L`; every character of `V_K`
pulls back into `L`. Consequently `p` kills every `K`-point of `B` on which all characters in `L`
are trivial. In particular, taking `L` to be the lattice of characters trivial on a Galois-stable
set `A ⊆ B(K)` gives a map `p` sending every point of `A` to `1`. -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- The Galois action on a Galois-stable submodule `L ⊆ X^*(B_K)`. -/
def characterSubrepresentation (B : CommGroupScheme (Spec (CommRingCat.of F)))
    (L : Submodule ℤ (characterLattice (baseChanged F K B)))
    (hL : ∀ (σ : K ≃ₐ[F] K), ∀ χ ∈ L, characterLattice.galoisRepresentation F K B σ χ ∈ L) :
    Representation ℤ (K ≃ₐ[F] K) L where
  toFun σ := (characterLattice.galoisRepresentation F K B σ).restrict (hL σ)
  map_one' := LinearMap.ext fun χ => Subtype.ext (by
    rw [LinearMap.coe_restrict_apply, map_one]
    rfl)
  map_mul' σ τ := LinearMap.ext fun χ => Subtype.ext (by
    rw [LinearMap.coe_restrict_apply, map_mul]
    rfl)

theorem characterSubrepresentation_apply (B : CommGroupScheme (Spec (CommRingCat.of F)))
    (L : Submodule ℤ (characterLattice (baseChanged F K B)))
    (hL : ∀ (σ : K ≃ₐ[F] K), ∀ χ ∈ L, characterLattice.galoisRepresentation F K B σ χ ∈ L)
    (σ : K ≃ₐ[F] K) (χ : L) :
    (characterSubrepresentation B L hL σ χ : characterLattice (baseChanged F K B)) =
      characterLattice.galoisRepresentation F K B σ χ :=
  rfl

/-- The restriction to `L` of the pairing with a cocharacter of `B_K`. -/
def characterRestriction (B : CommGroupScheme (Spec (CommRingCat.of F)))
    (L : Submodule ℤ (characterLattice (baseChanged F K B))) :
    Ylat F K B →ₗ[ℤ] Module.Dual ℤ L :=
  L.subtype.dualMap ∘ₗ (latticePairing (baseChanged F K B)).flip

theorem characterRestriction_apply (B : CommGroupScheme (Spec (CommRingCat.of F)))
    (L : Submodule ℤ (characterLattice (baseChanged F K B))) (ν : Ylat F K B) (χ : L) :
    characterRestriction B L ν χ = latticePairing (baseChanged F K B) χ ν :=
  rfl

/-- Restriction to `L` is Galois equivariant for the dual action on `Hom(L, ℤ)`. -/
theorem characterRestriction_galois (B : CommGroupScheme (Spec (CommRingCat.of F)))
    (L : Submodule ℤ (characterLattice (baseChanged F K B)))
    (hL : ∀ (σ : K ≃ₐ[F] K), ∀ χ ∈ L, characterLattice.galoisRepresentation F K B σ χ ∈ L)
    (σ : K ≃ₐ[F] K) (ν : Ylat F K B) :
    characterRestriction B L (LocalDuality.torusAction F K B σ ν) =
      (characterSubrepresentation B L hL).dual σ (characterRestriction B L ν) := by
  ext χ
  rw [characterRestriction_apply, Representation.dual_apply, Module.Dual.transpose_apply,
    LinearMap.comp_apply, characterRestriction_apply, characterSubrepresentation_apply]
  exact latticePairing_galoisRepresentation_right F K B σ χ ν

section Quotient

variable [IsSepClosure F K]

omit [IsSepClosure F K] in
/-- A submodule of the character lattice of a split torus is free of finite rank. -/
theorem characterSubmodule_free_finite {B : CommGroupScheme (Spec (CommRingCat.of F))}
    (hB : IsSplitTorus (baseChanged F K B).toGrp)
    (L : Submodule ℤ (characterLattice (baseChanged F K B))) :
    Module.Free ℤ L ∧ Module.Finite ℤ L := by
  obtain ⟨_, _⟩ := TorusSurjectionIsogenySection.characterLattice_free_finite hB
  have : Module.Finite ℤ L := Module.Finite.of_injective L.subtype L.injective_subtype
  exact ⟨Module.free_of_finite_type_torsion_free', this⟩

omit [IsSepClosure F K] in
theorem characterSubrepresentation_isOpen_ker [Algebra.IsAlgebraic F K]
    (B : CommGroupScheme (Spec (CommRingCat.of F)))
    (hB : IsSplitTorus (baseChanged F K B).toGrp)
    (L : Submodule ℤ (characterLattice (baseChanged F K B)))
    (hL : ∀ (σ : K ≃ₐ[F] K), ∀ χ ∈ L, characterLattice.galoisRepresentation F K B σ χ ∈ L) :
    IsOpen ((characterSubrepresentation B L hL).dual.asGroupHom.ker : Set (K ≃ₐ[F] K)) := by
  obtain ⟨E, hE, hfix⟩ := torusLatticeGaloisContinuity F K B hB
  refine Subgroup.isOpen_mono ?_ E.fixingSubgroup_isOpen
  intro σ hσ
  have hσ' : σ⁻¹ ∈ E.fixingSubgroup := E.fixingSubgroup.inv_mem hσ
  have h1 := (hfix σ⁻¹ ((E.mem_fixingSubgroup_iff _).mp hσ')).1
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  change (characterSubrepresentation B L hL).dual σ = 1
  ext f χ
  rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply]
  congr 1
  apply Subtype.ext
  rw [characterSubrepresentation_apply, h1]
  rfl

/-- **The torus cut out by a Galois-stable lattice of characters.** For a torus `B` over `F` and
a Galois-stable submodule `L ⊆ X^*(B_K)` there are a torus `V` over `F`, a Galois-equivariant
identification `e : Hom(L, ℤ) ≃ X_*(V_K)` and a homomorphism `p : B → V` whose map on cocharacters
sends `ν` to `e(χ ↦ ⟨χ, ν⟩)`. -/
theorem exists_characterQuotient (B : CommGroupScheme (Spec (CommRingCat.of F)))
    (hB : IsTorus B.toGrp) (L : Submodule ℤ (characterLattice (baseChanged F K B)))
    (hL : ∀ (σ : K ≃ₐ[F] K), ∀ χ ∈ L, characterLattice.galoisRepresentation F K B σ χ ∈ L) :
    ∃ (V : CommGroupScheme (Spec (CommRingCat.of F))) (p : B ⟶ V)
      (e : Module.Dual ℤ L ≃+ Ylat F K V), IsTorus V.toGrp ∧
      (∀ (σ : K ≃ₐ[F] K) (f : Module.Dual ℤ L),
        e ((characterSubrepresentation B L hL).dual σ f) =
          LocalDuality.torusAction F K V σ (e f)) ∧
      ∀ ν : Ylat F K B, latticeMap p ν = e (characterRestriction B L ν) := by
  have hBK : IsSplitTorus (baseChanged F K B).toGrp :=
    AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure B hB
  obtain ⟨_, _⟩ := characterSubmodule_free_finite hBK L
  have : Module.Projective ℤ L := Module.Projective.of_free
  have : Module.Free ℤ (Module.Dual ℤ L) := Module.dual_free
  have : Module.Finite ℤ (Module.Dual ℤ L) := Module.dual_finite
  obtain ⟨V, -, e, hV, he, -⟩ := torusGaloisCocharacterRealization F K (Module.Dual ℤ L)
    (characterSubrepresentation B L hL).dual
    (characterSubrepresentation_isOpen_ker B hBK L hL) B hB 0 (fun _ _ => by simp)
  let l : Ylat F K B →ₗ[ℤ] Ylat F K V :=
    e.toIntLinearEquiv.toLinearMap ∘ₗ characterRestriction B L
  have hl (σ : K ≃ₐ[F] K) (ν : Ylat F K B) :
      l (LocalDuality.torusAction F K B σ ν) = LocalDuality.torusAction F K V σ (l ν) := by
    change e (characterRestriction B L _) = _
    rw [characterRestriction_galois B L hL, he]
    rfl
  obtain ⟨p, hp⟩ := exists_hom_of_latticeMap hB hV l hl
  exact ⟨V, p, e, hV, he, fun ν => LinearMap.congr_fun hp ν⟩

/-- Every character of `V_K` pulls back into `L`. -/
theorem characterQuotient_pullback_mem (B : CommGroupScheme (Spec (CommRingCat.of F)))
    (hB : IsTorus B.toGrp) (L : Submodule ℤ (characterLattice (baseChanged F K B)))
    {V : CommGroupScheme (Spec (CommRingCat.of F))} (p : B ⟶ V)
    (e : Module.Dual ℤ L ≃+ Ylat F K V)
    (hp : ∀ ν : Ylat F K B, latticeMap p ν = e (characterRestriction B L ν))
    (ψ : characterLattice (baseChanged F K V)) :
    (CommGroupScheme.baseChange (algebraBaseMap F K)).map p ≫ ψ ∈ L := by
  have hBK : IsSplitTorus (baseChanged F K B).toGrp :=
    AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure B hB
  obtain ⟨_, _⟩ := characterSubmodule_free_finite hBK L
  let φ : Module.Dual ℤ (Module.Dual ℤ L) :=
    (latticePairing (baseChanged F K V) ψ) ∘ₗ e.toIntLinearEquiv.toLinearMap
  obtain ⟨χ, hχ⟩ := (Module.evalEquiv ℤ L).surjective φ
  suffices h : (CommGroupScheme.baseChange (algebraBaseMap F K)).map p ≫ ψ = χ by
    rw [h]
    exact χ.2
  apply hBK.isPerfPair_latticePairing.bijective_left.injective
  ext ν
  have h2 := LinearMap.congr_fun hχ (characterRestriction B L ν)
  rw [Module.evalEquiv_apply, Module.Dual.eval_apply, characterRestriction_apply] at h2
  rw [h2]
  change latticePairing (baseChanged F K B)
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map p ≫ ψ) ν =
    latticePairing (baseChanged F K V) ψ (e (characterRestriction B L ν))
  rw [← hp, latticeMap_apply, latticePairing_apply, latticePairing_apply, Category.assoc]

/-- The homomorphism `p : B → V` kills every `K`-point of `B` on which all characters in `L` are
trivial. -/
theorem characterQuotient_apply_eq_one (B : CommGroupScheme (Spec (CommRingCat.of F)))
    (hB : IsTorus B.toGrp) (L : Submodule ℤ (characterLattice (baseChanged F K B)))
    {V : CommGroupScheme (Spec (CommRingCat.of F))} (hV : IsTorus V.toGrp) (p : B ⟶ V)
    (e : Module.Dual ℤ L ≃+ Ylat F K V)
    (hp : ∀ ν : Ylat F K B, latticeMap p ν = e (characterRestriction B L ν))
    (a : affinePoints B.toGrp (CommAlgCat.of F K))
    (ha : ∀ χ ∈ L, rationalCharacterEval ((rationalCharacters.equivCharacterLattice _).symm χ)
      ((basePointsEquiv F K B).symm a) = 1) :
    affinePointsTarget B.toGrp (CommGroupScheme.groupHom p) (CommAlgCat.of F K) a = 1 := by
  have hVK : IsSplitTorus (baseChanged F K V).toGrp :=
    AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure V hV
  obtain ⟨x, rfl⟩ := (basePointsEquiv F K B).surjective a
  change affinePointsTarget B.toGrp (CommGroupScheme.groupHom p) (CommAlgCat.of F K)
    (GaloisPointComparison.baseChangeCoeffEquiv F K B.toGrp x) = 1
  rw [← GaloisPointComparison.baseChangeCoeffEquiv_map]
  rw [MulEquiv.map_eq_one_iff]
  apply hVK.eq_one_of_characterEval_eq_one
  intro ψ
  have h := ha _ (characterQuotient_pullback_mem B hB L p e hp ψ)
  rw [MulEquiv.symm_apply_apply] at h
  have hinj : Function.Injective
      (Units.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom.toMonoidHom) :=
    Units.map_injective (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.injective
  apply hinj
  rw [map_one, ← h]
  rw [rationalCharacterEval, MonoidHom.comp_apply]
  congr 1

end Quotient

section PointAnnihilator

/-- The characters of `B_K` that are trivial on a set `A` of `K`-points of `B`. The base change
`B_K` is spelled out as `(CommGroupScheme.baseChange (algebraBaseMap F K)).obj B`, the form in which
`characterLattice.galoisRepresentation` is stated, so that membership of a Galois translate unfolds
to a term of the same shape. -/
def pointAnnihilator (B : CommGroupScheme (Spec (CommRingCat.of F)))
    (A : Set (affinePoints B.toGrp (CommAlgCat.of F K))) :
    Submodule ℤ (characterLattice (baseChanged F K B)) :=
  AddSubgroup.toIntSubmodule
    { carrier := {χ | ∀ a ∈ A, rationalCharacterEval ((rationalCharacters.equivCharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj B)).symm χ)
        ((basePointsEquiv F K B).symm a) = 1}
      add_mem' := fun {χ ψ} hχ hψ a ha => by
        change rationalCharacterEval ((rationalCharacters.equivCharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj B)).symm (χ + ψ))
          _ = 1
        rw [AddEquiv.map_add, rationalCharacterEval_add, hχ a ha, hψ a ha, one_mul]
      zero_mem' := fun a _ => by
        change rationalCharacterEval ((rationalCharacters.equivCharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj B)).symm 0) _ = 1
        rw [AddEquiv.map_zero]
        exact rationalCharacterEval_zero _
      neg_mem' := fun {χ} hχ a ha => by
        have h := rationalCharacterEval_add ((rationalCharacters.equivCharacterLattice
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj B)).symm (-χ))
          ((rationalCharacters.equivCharacterLattice
            ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj B)).symm χ) ((basePointsEquiv F K B).symm a)
        rw [← AddEquiv.map_add, neg_add_cancel, AddEquiv.map_zero, rationalCharacterEval_zero, hχ a ha,
          mul_one] at h
        exact h.symm }

theorem mem_pointAnnihilator (B : CommGroupScheme (Spec (CommRingCat.of F)))
    (A : Set (affinePoints B.toGrp (CommAlgCat.of F K)))
    (χ : characterLattice (baseChanged F K B)) :
    χ ∈ pointAnnihilator B A ↔ ∀ a ∈ A,
      rationalCharacterEval ((rationalCharacters.equivCharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj B)).symm χ)
        ((basePointsEquiv F K B).symm a) = 1 :=
  Iff.rfl

/-- A `K`-point `a`, read as a rational point of `B_K`, is the Galois conjugate by `σ` of the point
`σ⁻¹ • a`. -/
theorem symm_apply_eq_rationalConjugate (B : CommGroupScheme (Spec (CommRingCat.of F)))
    (σ : K ≃ₐ[F] K) (a : affinePoints B.toGrp (CommAlgCat.of F K)) :
    (basePointsEquiv F K B).symm a =
      GaloisPointComparison.rationalConjugate F K B.toGrp σ
        ((basePointsEquiv F K B).symm (σ⁻¹ • a)) := by
  apply (basePointsEquiv F K B).injective
  change _ = GaloisPointComparison.baseChangeCoeffEquiv F K B.toGrp
    (GaloisPointComparison.rationalConjugate F K B.toGrp σ
      ((basePointsEquiv F K B).symm (σ⁻¹ • a)))
  rw [GaloisPointComparison.baseChangeCoeffEquiv_rationalConjugate, MulEquiv.apply_symm_apply]
  change a = σ • (basePointsEquiv F K B) ((basePointsEquiv F K B).symm (σ⁻¹ • a))
  rw [MulEquiv.apply_symm_apply, smul_inv_smul]

/-- A character trivial at the point `σ⁻¹ • a` has its `σ`-translate trivial at `a`. -/
theorem rationalCharacterEval_galoisRepresentation_eq_one (B : CommGroupScheme (Spec (CommRingCat.of F)))
    (σ : K ≃ₐ[F] K) (χ : characterLattice (baseChanged F K B))
    (a : affinePoints B.toGrp (CommAlgCat.of F K))
    (h1 : rationalCharacterEval ((rationalCharacters.equivCharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj B)).symm χ)
        ((basePointsEquiv F K B).symm (σ⁻¹ • a)) = 1) :
    rationalCharacterEval ((rationalCharacters.equivCharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj B)).symm
        (characterLattice.galoisRepresentation F K B σ χ)) ((basePointsEquiv F K B).symm a) = 1 := by
  have h := GaloisPointComparison.rationalCharacterEval_galois F K B σ χ
    ((basePointsEquiv F K B).symm (σ⁻¹ • a))
  rw [← symm_apply_eq_rationalConjugate B σ a, h1, map_one] at h
  exact h

/-- If `A` is Galois-stable, so is the lattice of characters trivial on `A`. -/
theorem pointAnnihilator_galois (B : CommGroupScheme (Spec (CommRingCat.of F)))
    (A : Set (affinePoints B.toGrp (CommAlgCat.of F K)))
    (hA : ∀ (σ : K ≃ₐ[F] K), ∀ a ∈ A, σ • a ∈ A) (σ : K ≃ₐ[F] K) :
    ∀ χ ∈ pointAnnihilator B A,
      characterLattice.galoisRepresentation F K B σ χ ∈ pointAnnihilator B A := fun χ hχ =>
  (mem_pointAnnihilator B A _).2 fun a ha =>
    rationalCharacterEval_galoisRepresentation_eq_one B σ χ a
      ((mem_pointAnnihilator B A χ).1 hχ _ (hA σ⁻¹ a ha))

variable [IsSepClosure F K]

/-- **The quotient of a torus by a Galois-stable set of points.** For a torus `B` over `F` and a
Galois-stable set `A ⊆ B(K)`, the torus `V` cut out by the lattice `L` of characters trivial on `A`
comes with `p : B → V` killing `A`, and `X_*(V_K) = Hom(L, ℤ)` Galois-equivariantly, with `p` acting
on cocharacters by restriction of the pairing to `L`. -/
theorem exists_pointQuotient (B : CommGroupScheme (Spec (CommRingCat.of F)))
    (hB : IsTorus B.toGrp) (A : Set (affinePoints B.toGrp (CommAlgCat.of F K)))
    (hA : ∀ (σ : K ≃ₐ[F] K), ∀ a ∈ A, σ • a ∈ A) :
    ∃ (V : CommGroupScheme (Spec (CommRingCat.of F))) (p : B ⟶ V)
      (e : Module.Dual ℤ (pointAnnihilator B A) ≃+ Ylat F K V), IsTorus V.toGrp ∧
      (∀ (σ : K ≃ₐ[F] K) (f : Module.Dual ℤ (pointAnnihilator B A)),
        e ((characterSubrepresentation B (pointAnnihilator B A)
            (pointAnnihilator_galois B A hA)).dual σ f) =
          LocalDuality.torusAction F K V σ (e f)) ∧
      (∀ ν : Ylat F K B, latticeMap p ν = e (characterRestriction B (pointAnnihilator B A) ν)) ∧
      ∀ a ∈ A, affinePointsTarget B.toGrp (CommGroupScheme.groupHom p) (CommAlgCat.of F K) a = 1 := by
  obtain ⟨V, p, e, hV, he, hp⟩ :=
    exists_characterQuotient B hB (pointAnnihilator B A) (pointAnnihilator_galois B A hA)
  exact ⟨V, p, e, hV, he, hp, fun a ha =>
    characterQuotient_apply_eq_one B hB _ hV p e hp a fun χ hχ => hχ a ha⟩

end PointAnnihilator

end Langlands.Endoscopy.Rigid
