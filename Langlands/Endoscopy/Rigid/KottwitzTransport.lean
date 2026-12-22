import Langlands.Endoscopy.Rigid.KottwitzFields

/-! # Transport of the level construction to geometric cocharacters -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.KottwitzTransport

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open ClassFieldTheory.Local LocalDuality KottwitzSplit Representation BrauerComparison
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.MonoidalCategory TensorProduct

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
    {S T : CommGroupScheme (Spec (CommRingCat.of F))}

theorem lattice_id (y : Ylat F K S) : latticeMap (𝟙 S) y = y := by
  change y ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map (𝟙 S) = _
  rw [_root_.CategoryTheory.Functor.map_id, Category.comp_id]

theorem lattice_act (f : S ⟶ T) (σ : Gal(K/F)) (y : Ylat F K S) :
    torusAction F K T σ (latticeMap f y) = latticeMap f (torusAction F K S σ y) :=
  cocharacterLattice.galoisRepresentation_postcompose F K f σ y

section Transport

variable {L : Type u} [Field L] [Algebra F L] [Algebra L K] [IsScalarTower F L K]
    [IsGalois F L] (hs : IsSplitTorus (baseChanged F L S).toGrp)
    (ht : IsSplitTorus (baseChanged F L T).toGrp)

local notation "p" => (AlgEquiv.restrictNormalHom L : Gal(K/F) →* Gal(L/F))
local notation "D" => latticeRepresentation F L S
local notation "extY" => cocharacterLattice.towerExtension F L K S
local notation "extT" => cocharacterLattice.towerExtension F L K T

include hs in
theorem coinvariants [IsGalois F K] (x : Ylat F L S) :
    Coinvariants.mk (integralAction D) x = 0 ↔
      extY x ∈ augmentationImage (K := K) (𝟙 S) := by
  let e : Ylat F L S →ₗ[ℤ] Ylat F K S := (extY).toIntLinearMap
  have hp : Function.Surjective p := AlgEquiv.restrictNormalHom_surjective K
  have he : (Coinvariants.ker (integralAction D)).map e =
      augmentationImage (K := K) (𝟙 S) := by
    unfold Coinvariants.ker augmentationImage
    rw [Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨_,⟨⟨g,z⟩,rfl⟩,rfl⟩
      obtain ⟨σ,rfl⟩ := hp g
      refine ⟨σ, extY z, ?_⟩
      change extY ((D).ρ (p σ) z - z) = _
      rw [map_sub, lattice_id, ext_act F L K S hs]
    · rintro ⟨σ,u,rfl⟩
      have hz : ∃ z : D, extY z = u :=
        (cocharacterLattice.towerExtension_bijective F L K S hs).surjective u
      obtain ⟨z,rfl⟩ := hz
      refine ⟨_, ⟨(p σ,z),rfl⟩, ?_⟩
      change extY ((D).ρ (p σ) z - z) = _
      rw [map_sub, lattice_id, ext_act F L K S hs]
  rw [Coinvariants.mk_eq_zero, ← he, Submodule.mem_map]
  exact ⟨fun hx => ⟨x,hx,rfl⟩, fun ⟨z,hz,h⟩ =>
    (cocharacterLattice.towerExtension_bijective F L K S hs).injective h ▸ hz⟩

variable [Fintype Gal(L/F)] (a : groupCohomology.cocycles₂ (unitsRepresentation F L))

include hs ht in
theorem natural_standard [IsGalois F K] (f : S ⟶ T) (x : Ylat F L S) (y : Ylat F L T)
    (h : extT y = latticeMap f (extY x)) (g : Gal(L/F)) :
    standard F L K T a y g = affinePointsTarget S.toGrp (CommGroupScheme.groupHom f)
      (CommAlgCat.of F K) (standard F L K S a x g) := by
  classical
  unfold standard Tate.normZeroCochain
  generalize (Finset.univ : Finset Gal(L/F)) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, eval_zero, eval_zero, map_one]
  | @insert t s ht' ih =>
    rw [Finset.sum_insert ht', Finset.sum_insert ht', eval_add, eval_add,
      map_mul (affinePointsTarget S.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K)), ih]
    congr 1
    have hp : Function.Surjective p := AlgEquiv.restrictNormalHom_surjective K
    obtain ⟨σ,hσ⟩ := hp (g * t)
    rw [eval_pure, eval_pure, ← hσ, ext_act F L K T ht, ext_act F L K S hs, h,
      lattice_act, cocharacterEvalHom_map]

end Transport

variable [IsGalois F K] [IsSepClosure F K] {N : OpenNormalSubgroup Gal(K/F)}
    {E : DExtension F K}

local notation "L" => galoisFixedStage F K N
local notation "Z" => {z // IsBasicCocycle E (𝟙 S.toGrp) z}
local notation "extY" => cocharacterLattice.towerExtension F L K S

variable [Fintype Gal((galoisFixedStage F K N)/F)]
    (C : FundamentalCoordinate E N (galoisFixedStage F K N))
    (hS : IsTorus S.toGrp) (hs : SplitsAt S N)

/-- View a geometric cocharacter at the fixed field of its splitting level. -/
def down (hS : IsTorus S.toGrp) (hs : SplitsAt S N) : Ylat F K S ≃+ Ylat F L S :=
  (AddEquiv.ofBijective (extY)
    (cocharacterLattice.towerExtension_bijective F L K S (KottwitzFields.split hS hs))).symm

omit [Fintype Gal(L/F)] in
theorem extend_down (y : Ylat F K S) : extY (down hS hs y) = y :=
  (down hS hs).symm_apply_apply y

/-- The representative attached to a geometric cocharacter at a splitting level. -/
def representative (C : FundamentalCoordinate E N L)
    (hS : IsTorus S.toGrp) (hs : SplitsAt S N) (y : Ylat F K S) : Z :=
  KottwitzLevel.cocycle C hS (KottwitzFields.split hS hs) (down hS hs y)

theorem norm_down (y : Ylat F K S) :
    extY ((latticeRepresentation F L S).ρ.norm (down hS hs y)) = cocharacterNorm N y := by
  rw [← KottwitzFields.norm_eq (KottwitzFields.split hS hs), extend_down]

theorem restrict (y : Ylat F K S) (x : DPoints F K) :
    (representative C hS hs y).val.val (E.incl x) =
      cocharacterEvalHom (cocharacterNorm N y) (x.val N) := by
  unfold representative
  rw [KottwitzLevel.restrict, norm_down]

theorem eq_iff [CharZero F] (y y' : Ylat F K S) :
    BasicH1.mk E _ (representative C hS hs y) = BasicH1.mk E _ (representative C hS hs y') ↔
      y - y' ∈ augmentationImage (K := K) (𝟙 S) := by
  have : IsGalois L K := IsGalois.tower_top_of_isGalois F L K
  unfold representative
  rw [KottwitzLevel.eq_iff, coinvariants (K := K) (KottwitzFields.split hS hs), map_sub, extend_down,
    extend_down]

theorem surj [CharZero F] (s : Gal(K/F) → E.carrier)
    (hs₁ : Continuous s) (hs₂ : ∀ σ, E.proj (s σ) = σ) (z : Z) (m : Ylat F K S)
    (hm : ∀ x : DPoints F K, z.val.val (E.incl x) = cocharacterEvalHom m (x.val N)) :
    ∃ y : Ylat F K S, BasicH1.mk E _ (representative C hS hs y) = BasicH1.mk E _ z := by
  have : IsGalois L K := IsGalois.tower_top_of_isGalois F L K
  obtain ⟨x,hx⟩ := KottwitzLevel.surj C hS (KottwitzFields.split hS hs) s hs₁ hs₂ z m hm
  obtain ⟨y,rfl⟩ := (down hS hs).surjective x
  exact ⟨y,hx⟩

theorem natural (hT : IsTorus T.toGrp) (ht : SplitsAt T N) (f : S ⟶ T) (y : Ylat F K S)
    (w : E.carrier) :
    (representative C hT ht (latticeMap f y)).val.val w =
      affinePointsTarget S.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K)
        ((representative C hS hs y).val.val w) := by
  have he : cocharacterNorm N (latticeMap f y) = latticeMap f (cocharacterNorm N y) := by
    simp only [cocharacterNorm, map_sum, lattice_act]
  have hf := natural_standard (KottwitzFields.split hS hs) (KottwitzFields.split hT ht) C.a f
    (down hS hs y) (down hT ht (latticeMap f y)) (by rw [extend_down, extend_down])
  change cocharacterEvalHom (cocharacterLattice.towerExtension F L K T
      ((latticeRepresentation F L T).ρ.norm (down hT ht (latticeMap f y)))) (C.t w) *
      standard F L K T C.a (down hT ht (latticeMap f y)) ((E.proj w).restrictNormal L) =
    affinePointsTarget _ _ _
      (cocharacterEvalHom (extY ((latticeRepresentation F L S).ρ.norm (down hS hs y))) (C.t w) *
        standard F L K S C.a (down hS hs y) ((E.proj w).restrictNormal L))
  rw [norm_down, norm_down, he, cocharacterEvalHom_map, hf, map_mul]

end Langlands.Endoscopy.Rigid.KottwitzTransport
