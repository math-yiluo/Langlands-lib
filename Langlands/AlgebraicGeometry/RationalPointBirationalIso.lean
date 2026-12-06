import Langlands.AlgebraicGeometry.HenselianBirationalSolution.BirationalZMT
import Langlands.AlgebraicGeometry.RationalPointFiniteIso
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective

/-! # Isomorphisms detected on rational points over a field of characteristic zero -/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Langlands.AlgebraicGeometry

open PointTopology

universe u

variable {K : Type u} [Field K] [IsAlgClosed K]
  {X Z : Over (Spec (CommRingCat.of K))}

/-- Let `π : Z ⟶ X` be a separated morphism locally of finite type of schemes over an
algebraically closed field `K`, where `X` is locally of finite type over `K`. If `π` is injective
on `K`-rational points, then `π` is universally injective. -/
theorem universallyInjective_of_injective_rationalPoints [LocallyOfFiniteType X.hom]
    (π : Z ⟶ X) [LocallyOfFiniteType π.left] [IsSeparated π.left]
    (hπ : Function.Injective fun p : RationalPoint K Z => p ≫ π) :
    UniversallyInjective π.left := by
  have : LocallyOfFiniteType Z.hom := by
    rw [← Over.w π]
    infer_instance
  let P := Over.mk (pullback.fst π.left π.left ≫ Z.hom)
  let a : P ⟶ Z := Over.homMk (pullback.fst π.left π.left) rfl
  let b : P ⟶ Z := Over.homMk (pullback.snd π.left π.left) (by
    change pullback.snd π.left π.left ≫ Z.hom = pullback.fst π.left π.left ≫ Z.hom
    simp only [← Over.w π, ← Category.assoc, pullback.condition])
  have : LocallyOfFiniteType P.hom := by
    change LocallyOfFiniteType (pullback.fst π.left π.left ≫ Z.hom)
    infer_instance
  have : JacobsonSpace P.left := LocallyOfFiniteType.jacobsonSpace P.hom
  have hclosed : IsClosed (Set.range (pullback.diagonal π.left)) :=
    (pullback.diagonal π.left).isClosedEmbedding.isClosed_range
  have hpoints : closedPoints P.left ⊆ Set.range (pullback.diagonal π.left) := by
    intro z hz
    obtain ⟨p, hp⟩ := ClosedRationalPoints.exists_rationalPoint_of_isClosed (X := P) z hz
    have hab : p ≫ a = p ≫ b := by
      apply hπ
      change (p ≫ a) ≫ π = (p ≫ b) ≫ π
      rw [Category.assoc, Category.assoc]
      congr 1
      apply Over.OverMorphism.ext
      exact pullback.condition
    have hlift : (p ≫ a).left ≫ pullback.diagonal π.left = p.left := by
      apply pullback.hom_ext
      · simp [a]
      · rw [Category.assoc, pullback.diagonal_snd, hab]
        rfl
    refine ⟨(p ≫ a).left (IsLocalRing.closedPoint K), ?_⟩
    exact (congrArg (fun f : Spec (CommRingCat.of K) ⟶ P.left =>
      f (IsLocalRing.closedPoint K)) hlift).trans hp
  apply (UniversallyInjective.iff_diagonal π.left).2
  refine ⟨fun z => ?_⟩
  have hall : (Set.univ : Set P.left) ⊆ Set.range (pullback.diagonal π.left) := by
    rw [← closure_closedPoints]
    exact closure_minimal hpoints hclosed
  exact hall (Set.mem_univ z)

/-- Let `π : Z ⟶ X` be a separated finite-type morphism of integral schemes over an
algebraically closed field `K` of characteristic zero, where `X` is locally of finite type over
`K` and has normal stalks. If `π` is bijective on `K`-rational points, then `π` is an
isomorphism. -/
theorem isIso_of_bijective_rationalPoints_of_isIntegral [CharZero K]
    [LocallyOfFiniteType X.hom] [IsIntegral X.left] [IsIntegral Z.left]
    (π : Z ⟶ X) [LocallyOfFiniteType π.left] [IsSeparated π.left] [QuasiCompact π.left]
    (hX : HasNormalStalks X.left)
    (hπ : Function.Bijective fun p : RationalPoint K Z => p ≫ π) :
    IsIso π.left := by
  have hradicial : UniversallyInjective π.left :=
    universallyInjective_of_injective_rationalPoints π hπ.injective
  have : LocallyQuasiFinite π.left :=
    locallyQuasiFinite_of_injective_rationalPoints π hπ.injective
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have hpoints : closedPoints X.left ⊆ Set.range π.left := by
    intro x hx
    obtain ⟨p, hp⟩ := ClosedRationalPoints.exists_rationalPoint_of_isClosed x hx
    obtain ⟨q, rfl⟩ := hπ.surjective p
    exact ⟨q.left (IsLocalRing.closedPoint K), hp⟩
  have : IsDominant π.left := by
    rw [isDominant_iff, denseRange_iff_closure_range, ← Set.univ_subset_iff,
      ← closure_closedPoints]
    exact closure_mono hpoints
  let η := genericPoint Z.left
  let m := (π.left.residueFieldMap η).hom
  have hres : UniversallyInjective π.left ↔
      Function.Injective π.left ∧ ∀ x, (π.left.residueFieldMap x).hom.IsPurelyInseparable :=
    (tfae_universallyInjective π.left).out 1 3
  have hm : m.IsPurelyInseparable := (hres.mp hradicial).2 η
  let c : K →+* X.left.residueField (π.left η) :=
    ((Scheme.ΓSpecIso _).inv ≫ X.hom.appTop ≫ X.left.Γevaluation (π.left η)).hom
  have : CharZero (X.left.residueField (π.left η)) := charZero_of_injective_ringHom c.injective
  let := m.toAlgebra
  have : IsPurelyInseparable (X.left.residueField (π.left η)) (Z.left.residueField η) := hm
  have hsurj : Function.Surjective m :=
    IsPurelyInseparable.surjective_algebraMap_of_isSeparable
      (X.left.residueField (π.left η)) (Z.left.residueField η)
  have hη : Function.Surjective (π.left.stalkMap η) := by
    let : Field (Z.left.presheaf.stalk η) := inferInstanceAs (Field Z.left.functionField)
    intro y
    obtain ⟨t, ht⟩ := hsurj (Z.left.residue η y)
    obtain ⟨s, rfl⟩ := X.left.residue_surjective (π.left η) t
    refine ⟨s, (Z.left.residue η).hom.injective ?_⟩
    simpa only [m, ← CommRingCat.comp_apply, ← Scheme.residue_residueFieldMap] using ht
  have hi := HenselianBirationalSolution.isOpenImmersion_of_surjective_genericStalkMap π.left hX hη
  apply (isIso_iff_isOpenImmersion_and_surjective π.left).2
  refine ⟨hi, ⟨fun x => ?_⟩⟩
  have hclosed : IsClosed (Set.range π.left)ᶜ := π.left.isOpenEmbedding.isOpen_range.isClosed_compl
  by_contra hx
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints ⟨x, hx⟩ hclosed.isLocallyClosed
  exact hy (hpoints hyc)

/-- For a separated finite-type morphism `π : Z ⟶ X` of integral schemes over an algebraically
closed field of characteristic zero, where `X` is locally of finite type over the field and has
normal stalks, and `π` is bijective on rational points: the isomorphism whose forward map is
`π`. -/
noncomputable def isoOfBijectiveRationalPoints [CharZero K]
    [LocallyOfFiniteType X.hom] [IsIntegral X.left] [IsIntegral Z.left]
    (π : Z ⟶ X) [LocallyOfFiniteType π.left] [IsSeparated π.left] [QuasiCompact π.left]
    (hX : HasNormalStalks X.left)
    (hπ : Function.Bijective fun p : RationalPoint K Z => p ≫ π) :
    Z.left ≅ X.left :=
  let := isIso_of_bijective_rationalPoints_of_isIntegral π hX hπ
  asIso π.left

end Langlands.AlgebraicGeometry
