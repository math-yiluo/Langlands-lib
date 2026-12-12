import Langlands.GroupScheme.Examples.HermitianMatrixRingCongruence

/-! # Integral point images for Hermitian matrix models -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme.HermitianMatrix

open SU3Root IntegralModel

section Coefficients

variable {A B : Type u} [CommRing A] [CommRing B]
  {n : Type} [Fintype n] [DecidableEq n] {c : RingInvolution A} {d : RingInvolution B}
  {H : Form c n} {J : Form d n} (f : A →+* B)
  (hf : ∀ a, f (c.bar a) = d.bar (f a))
  (hJ : (H.gram : Matrix n n A).map f = J.gram)

/-- An isometry descends along an injective coefficient map if its matrix and inverse
have entries in the image. -/
theorem mem_range_coefficientMap_iff (hinj : Function.Injective f)
    (g : specialUnitarySubgroup J) :
    g ∈ (coefficientMap f hf hJ).range ↔
      (∀ i j, g.1.val i j ∈ Set.range f) ∧ (∀ i j, g.1.inv i j ∈ Set.range f) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun i j => ⟨x.1.val i j, rfl⟩, fun i j => ⟨x.1.inv i j, rfl⟩⟩
  · rintro ⟨hval, hinv⟩
    choose entries hM using hval
    choose inverseEntries hN using hinv
    let M : Matrix n n A := Matrix.of entries
    let N : Matrix n n A := Matrix.of inverseEntries
    let m : Matrix n n A →+* Matrix n n B := f.mapMatrix
    have hm : Function.Injective m := by
      intro X Y h
      exact Matrix.ext fun i j => hinj (congrArg (fun Z : Matrix n n B => Z i j) h)
    have hv : m M = g.1.val := Matrix.ext hM
    have hi : m N = g.1.inv := Matrix.ext hN
    let x : Matrix.GeneralLinearGroup n A :=
      ⟨M, N, hm (by rw [map_mul, hv, hi, g.1.val_inv, map_one]),
        hm (by rw [map_mul, hi, hv, g.1.inv_val, map_one])⟩
    have hx : Matrix.GeneralLinearGroup.map f x = g.1 := Units.ext hv
    refine ⟨⟨x, ?_, ?_⟩, Subtype.ext hx⟩
    · apply hm
      change m (adjoint c M * H.gram.val * M) = m H.gram.val
      simp only [map_mul]
      rw [show m (adjoint c M) = adjoint d (m M) from (adjoint_map f hf M).symm,
        show m H.gram.val = J.gram.val from hJ, hv]
      exact g.2.1
    · apply Units.ext
      apply hinj
      calc
        f (Matrix.GeneralLinearGroup.det x).val =
            (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map f x)).val :=
          congrArg Units.val (Matrix.GeneralLinearGroup.map_det f x).symm
        _ = f (1 : A) := by rw [hx, g.2.2]; simp

end Coefficients

namespace RingModel

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [Module.Finite R S] [Module.Projective R S]
  {n : Type} [Fintype n] [DecidableEq n]
  {c : S ≃ₐ[R] S} (hc : Function.Involutive c) (H : Form (coefficientInvolution hc) n)

variable (K : Type u) [Field K] [IsDomain R] [Algebra R K] [IsFractionRing R K]
  [IsNoetherianRing R] [Nonempty n]

local notation "G" => groupScheme hc H
local notation "L" => S ⊗[R] K
local notation "F" => algebraMap S L

/-- The smooth model with its actual generic fibre. -/
def integralModel (h₂ : IsUnit (2 : R)) :
    IntegralModel R K ((baseChange (Spec.algebraMap R K)).obj G) where
  group := G
  affine := by
    let : IsAffine (G).X.left := by
      change IsAffine (Spec _)
      infer_instance
    exact isAffineHom_of_isAffine _
  flat :=
    haveI : Smooth (G).X.hom := smooth_groupScheme hc H h₂
    inferInstance
  finiteType :=
    haveI : Smooth (G).X.hom := smooth_groupScheme hc H h₂
    inferInstance
  genericIso := Iso.refl _

theorem integralModel_isSmooth (h₂ : IsUnit (2 : R)) :
    (integralModel hc H K h₂).IsSmooth :=
  smooth_groupScheme hc H h₂

variable (h₂ : IsUnit (2 : R))

local notation "model" => integralModel hc H K h₂
local notation "e" => baseChangeMatrixEquiv hc H K

omit [Module.Finite R S] [IsDomain R] [IsNoetherianRing R] in
private theorem coefficientMap_injective_base :
    Function.Injective (algebraMap S (S ⊗[R] K)) := by
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := S)
    (Algebra.linearMap R K) (IsFractionRing.injective R K)
  intro x y heq
  apply (Algebra.TensorProduct.rid R S S).symm.injective
  apply h
  change x ⊗ₜ[R] (1 : K) = y ⊗ₜ[R] (1 : K) at heq
  simpa only [Algebra.TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul,
    Algebra.linearMap_apply, map_one] using heq

private theorem integralPointMap_matrix (x : (model).integralSections) :
    e ((model).integralPointMap x) =
      coefficientMap F (fun _ => rfl) rfl (integralMatrixEquiv hc H x) := by
  apply Subtype.ext
  apply Units.ext
  change ((e (baseChangeSectionHom (Spec.algebraMap R K) G x)).1 : Matrix n n L) = _
  exact baseChangeMatrixEquiv_sectionHom hc H K x

/-- The integral subgroup in generic matrix coordinates consists of isometries whose
entries and inverse entries belong to the image of the coefficient algebra. -/
theorem mem_map_integralPoints_iff
    (g : specialUnitarySubgroup (tensorForm hc H (CommAlgCat.of R K))) :
    g ∈ (model).integralPoints.map (e).toMonoidHom ↔
      (∀ i j, g.1.val i j ∈ Set.range F) ∧ (∀ i j, g.1.inv i j ∈ Set.range F) := by
  rw [← mem_range_coefficientMap_iff (H := H) F (fun _ => rfl) rfl
    (coefficientMap_injective_base (R := R) (S := S) K)]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨integralMatrixEquiv hc H x, (integralPointMap_matrix hc H K h₂ x).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := (integralMatrixEquiv hc H).surjective y
    exact ⟨(model).integralPointMap x, ⟨x, rfl⟩, integralPointMap_matrix hc H K h₂ x⟩

variable [IsLocalRing R]

/-- The principal congruence subgroup in generic matrix coordinates is the subgroup
whose entries and inverse entries are congruent to the identity modulo the image
of the extended maximal ideal power. -/
theorem mem_map_congruenceSubgroupAt_iff (k : ℕ+)
    (g : specialUnitarySubgroup (tensorForm hc H (CommAlgCat.of R K))) :
    g ∈ ((model).congruenceSubgroupAt k).map (e).toMonoidHom ↔
      let I := ((IsLocalRing.maximalIdeal R) ^ (k : ℕ)).map (algebraMap R S)
      (∀ i j, g.1.val i j - (1 : Matrix n n L) i j ∈ F '' (I : Set S)) ∧
      (∀ i j, g.1.inv i j - (1 : Matrix n n L) i j ∈ F '' (I : Set S)) := by
  let I : Ideal R := IsLocalRing.maximalIdeal R ^ (k : ℕ)
  let J := I.map (algebraMap R S)
  have hred (x : (model).integralSections) :
      (model).reductionAt k x = 1 ↔
        ∀ i j, (integralMatrixEquiv hc H x).1.val i j - (1 : Matrix n n S) i j ∈ J := by
    have h := baseChangeSectionHom_quotient_eq_iff hc H I x 1
    change (baseChangeSectionHom (Spec.algebraMap R (R ⧸ I)) G) x = 1 ↔ _
    simpa only [map_one, Subgroup.coe_one, Units.val_one] using h
  have hone (i j : n) : F ((1 : Matrix n n S) i j) = (1 : Matrix n n L) i j :=
    congrArg (fun A : Matrix n n L => A i j) (map_one (F).mapMatrix)
  have hentry (x : (model).integralSections) (i j : n) :
      (e ((model).integralPointMap x)).1.val i j - (1 : Matrix n n L) i j =
        F ((integralMatrixEquiv hc H x).1.val i j - (1 : Matrix n n S) i j) := by
    rw [integralPointMap_matrix hc H K h₂]
    change F ((integralMatrixEquiv hc H x).1.val i j) - (1 : Matrix n n L) i j = _
    rw [map_sub, hone]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx' : (model).reductionAt k x⁻¹ = 1 := by rw [map_inv, hx, inv_one]
    refine ⟨fun i j => ⟨_, (hred x).mp hx i j, (hentry x i j).symm⟩, ?_⟩
    intro i j
    refine ⟨_, (hred x⁻¹).mp hx' i j, ?_⟩
    rw [← hentry, map_inv, map_inv]
    rfl
  · rintro ⟨hv, hi⟩
    have hrange (z : L) (i j : n)
        (hz : z - (1 : Matrix n n L) i j ∈ F '' (J : Set S)) : z ∈ Set.range F := by
      obtain ⟨w, _, hw⟩ := hz
      refine ⟨w + (1 : Matrix n n S) i j, ?_⟩
      rw [map_add, hw, hone, sub_add_cancel]
    obtain ⟨_, ⟨x, rfl⟩, rfl⟩ :=
      (mem_map_integralPoints_iff hc H K h₂ g).mpr
        ⟨fun i j => hrange _ i j (hv i j), fun i j => hrange _ i j (hi i j)⟩
    refine ⟨(model).integralPointMap x, ⟨x, (hred x).mpr ?_, rfl⟩, rfl⟩
    intro i j
    obtain ⟨w, hw, heq⟩ := hv i j
    have he : w = (integralMatrixEquiv hc H x).1.val i j - (1 : Matrix n n S) i j :=
      coefficientMap_injective_base (R := R) (S := S) K (heq.trans (hentry x i j))
    exact he ▸ hw

end RingModel

end Langlands.GroupScheme.HermitianMatrix
