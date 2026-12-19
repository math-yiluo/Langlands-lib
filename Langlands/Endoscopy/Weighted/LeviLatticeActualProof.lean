import Langlands.Endoscopy.Weighted.LeviLatticeActual
import Langlands.GroupScheme.Dynamic.RingLieProof
import Langlands.GroupScheme.Dynamic.PositiveWeightParabolicDistinction
import Langlands.GroupScheme.Lie.SubgroupTangent
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.Rational.GenericLieWeights
import Langlands.GroupScheme.Torus.WeightBaseChange
import Langlands.GroupScheme.Torus.RelativeAdjointWeightBaseChange

/-! # Proof of the good position of the Lie lattice for a cocharacter -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

universe u

namespace LeviLatticeActual

open GroupScheme

set_option backward.isDefEq.respectTransparency false

section Ring

variable {k : Type u} [CommRing k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom]

/-- Composing the power maps `t ↦ t⁻¹` and `t ↦ tᵐ` of `𝔾_m` gives `t ↦ t⁻ᵐ`. -/
theorem powerHom_neg_one_comp (m : ℤ) :
    Gm.powerHom (Spec (CommRingCat.of k)) (-1) ≫ Gm.powerHom (Spec (CommRingCat.of k)) m =
      Gm.powerHom (Spec (CommRingCat.of k)) (-m) := by
  simp only [Gm.powerHom_apply, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, smul_smul, mul_neg_one]

/-- The weight-`m` space of the opposite cocharacter is the weight-`(-m)` space of the
cocharacter, over any commutative ring. -/
theorem weightSpace_opposite (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (m : ℤ) :
    weightSpace (Dynamic.oppositeCocharacter ν) (Gm.powerHom (Spec (CommRingCat.of k)) m) =
      weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) (-m)) := by
  apply le_antisymm
  · have h := weightSpace_le_comp (Gm.powerHom (Spec (CommRingCat.of k)) (-1))
      (Dynamic.oppositeCocharacter ν) (Gm.powerHom (Spec (CommRingCat.of k)) m)
    have hν : CommGroupScheme.groupHom (Gm.powerHom (Spec (CommRingCat.of k)) (-1)) ≫
        Dynamic.oppositeCocharacter ν = ν :=
      Dynamic.oppositeCocharacter_oppositeCocharacter ν
    rw [hν, powerHom_neg_one_comp] at h
    exact h
  · have h := weightSpace_le_comp (Gm.powerHom (Spec (CommRingCat.of k)) (-1)) ν
      (Gm.powerHom (Spec (CommRingCat.of k)) (-m))
    rw [powerHom_neg_one_comp, neg_neg] at h
    exact h

variable (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)

/-- The sum of the weight spaces of the positive weights of a cocharacter. -/
abbrev positiveWeights :=
  ⨆ n : ℕ, weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) ((n : ℤ) + 1))

/-- The sum of the weight spaces of the negative weights of a cocharacter. -/
abbrev negativeWeights :=
  ⨆ n : ℕ, weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) (-((n : ℤ) + 1)))

variable [LocallyOfFiniteType G.X.hom]

/-- Every weight coefficient lies in the weight space of its exponent. -/
theorem weightCoeffs_mem' (X : Additive (lieKernel G k)) (m : PUnit.{u + 1} → ℤ) :
    DynamicRingLie.weightCoeffs k G ν X m ∈
      weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) (m PUnit.unit)) := by
  have hm : (fun _ : PUnit.{u + 1} => m PUnit.unit) = m := funext fun x => by cases x; rfl
  have h := DynamicRingLie.weightCoeffs_mem k G ν X (m PUnit.unit)
  rw [hm] at h
  exact h

omit [LocallyOfFiniteType G.X.hom] in
/-- Every weight space lies in the sum of the zero, positive and negative parts. -/
theorem weightSpace_le_sup (n : ℤ) :
    weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) n) ≤
      weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) 0) ⊔
        (positiveWeights ν ⊔ negativeWeights ν) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -((j : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    exact le_sup_of_le_right (le_sup_of_le_right (le_iSup
      (fun j : ℕ => weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) (-((j : ℤ) + 1)))) j))
  · exact le_sup_left
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = (j : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    exact le_sup_of_le_right (le_sup_of_le_left (le_iSup
      (fun j : ℕ => weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) ((j : ℤ) + 1))) j))

/-- Every Lie vector is the sum of a weight-zero vector, a sum of positive weight vectors and
a sum of negative weight vectors. -/
theorem mem_sup (X : Additive (lieKernel G k)) :
    X ∈ weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) 0) ⊔
      (positiveWeights ν ⊔ negativeWeights ν) := by
  rw [← DynamicRingLie.weightCoeffs_sum k G ν X]
  change ∑ m ∈ (DynamicRingLie.weightCoeffs k G ν X).support,
    DynamicRingLie.weightCoeffs k G ν X m ∈ _
  exact Submodule.sum_mem _ fun m _ => weightSpace_le_sup ν _ (weightCoeffs_mem' ν X m)

/-- A sum of positive weight vectors has no coefficient of nonpositive weight. -/
theorem weightCoeffs_eq_zero_of_mem_positive {X : Additive (lieKernel G k)}
    (hX : X ∈ positiveWeights ν) {n : ℤ} (hn : n ≤ 0) :
    DynamicRingLie.weightCoeffs k G ν X (fun _ => n) = 0 :=
  (DynamicRingLie.mem_iSup_weightSpace_iff k G ν (fun j : ℕ => (j : ℤ) + 1) X).1 hX n
    (by rintro ⟨j, hj⟩; dsimp only at hj; omega)

/-- A sum of negative weight vectors has no coefficient of nonnegative weight. -/
theorem weightCoeffs_eq_zero_of_mem_negative {X : Additive (lieKernel G k)}
    (hX : X ∈ negativeWeights ν) {n : ℤ} (hn : 0 ≤ n) :
    DynamicRingLie.weightCoeffs k G ν X (fun _ => n) = 0 :=
  (DynamicRingLie.mem_iSup_weightSpace_iff k G ν (fun j : ℕ => -((j : ℤ) + 1)) X).1 hX n
    (by rintro ⟨j, hj⟩; dsimp only at hj; omega)

/-- A Lie vector all of whose weight coefficients vanish is zero. -/
theorem eq_zero_of_weightCoeffs (X : Additive (lieKernel G k))
    (h : ∀ n : ℤ, DynamicRingLie.weightCoeffs k G ν X (fun _ => n) = 0) : X = 0 := by
  have h0 : DynamicRingLie.weightCoeffs k G ν X = 0 := by
    ext m
    have hm : (fun _ : PUnit.{u + 1} => m PUnit.unit) = m := funext fun x => by cases x; rfl
    have hx := h (m PUnit.unit)
    rw [hm] at hx
    rw [hx, Finsupp.zero_apply]
  rw [← DynamicRingLie.weightCoeffs_sum k G ν X, h0, Finsupp.sum_zero_index]

/-- The positive and negative parts meet in zero. -/
theorem disjoint_positive_negative : Disjoint (positiveWeights ν) (negativeWeights ν) := by
  rw [Submodule.disjoint_def]
  intro X hp hn
  apply eq_zero_of_weightCoeffs ν X
  intro n
  rcases le_or_gt n 0 with h | h
  · exact weightCoeffs_eq_zero_of_mem_positive ν hp h
  · exact weightCoeffs_eq_zero_of_mem_negative ν hn h.le

/-- The weight-zero space meets the sum of the positive and negative parts in zero. -/
theorem disjoint_zero_sup :
    Disjoint (weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) 0))
      (positiveWeights ν ⊔ negativeWeights ν) := by
  rw [Submodule.disjoint_def]
  intro X h0 hs
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 hs
  have h1 := DynamicRingLie.weightCoeffs_apply_of_mem k G ν (b + c) 0 0 h0
  split_ifs at h1 with hcond
  swap
  · exact absurd rfl hcond
  rw [← h1, show DynamicRingLie.weightCoeffs k G ν (b + c) =
      DynamicRingLie.weightCoeffs k G ν b + DynamicRingLie.weightCoeffs k G ν c from
        LinearMap.map_add _ b c, Finsupp.add_apply,
    weightCoeffs_eq_zero_of_mem_positive ν hb le_rfl,
    weightCoeffs_eq_zero_of_mem_negative ν hc le_rfl, add_zero]

/-- The weight-zero space is complementary to the sum of the positive and negative parts. -/
theorem isCompl_zero_sup :
    IsCompl (weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) 0))
      (positiveWeights ν ⊔ negativeWeights ν) :=
  ⟨disjoint_zero_sup ν, codisjoint_iff.2 (eq_top_iff.2 fun X _ => mem_sup ν X)⟩

end Ring

section BaseChange

/-- Over an arbitrary ring map `k → K`, coefficient extension followed by the pullback
comparison sends a weight vector to a weight vector of the base change, for the base-changed
character. -/
theorem weightSpace_baseChange_mem {k K : Type u} [CommRing k] [CommRing K] [Algebra k K]
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ H)
    (α : characterLattice T) {x : Additive (lieKernel H k)} (hx : x ∈ weightSpace i α) :
    haveI : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj H).X.hom :=
      MorphismProperty.pullback_snd H.X.hom (algebraBaseMap k K) inferInstance
    (Lie.kernelBaseChangeLinearEquiv k K H K).symm
        (lieKernelMapLinear H (Algebra.ofId k K) x) ∈
      weightSpace ((GroupScheme.baseChange (algebraBaseMap k K)).map i)
        (characterLattice.baseChange (algebraBaseMap k K) T α) := by
  have : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj H).X.hom :=
    MorphismProperty.pullback_snd H.X.hom (algebraBaseMap k K) inferInstance
  rw [mem_weightSpace]
  intro A _ _ t
  let : Algebra k A := ((algebraMap K A).comp (algebraMap k K)).toAlgebra
  let : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq' rfl
  have hnat : ∀ y : Additive (lieKernel H k),
      Lie.kernelBaseChangeLinearEquiv k K H A
          (lieKernelMapLinear _ (Algebra.ofId K A)
            ((Lie.kernelBaseChangeLinearEquiv k K H K).symm
              (lieKernelMapLinear H (Algebra.ofId k K) y))) =
        lieKernelMapLinear H (Algebra.ofId k A) y := by
    intro y
    rw [Lie.kernelBaseChangeLinearEquiv_naturality, LinearEquiv.apply_symm_apply,
      Lie.smooth_lieKernelMapLinear_base]
  apply (Lie.kernelBaseChangeLinearEquiv k K H A).injective
  rw [Lie.kernelBaseChangeLinearEquiv_adjoint, hnat, LinearEquiv.map_smul, hnat,
    Lie.characterValue_baseChange, Lie.affineBaseChangeEquiv_target]
  exact hx A (Lie.affineBaseChangeEquiv k K T.toGrp A t)

/-- The base change of the power character `t ↦ tⁿ`, read on the base change of `𝔾_m`
through its canonical identification, is again `t ↦ tⁿ`. -/
theorem commBaseChangeIso_inv_comp_baseChange_powerHom {S S' : Scheme.{u}} (b : S' ⟶ S)
    (n : ℤ) :
    (Gm.commBaseChangeIso b).inv ≫ characterLattice.baseChange b (Gm S) (Gm.powerHom S n) =
      Gm.powerHom S' n := by
  rw [Gm.powerHom_apply, Gm.powerHom_apply, map_zsmul, Preadditive.comp_zsmul,
    characterLattice.baseChange_apply, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.inv_hom_id]

end BaseChange

section Model

variable {F : Type u} [Field F] [ValuativeRel F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] (M : IntegralModel ↥𝒪[F] F G)
  (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)

/-- The Lie map of the model sends an integral weight vector of `χ` to a weight vector of the
generic cocharacter, of the same weight. -/
theorem lieMap_mem_weightSpace (n : ℤ) {X : M.LieModule}
    (hX : X ∈ weightSpace χ (Gm.powerHom (Spec (CommRingCat.of ↥𝒪[F])) n)) :
    GenericLie.equiv ↥𝒪[F] G (M.lieMap X) ∈
      weightSpace (M.genericCocharacter χ) (Gm.powerHom (Spec (CommRingCat.of F)) n) := by
  have h1 := weightSpace_baseChange_mem (K := F) χ
    (Gm.powerHom (Spec (CommRingCat.of ↥𝒪[F])) n) hX
  have h2 := weightSpace_le_comp (Gm.commBaseChangeIso (algebraBaseMap ↥𝒪[F] F)).inv
    ((GroupScheme.baseChange (algebraBaseMap ↥𝒪[F] F)).map χ) _ h1
  rw [commBaseChangeIso_inv_comp_baseChange_powerHom] at h2
  exact lieKernelHomLinear_mem_weightSpace M.genericIso.hom _ _ h2

/-- The Lie map of the model sends a sum of integral weight spaces of `χ` into the
corresponding sum of weight spaces of the generic cocharacter. -/
theorem lieMap_mem_iSup (s : ℕ → ℤ) {X : M.LieModule}
    (hX : X ∈ ⨆ j, weightSpace χ (Gm.powerHom (Spec (CommRingCat.of ↥𝒪[F])) (s j))) :
    GenericLie.equiv ↥𝒪[F] G (M.lieMap X) ∈
      ⨆ j, weightSpace (M.genericCocharacter χ) (Gm.powerHom (Spec (CommRingCat.of F)) (s j)) := by
  refine Submodule.iSup_induction _
    (motive := fun Y => GenericLie.equiv ↥𝒪[F] G (M.lieMap Y) ∈
      ⨆ j, weightSpace (M.genericCocharacter χ) (Gm.powerHom (Spec (CommRingCat.of F)) (s j)))
    hX ?_ ?_ ?_
  · intro j Y hY
    exact Submodule.mem_iSup_of_mem j (lieMap_mem_weightSpace M χ (s j) hY)
  · rw [LinearMap.map_zero, LinearEquiv.map_zero]
    exact Submodule.zero_mem _
  · intro Y Z hY hZ
    rw [LinearMap.map_add, LinearEquiv.map_add]
    exact Submodule.add_mem _ hY hZ

end Model

section Field

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- The image of the Lie algebra of `U_G(ν)` is the sum of the positive weight spaces of `ν`. -/
theorem range_unipotentHom (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom] :
    LinearMap.range (Lie.targetMapLinear (Dynamic.Affine.unipotentHom ν) F) =
      positiveWeights ν := by
  rw [← SubgroupFunctor.lie_eq_range _ F _ (Dynamic.Affine.isRepresentedBy_unipotentHom ν)]
  ext X
  exact (dynamicLie F G ν X.toMul).2.2

/-- The image of the Lie algebra of `Z_G(ν)` is the weight-zero space of `ν`. -/
theorem range_centralizerHom (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    [IsAffineHom (Dynamic.Affine.centralizerScheme ν).X.hom] :
    LinearMap.range (Lie.targetMapLinear (Dynamic.Affine.centralizerHom ν) F) =
      weightSpace ν (Gm.powerHom (Spec (CommRingCat.of F)) 0) := by
  rw [← SubgroupFunctor.lie_eq_range _ F _ (Dynamic.Affine.isRepresentedBy_centralizerHom ν)]
  ext X
  exact (dynamicLie F G ν X.toMul).1

end Field

section Statement

open scoped GroupScheme.Lie.FieldLie RationalLie

variable {F : Type u} [Field F] [ValuativeRel F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (M : IntegralModel ↥𝒪[F] F G) (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)

/-- The image `𝔩` of the Lie algebra of the Levi `Z_G(λ)` is the weight-zero space of the
generic cocharacter `λ`. -/
theorem range_cellLeviHom [IsAffineHom (M.cellLevi χ).X.hom] :
    LinearMap.range (Lie.targetMapLieHom (M.cellLeviHom χ) F).toLinearMap =
      weightSpace (M.genericCocharacter χ) (Gm.powerHom (Spec (CommRingCat.of F)) 0) := by
  have : IsAffineHom (Dynamic.Affine.centralizerScheme (M.genericCocharacter χ)).X.hom :=
    ‹IsAffineHom (M.cellLevi χ).X.hom›
  exact range_centralizerHom (M.genericCocharacter χ)

/-- The image `𝔲̄` of the Lie algebra of `U_G(λ⁻¹)` is the sum of the negative weight spaces of
the generic cocharacter `λ`. -/
theorem range_unipotentHom_opposite
    [IsAffineHom (Dynamic.Affine.unipotentScheme
      (M.genericCocharacter (Dynamic.oppositeCocharacter χ))).X.hom] :
    LinearMap.range (Lie.targetMapLinear
        (Dynamic.Affine.unipotentHom (M.genericCocharacter (Dynamic.oppositeCocharacter χ))) F) =
      negativeWeights (M.genericCocharacter χ) := by
  rw [range_unipotentHom, M.genericCocharacter_opposite]
  simp only [positiveWeights, negativeWeights, weightSpace_opposite]

variable [IsAffineHom (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X.hom]
  [IsAffineHom (Dynamic.Affine.unipotentScheme
    (M.genericCocharacter (Dynamic.oppositeCocharacter χ))).X.hom]

/-- `𝔤 = 𝔩 ⊕ (𝔲 + 𝔲̄)`. -/
theorem isCompl_ranges [IsAffineHom (M.cellLevi χ).X.hom] :
    IsCompl (LinearMap.range (Lie.targetMapLieHom (M.cellLeviHom χ) F).toLinearMap)
      (LinearMap.range (Lie.targetMapLinear
          (Dynamic.Affine.unipotentHom (M.genericCocharacter χ)) F) ⊔
        LinearMap.range (Lie.targetMapLinear
          (Dynamic.Affine.unipotentHom
            (M.genericCocharacter (Dynamic.oppositeCocharacter χ))) F)) := by
  have h := isCompl_zero_sup (M.genericCocharacter χ)
  rw [range_cellLeviHom, range_unipotentHom, range_unipotentHom_opposite]
  exact h

/-- `𝔲 ∩ 𝔲̄ = 0`. -/
theorem disjoint_ranges :
    Disjoint
      (LinearMap.range (Lie.targetMapLinear
        (Dynamic.Affine.unipotentHom (M.genericCocharacter χ)) F))
      (LinearMap.range (Lie.targetMapLinear
        (Dynamic.Affine.unipotentHom
          (M.genericCocharacter (Dynamic.oppositeCocharacter χ))) F)) := by
  rw [range_unipotentHom, range_unipotentHom_opposite]
  exact disjoint_positive_negative (M.genericCocharacter χ)

-- The addition of the statement comes from the field Lie algebra structure, while `map_add`
-- produces the addition of the underlying module; matching them unfolds long instance paths.
set_option maxHeartbeats 400000 in
/-- The Lie lattice is in good position: every `y ∈ 𝔨` is `a + b + c` with `a ∈ 𝔨 ∩ 𝔩`,
`b ∈ 𝔨 ∩ 𝔲` and `c ∈ 𝔨 ∩ 𝔲̄`. -/
theorem goodPosition [IsAffineHom (M.cellLevi χ).X.hom] :
    ∀ y ∈ RationalLie.lattice M,
      ∃ a ∈ RationalLie.lattice M,
        a ∈ LinearMap.range (Lie.targetMapLieHom (M.cellLeviHom χ) F).toLinearMap ∧
      ∃ b ∈ RationalLie.lattice M,
        b ∈ LinearMap.range (Lie.targetMapLinear
          (Dynamic.Affine.unipotentHom (M.genericCocharacter χ)) F) ∧
      ∃ c ∈ RationalLie.lattice M,
        c ∈ LinearMap.range (Lie.targetMapLinear
          (Dynamic.Affine.unipotentHom
            (M.genericCocharacter (Dynamic.oppositeCocharacter χ))) F) ∧
      y = a + b + c := by
  intro y hy
  obtain ⟨X, hX⟩ := hy
  obtain ⟨a, ha, bc, hbc, rfl⟩ := Submodule.mem_sup.1 (mem_sup χ X)
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 hbc
  have hy' : y = GenericLie.equiv ↥𝒪[F] G (M.lieMap (a + (b + c))) := by
    rw [hX, LinearEquiv.apply_symm_apply]
  refine ⟨GenericLie.equiv ↥𝒪[F] G (M.lieMap a), ?_, ?_,
    GenericLie.equiv ↥𝒪[F] G (M.lieMap b), ?_, ?_,
    GenericLie.equiv ↥𝒪[F] G (M.lieMap c), ?_, ?_, ?_⟩
  · show (GenericLie.equiv ↥𝒪[F] G).symm
      (GenericLie.equiv ↥𝒪[F] G (M.lieMap a)) ∈ M.lieLattice
    rw [LinearEquiv.symm_apply_apply]
    exact ⟨a, rfl⟩
  · rw [range_cellLeviHom]
    exact lieMap_mem_weightSpace M χ 0 ha
  · show (GenericLie.equiv ↥𝒪[F] G).symm
      (GenericLie.equiv ↥𝒪[F] G (M.lieMap b)) ∈ M.lieLattice
    rw [LinearEquiv.symm_apply_apply]
    exact ⟨b, rfl⟩
  · rw [range_unipotentHom]
    exact lieMap_mem_iSup M χ (fun j : ℕ => (j : ℤ) + 1) hb
  · show (GenericLie.equiv ↥𝒪[F] G).symm
      (GenericLie.equiv ↥𝒪[F] G (M.lieMap c)) ∈ M.lieLattice
    rw [LinearEquiv.symm_apply_apply]
    exact ⟨c, rfl⟩
  · rw [range_unipotentHom_opposite]
    exact lieMap_mem_iSup M χ (fun j : ℕ => -((j : ℤ) + 1)) hc
  · rw [hy', LinearMap.map_add, LinearMap.map_add, LinearEquiv.map_add, LinearEquiv.map_add,
      add_assoc]

end Statement

end LeviLatticeActual

open LeviLatticeActual in
theorem leviLatticeActual : LeviLatticeActualStatement.{u} := by
  intro F _ _ _ _ G _ _ hG M _ χ _ _ _
  have : Smooth G.X.hom := hG.smooth
  refine ⟨?_, isCompl_ranges M χ, disjoint_ranges M χ, goodPosition M χ⟩
  have : Mono (M.cellLeviHom χ).hom.hom := (M.isRepresentedBy_cellLeviHom χ).1
  intro x y h
  exact GroupScheme.Lie.targetMapLinear_injective (M.cellLeviHom χ) F h

end Langlands.Endoscopy.Weighted
