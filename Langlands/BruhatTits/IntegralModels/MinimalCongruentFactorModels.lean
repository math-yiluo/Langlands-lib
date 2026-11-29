import Langlands.BruhatTits.IntegralModels.RootFiltrationCongruence
import Langlands.BruhatTits.IntegralModels.MinimalCongruentDepthZeroCell
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadProduct
import Langlands.Geometry.Building.TorusFiltration.Lie
import Langlands.Geometry.Building.TorusFiltration.PositiveUnipotentProof

/-! # Factor models of the minimal congruent Moy–Prasad groups at constant depth

For each index of a torus/root model family (`none` for the torus, `some a` for a relative
root), smooth models at depth `r` whose integral points are the depth-`r` factor sets
`minimalCongruentFactorSet` (the image of `T(K)ᵐᶜ_r`, respectively the block
`U_{a,x,r} U_{2a,x,r}`), and whose `n`-th congruence subgroups are the factor sets at depth
`r + n`. For multipliable roots the block models are a supplied input,
`MultipliableRootBlockModelStatement`; for the other roots and for the torus they are
constructed.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal Pointwise
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.LocalGalois.Separable

namespace Langlands.BruhatTits.IntegralModels

/-- The block models of KP Proposition C.5.1 for multipliable roots, at constant depth over the
maximal unramified integers: for a relative root `a` with `2a` a relative root, every
representative `q : U → G` of the root subgroup of `a` and every `r ≥ 0`, a smooth model of
`U` with geometrically connected fibres whose integral points map onto the block
`U_{a,x,r} U_{2a,x,r}` and whose `n`-th congruence subgroup maps onto the block at
`r + n`. -/
def MultipliableRootBlockModelStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom G.X.hom]
    (C : MaximalUnramified.BuildingData F G) (x : C.Apartment) (a : relativeRoots C.i),
    2 • (a : characterLattice C.S) ∈ relativeRoots C.i →
    ∀ (U : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom U.X.hom]
      (q : U ⟶ G), (RelativeRoot.subgroup C.i a).IsRepresentedBy q →
    ∀ r : ℝ≥0, ∃ M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) U,
      M.IsSmooth ∧ M.HasGeometricallyConnectedFibres ∧
      ((M.integralPoints.map (rationalPoints.map q) : Subgroup (rationalPoints G)) :
          Set (rationalPoints G)) =
        C.apartment.filtrationBlock x (fun _ => (r : ℝ)) a ∧
      ∀ n : ℕ+, ((M.congruenceSubgroupAt n).map (rationalPoints.map q) :
          Set (rationalPoints G)) =
        C.apartment.filtrationBlock x (fun _ => ((r + ((n : ℕ) : ℝ≥0) : ℝ≥0) : ℝ)) a

/-- The analogue for the block models of multipliable roots of KP Lemma C.5.3: for `r ≤ s`,
any two smooth models of the root group of a multipliable root `a` whose integral points map
onto the blocks `U_{a,x,r} U_{2a,x,r}` and `U_{a,x,s} U_{2a,x,s}`, and any homomorphism
between them extending the identity, the kernel of the special-fibre map is smooth, connected
and unipotent. KP Lemma C.5.3 itself is stated for the single-depth models `𝒰_{a,x,r}`; the
block models are the models `𝒰_{a,x,r,r}` of KP Proposition C.5.1, obtained there by
restriction of scalars from the models `X_{r,s}` of the unitary root group, and the kernel
statement for the latter at independent depths is KP Lemma C.4.4. -/
def MultipliableRootBlockKernelStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom G.X.hom]
    (C : MaximalUnramified.BuildingData F G) (x : C.Apartment) (a : relativeRoots C.i),
    2 • (a : characterLattice C.S) ∈ relativeRoots C.i →
    ∀ (U : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom U.X.hom]
      (q : U ⟶ G), (RelativeRoot.subgroup C.i a).IsRepresentedBy q →
    ∀ (r s : ℝ≥0), r ≤ s →
    ∀ (M M' : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) U),
      M.IsSmooth → M'.IsSmooth →
      ((M.integralPoints.map (rationalPoints.map q) : Subgroup (rationalPoints G)) :
          Set (rationalPoints G)) = C.apartment.filtrationBlock x (fun _ => (r : ℝ)) a →
      ((M'.integralPoints.map (rationalPoints.map q) : Subgroup (rationalPoints G)) :
          Set (rationalPoints G)) = C.apartment.filtrationBlock x (fun _ => (s : ℝ)) a →
      ∀ φ : M'.Hom M (𝟙 U),
        Smooth (kernel φ.specialFibreMap).X.hom ∧
          ConnectedSpace (kernel φ.specialFibreMap).X.left ∧
            IsUnipotent (kernel φ.specialFibreMap)

/-- The double root inside a multipliable root block: for a relative root `a` with `2a` a
relative root, representatives `q : U → G` of the root subgroup of `a` and `q₂ : U₂ → G` of that
of `2a`, the inclusion `k : U₂ → U` over `G`, and smooth models `M` of `U` and `M₂` of `U₂`
whose integral points map onto the block `U_{a,x,r} U_{2a,x,r}` and onto `U_{2a,x,r}`, every
homomorphism `M₂ → M` extending `k` is a closed immersion. -/
def MultipliableRootBlockDoubleStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom G.X.hom]
    (C : MaximalUnramified.BuildingData F G) (x : C.Apartment) (a : relativeRoots C.i),
    2 • (a : characterLattice C.S) ∈ relativeRoots C.i →
    ∀ (U : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom U.X.hom]
      (q : U ⟶ G), (RelativeRoot.subgroup C.i a).IsRepresentedBy q →
    ∀ (U₂ : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom U₂.X.hom]
      (q₂ : U₂ ⟶ G), (RelativeRoot.subgroup C.i (2 • (a : characterLattice C.S))).IsRepresentedBy q₂ →
    ∀ (k : U₂ ⟶ U), k ≫ q = q₂ →
    ∀ (r : ℝ≥0) (M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) U)
      (M₂ : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) U₂),
      M.IsSmooth → M₂.IsSmooth →
      ((M.integralPoints.map (rationalPoints.map q) : Subgroup (rationalPoints G)) :
          Set (rationalPoints G)) = C.apartment.filtrationBlock x (fun _ => (r : ℝ)) a →
      ((M₂.integralPoints.map (rationalPoints.map q₂) : Subgroup (rationalPoints G)) :
          Set (rationalPoints G)) =
        C.apartment.filtration x (2 • (a : characterLattice C.S)) (r : ℝ) →
      ∀ φ : M₂.Hom M k, IsClosedImmersion φ.hom.hom.hom.left

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]

/-- Root block models for every relative root, given those for multipliable roots. For a
root `a` with `2a` not a root the block is `U_{a,x,r}` and the models are those of
`exists_unramifiedRootModel_congruence_of_noHigherRoots`. -/
theorem exists_rootBlockModel (hmult : MultipliableRootBlockModelStatement.{u})
    (B : MaximalUnramified.BuildingData F H) (x : B.Apartment) (a : relativeRoots B.i)
    {U : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom U.X.hom]
    (q : U ⟶ H) (hq : (RelativeRoot.subgroup B.i a).IsRepresentedBy q) (r : ℝ≥0) :
    ∃ M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) U,
      M.IsSmooth ∧ M.HasGeometricallyConnectedFibres ∧
      ((M.integralPoints.map (rationalPoints.map q) : Subgroup (rationalPoints H)) :
          Set (rationalPoints H)) =
        B.apartment.filtrationBlock x (fun _ => (r : ℝ)) a ∧
      ∀ n : ℕ+, ((M.congruenceSubgroupAt n).map (rationalPoints.map q) :
          Set (rationalPoints H)) =
        B.apartment.filtrationBlock x (fun _ => ((r + ((n : ℕ) : ℝ≥0) : ℝ≥0) : ℝ)) a := by
  by_cases h2 : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i
  · exact hmult F H B x a h2 U q hq r
  · have : Smooth H.X.hom := B.isConnectedReductive.smooth
    have h2' : (2 : ℤ) • (a : characterLattice B.S) ∉ relativeRoots B.i := by
      rwa [two_zsmul, ← two_nsmul]
    have hhigh : RelativeRoot.HasNoHigherRoots B.i a :=
      B.hasOppositeFactorPairs.hasNoHigherRoots_of_two_not_mem B.i
        B.isMaximalSplitTorus.1.1 h2'
    have hblock : ∀ t : ℝ, B.apartment.filtrationBlock x (fun _ => t) a =
        (B.apartment.filtration x a t : Set (rationalPoints H)) := by
      intro t
      rw [KPApartmentData.filtrationBlock,
        B.apartment.doubleFiltration_of_not_mem x a t h2, Subgroup.coe_bot, Set.mul_singleton]
      simp
    obtain ⟨M, hM, hMc, hpts, hcong⟩ :=
      exists_unramifiedRootModel_congruence_of_noHigherRoots B x a hhigh q hq (r : ℝ)
    refine ⟨M, hM, hMc, by rw [hpts, hblock], fun n => ?_⟩
    rw [hcong n, hblock]
    push_cast
    rfl

/-- **The torus factor.** For a zero datum `E` whose torus represents the centralizer of the
maximal split torus and every `r ≥ 0`, a smooth model of the torus of `E` with geometrically
connected fibres whose integral points map onto the image of `T(K)ᵐᶜ_r` and whose `n`-th
congruence subgroup maps onto the image of `T(K)ᵐᶜ_{r+n}`. -/
theorem exists_minimalCongruentTorusFactorModel (B : MaximalUnramified.BuildingData F H)
    (hT : IsTorus B.centralizer.Z) (E : UnramifiedZeroDatum F H)
    (hrep : (torusCentralizer B.i).IsRepresentedBy E.i) (r : ℝ≥0) :
    ∃ M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) E.T.toGrp,
      M.IsSmooth ∧ M.HasGeometricallyConnectedFibres ∧
      M.integralPoints.map (rationalPoints.map E.i) =
        B.torusImageWith (B.minimalCongruentTorusFiltration hT) r ∧
      ∀ n : ℕ+, (M.congruenceSubgroupAt n).map (rationalPoints.map E.i) =
        B.torusImageWith (B.minimalCongruentTorusFiltration hT) (r + ((n : ℕ) : ℝ≥0)) := by
  let e : E.T.toGrp ≅ B.centralizer.Z :=
    hrep.isoOfIsRepresentedBy B.centralizer.isRepresentedBy
  have he : e.hom ≫ B.centralizer.j = E.i :=
    SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp
      hrep B.centralizer.isRepresentedBy
  have hinv : e.inv ≫ E.i = B.centralizer.j := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hmap : ∀ S : Subgroup (rationalPoints B.centralizer.Z),
      (S.map (rationalPoints.map e.inv)).map (rationalPoints.map E.i) =
        S.map (rationalPoints.map B.centralizer.j) := by
    intro S
    rw [Subgroup.map_map]
    congr 1
    apply MonoidHom.ext
    intro z
    simpa only [MonoidHom.comp_apply, rationalPoints.map_apply, Grp.comp_hom_hom,
      Category.assoc] using congrArg (fun f : B.centralizer.Z ⟶ H => z ≫ f.hom.hom) hinv
  let Z := B.centralizerTorus hT
  let M₀ := minimalCongruentModel F Z hT r
  refine ⟨M₀.val.retarget e.symm, M₀.property.1, M₀.property.2.1, ?_, fun n => ?_⟩
  · rw [IntegralModel.retarget_integralPoints, M₀.property.2.2]
    exact hmap _
  · rw [IntegralModel.retarget_congruenceSubgroupAt,
      congruenceSubgroupAt_eq_minimalCongruentPoints F Z hT r n M₀.property.1 M₀.property.2.2]
    exact hmap _

/-- At positive depth there is a smooth model of the torus of `E` with unipotent special fibre
whose integral points map onto the image of `T(K)ᵐᶜ_r`. -/
theorem exists_minimalCongruentTorusFactorModel_unipotent
    (B : MaximalUnramified.BuildingData F H)
    (hT : IsTorus B.centralizer.Z) (E : UnramifiedZeroDatum F H)
    (hrep : (torusCentralizer B.i).IsRepresentedBy E.i) {r : ℝ≥0} (hr : 0 < r) :
    ∃ M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) E.T.toGrp,
      M.IsSmooth ∧ IsUnipotent M.specialFibre ∧
      M.integralPoints.map (rationalPoints.map E.i) =
        B.torusImageWith (B.minimalCongruentTorusFiltration hT) r := by
  let e : E.T.toGrp ≅ B.centralizer.Z :=
    hrep.isoOfIsRepresentedBy B.centralizer.isRepresentedBy
  have he : e.hom ≫ B.centralizer.j = E.i :=
    SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp
      hrep B.centralizer.isRepresentedBy
  have hinv : e.inv ≫ E.i = B.centralizer.j := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  let Z := B.centralizerTorus hT
  let M₀ := minimalCongruentModel F Z hT r
  refine ⟨M₀.val.retarget e.symm, M₀.property.1,
    minimalCongruentPositiveUnipotent F Z hT r M₀.val hr M₀.property.1 M₀.property.2.2, ?_⟩
  rw [IntegralModel.retarget_integralPoints, M₀.property.2.2, Subgroup.map_map]
  congr 1
  apply MonoidHom.ext
  intro z
  have h := congrArg (fun f : B.centralizer.Z ⟶ H => z ≫ f.hom.hom) hinv
  simp only [Grp.comp_hom_hom] at h
  simp only [MonoidHom.comp_apply, rationalPoints.map_apply, Category.assoc, Iso.symm_hom]
  exact h

end Langlands.BruhatTits.IntegralModels
