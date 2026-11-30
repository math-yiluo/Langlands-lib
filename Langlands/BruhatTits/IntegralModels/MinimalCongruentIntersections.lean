import Langlands.BruhatTits.IntegralModels.MinimalCongruentModelExistence
import Langlands.Geometry.Building.KPLocalMoyPrasadGroupPropertiesProof
import Langlands.Geometry.Building.MoyPrasadOrderedEmbedding
import Langlands.Geometry.Building.GenericRootFixerIntersection
import Langlands.Geometry.Building.KPLocalCentralizerFiltrationRootCompatible
import Langlands.Geometry.Building.KPSplitUnitKernel
import Langlands.GroupScheme.IntegralModel.Multiplicative
import Langlands.Geometry.Building.IntegerValuation

/-! # Intersections of `G(K)ᵐᶜ_{x,r}` with the centralizer and the root groups

The preimage of `G(K)ᵐᶜ_{x,r}` in `Z(K)` is `Z(K)ᵐᶜ_r`, and for an indivisible root `a` the
intersection of `G(K)ᵐᶜ_{x,r}` with `U_a(K)` lies in the block `U_{a,x,r} U_{2a,x,r}`. At depth
zero these are the centralizer and root intersections of the Moy–Prasad groups and the root
fixer of `x`; at positive depth they follow from the decomposition
`G(K)ᵐᶜ_{x,r} = U⁻_{x,r} · Z(K)ᵐᶜ_r · U⁺_{x,r}` and the uniqueness of factorizations in the
open cell. Points of `Z(K)` with trivial character valuations normalize `G(K)ᵐᶜ_{x,r}`. For a
root `a` whose double is not a root, the block is `U_{a,x,r}`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false

namespace Langlands.BruhatTits.IntegralModels

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z) (x : B.Apartment)

/-- **The centralizer intersection.** The preimage of `G(K)ᵐᶜ_{x,r}` in `Z(K)` is
`Z(K)ᵐᶜ_r`. -/
theorem minimalCongruentMoyPrasad_comap_centralizer (r : ℝ≥0) :
    (B.minimalCongruentMoyPrasad hT x r).comap (rationalPoints.map B.centralizer.j) =
      B.minimalCongruentTorusFiltration hT r := by
  apply le_antisymm
  · intro z hz
    change rationalPoints.map B.centralizer.j z ∈ B.minimalCongruentMoyPrasad hT x r at hz
    by_cases h0 : r = 0
    · subst h0
      rw [B.minimalCongruentMoyPrasad_zero hT x] at hz
      have h7 := (MaximalUnramified.localMoyPrasadGroupProperties F H B hT).2.2.2.2.2.2.1 x 0
      have hz' : z ∈ (B.moyPrasad hT x 0).comap (rationalPoints.map B.centralizer.j) := hz
      rw [h7] at hz'
      rw [B.minimalCongruentTorusFiltration_zero hT]
      exact hz'
    · have hr : 0 < r := pos_of_ne_zero h0
      have : Smooth H.X.hom := B.isConnectedReductive.smooth
      obtain ⟨mu, hmu⟩ := B.isMaximalSplitTorus.1.1.exists_genericCocharacter B.i
      have hz' : rationalPoints.map B.centralizer.j z ∈
          (B.minimalCongruentMoyPrasad hT x r : Set (rationalPoints H)) := hz
      rw [B.minimalCongruentMoyPrasad_eq_negative_image_positive hT x r hr mu hmu] at hz'
      obtain ⟨_, ⟨n, hn, _, ⟨t, ht, rfl⟩, rfl⟩, q, hq, hnq⟩ := hz'
      have hnq : n * rationalPoints.map B.centralizer.j t * q =
          rationalPoints.map B.centralizer.j z := hnq
      have h := B.eq_of_mul_eq_mul mu
        (B.rootFiltrationSpan_le_rootGroupSpan x _ r hn) (Subgroup.one_mem _)
        (B.rootFiltrationSpan_le_rootGroupSpan x _ r hq) (Subgroup.one_mem _)
        (z := t) (z' := z) (by rw [hnq, one_mul, mul_one])
      rw [← h.2.1]
      exact ht
  · intro z hz
    exact B.torusImageWith_le_moyPrasadWith _ x r ⟨z, hz, rfl⟩

/-- **The root intersection at positive depth.** Let `ν` be generic, `apos` an injective
enumeration of the indivisible roots positive on `ν`, and `r > 0`. An element of
`U_{apos k}(K)` lying in `G(K)ᵐᶜ_{x,r}` lies in the block `U_{a,x,r} U_{2a,x,r}` of
`a = apos k`. -/
theorem mem_filtrationBlock_of_mem_minimalCongruentMoyPrasad {r : ℝ≥0} (hr : 0 < r)
    (ν : cocharacterLattice B.S) (hν : IsGenericCocharacter B.i ν)
    {n : ℕ} (apos : Fin n → relativeRoots B.i) (hinj : Function.Injective apos)
    (hapos : Set.range (fun j => (apos j : characterLattice B.S)) =
      RelativeRoot.indivisiblePositiveRoots B.i ν)
    (k : Fin n) {g : rationalPoints H} (hgU : g ∈ rootGroupPoints B.i (apos k))
    (hg : g ∈ B.minimalCongruentMoyPrasad hT x r) :
    g ∈ B.apartment.filtrationBlock x (fun _ => (r : ℝ)) (apos k) := by
  classical
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  have hk : ((apos k : relativeRoots B.i) : characterLattice B.S) ∈
      RelativeRoot.indivisiblePositiveRoots B.i ν := by
    rw [← hapos]
    exact ⟨k, rfl⟩
  have hpos : ((apos k : relativeRoots B.i) : characterLattice B.S) ∈
      positiveRelativeRoots B.i ν := ⟨hk.1.1, hk.2⟩
  have hgspan : g ∈ B.rootGroupSpan (positiveRelativeRoots B.i ν) :=
    le_iSup₂_of_le (f := fun b (_ : b ∈ positiveRelativeRoots B.i ν) => B.rootGroup b)
      _ hpos le_rfl hgU
  have hg' : g ∈ (B.minimalCongruentMoyPrasad hT x r : Set (rationalPoints H)) := hg
  rw [B.minimalCongruentMoyPrasad_eq_negative_image_positive hT x r hr ν hν] at hg'
  obtain ⟨_, ⟨m, hm, _, ⟨t, ht, rfl⟩, rfl⟩, q, hq, hmq⟩ := hg'
  have hmq : m * rationalPoints.map B.centralizer.j t * q = g := hmq
  have h := B.eq_of_mul_eq_mul ν
    (B.rootFiltrationSpan_le_rootGroupSpan x _ r hm) (Subgroup.one_mem _)
    (B.rootFiltrationSpan_le_rootGroupSpan x _ r hq) hgspan
    (z := t) (z' := 1) (by rw [hmq, map_one, one_mul, one_mul])
  have hq' : g ∈ B.rootFiltrationSpan x (positiveRelativeRoots B.i ν) r := by
    rw [← h.2.2]
    exact hq
  obtain ⟨u, hu, hprod⟩ := B.exists_orderedBlocks_of_mem_rootFiltrationSpan x r ν apos hapos hq'
  let a : Fin n → characterLattice B.S := fun j => (apos j : characterLattice B.S)
  have ha : Function.Injective a := fun j l hjl => hinj (Subtype.ext hjl)
  have hinj' := RelativeRoot.orderedRootSubgroupPoints_injective_of_statement
    RelativeRoot.dynamicRootOrderedProduct B.isConnectedReductive B.isMaximalSplitTorus ν a ha
    hapos (Over.mk (𝟙 _))
  let v : ∀ j, rootGroupPoints B.i (a j) := fun j =>
    ⟨u j, B.apartment.filtrationBlock_subset_rootGroupPoints x _ (a j) (hu j)⟩
  let w : ∀ j, rootGroupPoints B.i (a j) := Pi.mulSingle k ⟨g, hgU⟩
  have hw : (List.ofFn fun j => ((w j : rootGroupPoints B.i (a j)) : rationalPoints H)).prod =
      g := by
    rw [List.ofFn_eq_map, List.prod_map_eq_pow_single k _ (fun j hj _ => ?_),
      List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange k), pow_one]
    · simp only [w, Pi.mulSingle_eq_same]
    · simp only [w, Pi.mulSingle_eq_of_ne hj, OneMemClass.coe_one]
  have hvw : v = w := hinj' (hprod.trans hw.symm)
  have huk : u k = g := by
    have := congrArg (fun z : (∀ j, rootGroupPoints B.i (a j)) =>
      ((z k : rootGroupPoints B.i (a k)) : rationalPoints H)) hvw
    simpa only [v, w, Pi.mulSingle_eq_same] using this
  rw [← huk]
  exact hu k

/-- `G(K)ᵐᶜ_{x,0}` fixes the point `x` of the building. -/
theorem minimalCongruentMoyPrasad_zero_le_pointwiseFixer :
    B.minimalCongruentMoyPrasad hT x 0 ≤ B.pointwiseFixer (B.apartmentMap '' {x}) := by
  let E₀ := UnramifiedZeroDatum.ofConnectedReductive H B.isConnectedReductive
  let E := UnramifiedZeroDatum.withApartmentTorus B E₀
  have hfix : E.zeroPoints ⊓ B.pointwiseFixer (B.apartmentMap '' {x}) =
      B.minimalCongruentMoyPrasad hT x 0 := by
    rw [B.minimalCongruentMoyPrasad_zero hT x,
      ← E.zeroPoints_inf_fixer_eq_moyPrasad_of_sharpComparison B
        unramifiedZeroFixerSharpComparison hT x]
    change E.zeroPoints ⊓ B.apartment.pointwiseFixer (B.apartment.apartmentMap '' {x}) = _
    rw [Set.image_singleton, B.apartment.pointwiseFixer_singleton]
  rw [← hfix]
  exact inf_le_right

/-- **The root intersection at depth zero.** An element of `U_a(K)` lying in
`G(K)ᵐᶜ_{x,0}` lies in `U_{a,x,0}`. -/
theorem mem_filtration_zero_of_mem_minimalCongruentMoyPrasad (a : relativeRoots B.i)
    {g : rationalPoints H} (hgU : g ∈ rootGroupPoints B.i a)
    (hg : g ∈ B.minimalCongruentMoyPrasad hT x 0) :
    g ∈ B.apartment.filtration x a 0 := by
  have h := B.apartment.rootGroupPoints_inf_pointwiseFixer_eq_rootFixer
    B.isConnectedReductive B.isMaximalSplitTorus a {x}
  rw [B.apartment.rootFixer_singleton] at h
  rw [← h]
  exact ⟨hgU, minimalCongruentMoyPrasad_zero_le_pointwiseFixer B hT x hg⟩

set_option maxHeartbeats 800000 in
/-- Points of `Z(K)` with trivial character valuations normalize `G(K)ᵐᶜ_{x,r}`. -/
theorem conj_mem_minimalCongruentMoyPrasad {z : rationalPoints B.centralizer.Z}
    (hz : z ∈ characterValuationKernel (MaximalUnramified.valuation F) B.centralizer.Z) (r : ℝ≥0)
    {g : rationalPoints H} (hg : g ∈ B.minimalCongruentMoyPrasad hT x r) :
    rationalPoints.map B.centralizer.j z * g * (rationalPoints.map B.centralizer.j z)⁻¹ ∈
      B.minimalCongruentMoyPrasad hT x r := by
  let c := rationalPoints.map B.centralizer.j z
  let Q : Subgroup (rationalPoints H) := (B.minimalCongruentMoyPrasad hT x r).comap
    (MulAut.conj c).toMonoidHom
  suffices hle : B.minimalCongruentMoyPrasad hT x r ≤ Q from hle hg
  refine sup_le ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    refine Subgroup.mem_comap.mpr ?_
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    have hcomm : c * rationalPoints.map B.centralizer.j t * c⁻¹ =
        rationalPoints.map B.centralizer.j t := by
      have : Std.Commutative (α := rationalPoints B.centralizer.Z) (· * ·) :=
        ⟨fun a b => by
          let : IsCommMonObj B.centralizer.Z.X := hT.isCommMonObj
          exact mul_comm a b⟩
      simp only [c, ← map_mul, ← map_inv]
      rw [show z * t * z⁻¹ = t by
        rw [this.comm z t, mul_assoc, mul_inv_cancel, mul_one]]
    rw [hcomm]
    exact B.torusImageWith_le_moyPrasadWith _ x r ⟨t, ht, rfl⟩
  · rw [B.apartment.sharpFiltration_eq_iSup]
    refine iSup_le fun b u hu => Subgroup.mem_comap.mpr ?_
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    have hu' : u ∈ B.filtration x (b : characterLattice B.S) (r : ℝ) := hu
    have h1 : c * u * c⁻¹ ∈ B.filtration x (b : characterLattice B.S) (r : ℝ) :=
      B.conj_mem_filtration_of_mem_characterValuationKernel hz hu'
    exact B.filtration_le_moyPrasadWith (B.minimalCongruentTorusFiltration hT) x b r h1

/-- **Conjugation by a cocharacter at units.** For every cocharacter `ν` of `S` and every unit
`t` of `𝒪`, conjugation by `ν(t)` preserves `G(K)ᵐᶜ_{x,r}`. -/
theorem cocharacter_conj_mem_minimalCongruentMoyPrasad (ν : cocharacterLattice B.S) (r : ℝ≥0) :
    ∀ t ∈ (IntegralModel.multiplicative (fixedFieldIntegers F)
        (inertiaFixedField F)).integralPoints,
      ∀ g ∈ B.minimalCongruentMoyPrasad hT x r,
        rationalPoints.map (CommGroupScheme.groupHom ν ≫ B.i) t * g *
            (rationalPoints.map (CommGroupScheme.groupHom ν ≫ B.i) t)⁻¹ ∈
          B.minimalCongruentMoyPrasad hT x r := by
  rintro _ ⟨xs, rfl⟩ g hg
  let v := MaximalUnramified.valuation F
  let u := IntegralModel.multiplicativeSectionsEquiv (fixedFieldIntegers F)
    (inertiaFixedField F) xs
  have hu : v ((u : fixedFieldIntegers F) : inertiaFixedField F) = 1 := by
    have hmem : ∀ w : (fixedFieldIntegers F)ˣ,
        v ((w : fixedFieldIntegers F) : inertiaFixedField F) ≤ 1 := by
      intro w
      apply (Valuation.mem_valuationSubring_iff v _).mp
      rw [MaximalUnramified.valuationSubring_eq F]
      exact (w : fixedFieldIntegers F).2
    have hprod : v ((u : fixedFieldIntegers F) : inertiaFixedField F) *
        v ((u⁻¹ : (fixedFieldIntegers F)ˣ) : inertiaFixedField F) = 1 := by
      rw [← map_mul]
      have : ((u : fixedFieldIntegers F) : inertiaFixedField F) *
          ((u⁻¹ : (fixedFieldIntegers F)ˣ) : inertiaFixedField F) = 1 := by
        rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
        rfl
      rw [this, map_one]
    refine le_antisymm (hmem u) ?_
    calc (1 : WithZero (Multiplicative ℤ))
        = v ((u : fixedFieldIntegers F) : inertiaFixedField F) *
            v ((u⁻¹ : (fixedFieldIntegers F)ˣ) : inertiaFixedField F) := hprod.symm
      _ ≤ v ((u : fixedFieldIntegers F) : inertiaFixedField F) * 1 :=
          mul_le_mul' le_rfl (hmem u⁻¹)
      _ = v ((u : fixedFieldIntegers F) : inertiaFixedField F) := mul_one _
  have htK : (IntegralModel.multiplicative (fixedFieldIntegers F)
      (inertiaFixedField F)).integralPointMap xs ∈
        characterValuationKernel v (Gm (Spec (CommRingCat.of (inertiaFixedField F)))).toGrp := by
    rw [mem_gm_characterValuationKernel, IntegralModel.multiplicative_integralPointMap]
    exact hu
  have hz := IntegerValuation.map_mem_characterValuationKernel v
    (CommGroupScheme.groupHom ν ≫ B.centralizer.s) htK
  have hχ : rationalPoints.map (CommGroupScheme.groupHom ν ≫ B.i)
      ((IntegralModel.multiplicative (fixedFieldIntegers F)
        (inertiaFixedField F)).integralPointMap xs) =
      rationalPoints.map B.centralizer.j (rationalPoints.map
        (CommGroupScheme.groupHom ν ≫ B.centralizer.s)
          ((IntegralModel.multiplicative (fixedFieldIntegers F)
            (inertiaFixedField F)).integralPointMap xs)) := by
    have hc : (CommGroupScheme.groupHom ν ≫ B.centralizer.s) ≫ B.centralizer.j =
        CommGroupScheme.groupHom ν ≫ B.i := by
      rw [Category.assoc, B.centralizer.comp_eq]
    rw [← hc]
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  rw [hχ]
  exact conj_mem_minimalCongruentMoyPrasad B hT x hz r hg

/-- For a root `a` whose double is not a root, the factor set at depth `r` is `U_{a,x,r}`. -/
theorem minimalCongruentFactorSet_some_of_not_mem (r : ℝ≥0) (a : relativeRoots B.i)
    (h2 : 2 • (a : characterLattice B.S) ∉ relativeRoots B.i) :
    B.minimalCongruentFactorSet hT x r (some a) =
      (B.apartment.filtration x a r : Set (rationalPoints H)) := by
  change B.apartment.filtrationBlock x (fun _ => (r : ℝ)) a = _
  apply Set.Subset.antisymm
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    rw [B.apartment.doubleFiltration_of_not_mem x a _ h2, SetLike.mem_coe,
      Subgroup.mem_bot] at hv
    subst hv
    simpa only [mul_one] using hu
  · intro g hg
    exact ⟨g, hg, 1, (B.apartment.doubleFiltration x a _).one_mem, mul_one g⟩

end Langlands.BruhatTits.IntegralModels
