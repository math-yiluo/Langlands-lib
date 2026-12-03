import Langlands.BruhatTits.IntegralModels.MinimalCongruentFactorModels
import Langlands.BruhatTits.IntegralModels.RootDepthKernelMultipliable
import Langlands.Geometry.Building.MultipliableRootGroupDoubleCoordinates
import Langlands.GroupScheme.Examples.SU3RootUnitaryWeilCongruence
import Langlands.GroupScheme.IntegralModel.SeparableDepthCongruence

/-! # Block models of multipliable root groups at constant depth

Let `a` be a relative root over the maximal unramified field `K` with `2a` again a relative
root, and let `R_{E/K} U_{L/E} → U_a` be valued unitary coordinates that see the doubled root
group. For `r ≥ 0` the restricted unitary lattice model `R_{O_E/O} X_{r',s}` with
`r' = latticeDepth y r` and `s = 2 latticeDepth y (r/2)` is a smooth model of the root group
whose integral points are the block `U_{a,y,r} U_{2a,y,r}`, and whose `n`-th congruence
subgroup is the block at depth `r + n` (KP Proposition C.5.1 for multipliable roots). This
proves `MultipliableRootBlockModelStatement`.
-/

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.LocalGalois.Separable

namespace Langlands.GroupScheme

/-- Points pushed along the inverse of an isomorphism `e : U ≅ W` and then along `q : U → G`
are the points pushed along `j : W → G`, when `e ≫ j = q`. -/
theorem rationalPoints_map_map_inv {k : Type u} [CommRing k]
    {U W H : GroupScheme (Spec (CommRingCat.of k))} (e : U ≅ W)
    {q : U ⟶ H} {j : W ⟶ H} (he : e.hom ≫ j = q) (S : Subgroup (rationalPoints W)) :
    (S.map (rationalPoints.map e.symm.hom)).map (rationalPoints.map q) =
      S.map (rationalPoints.map j) := by
  have hinv : e.inv ≫ q = j := (Iso.inv_comp_eq e).mpr he.symm
  rw [Subgroup.map_map]
  congr 1
  apply MonoidHom.ext
  intro z
  simpa only [MonoidHom.comp_apply, rationalPoints.map_apply, Grp.comp_hom_hom,
    Category.assoc, Iso.symm_hom] using congrArg (fun f : W ⟶ H => z ≫ f.hom.hom) hinv

end Langlands.GroupScheme

namespace Langlands.Geometry.Building.ValuedUnitaryRootGroupCoordinates

open SU3Root BruhatTits.IntegralModels

set_option allowUnsafeReducibility true in
attribute [local irreducible] Corepresented.groupScheme AffineWeil.corepresentableBy

attribute [local instance] unitaryParameterGroup_isAffine unitaryParameterGroup_locallyOfFiniteType

set_option allowUnsafeReducibility true in
attribute [local reducible] IsDoubleRootCentral

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom G.X.hom]
  {B : MaximalUnramified.BuildingData F G} {a : relativeRoots B.i}
  (P : ValuedUnitaryRootGroupCoordinates B a)

/-- The block model `R_{O_E/O} X_{r',s}` at the point `y` and depth `r`, with
`r' = latticeDepth y r` and central depth `s = 2 latticeDepth y (r/2)`. -/
abbrev blockModel (y : B.Apartment) (r : ℝ) :
    IntegralModel (MaximalUnramified.valuation F).valuationSubring (inertiaFixedField F)
      P.weilGroup :=
  P.normalizedValuation_isRamified.canonicalWeilLatticeModel
    (MaximalUnramified.valuation F).valuationSubring (inertiaFixedField F) P.integers P.base
    P.extension P.normalizedValuation_isValuationIntegers (P.latticeDepth y r)
    (2 * P.latticeDepth y (r / 2))

/-- The value of the root `a` at `y` on the coordinate point of a parameter `(u, v)` is at
least `t` exactly when `ω(v) ≥ 2 latticeDepth y t + μ`. -/
theorem le_val_map_inclusion_iff (y : B.Apartment) (t : ℝ) (g : rationalPoints P.weilGroup) :
    (t : WithTop ℝ) ≤ y.val a (rationalPoints.map P.inclusion g) ↔
      ((2 * P.latticeDepth y t + mu P.base P.extension P.normalizedValuation : ℝ) :
          WithTop ℝ) ≤ P.normalizedValuation (P.pointsEquiv g).second := by
  rw [← P.mem_integralPoints_latticeModel_iff y t g,
    IsRamifiedQuadraticValuation.mem_integralPoints_canonicalWeilLatticeModel_iff,
    IsRamifiedQuadraticValuation.mem_filtrationProduct_double_iff]

/-- Express a predicate in the forward unitary coordinates using the inverse section maps. -/
private theorem canonicalWeilRationalPointsEquiv_prop_iff
    (A k O E L : Type u)
    [CommRing A] [IsDomain A] [Field k] [Algebra A k] [IsFractionRing A k]
    [CommRing O] [IsDomain O] [Field E] [Algebra O E] [IsFractionRing O E]
    [Algebra A O] [Algebra A E] [Algebra k E]
    [IsScalarTower A O E] [IsScalarTower A k E]
    [Module.Finite A O] [Module.Projective A O] [Module.Finite k E] [Module.Projective k E]
    [Field L] [Algebra E L] [Algebra.IsQuadraticExtension E L] [Algebra.IsSeparable E L]
    (Q : rationalPoints (IntegralChart.canonicalWeilGroup A k O E L) → Prop)
    (R : rationalParameters E L → Prop)
    (h : ∀ p, Q ((AffineWeil.sectionsEquiv k E (unitaryParameterGroup E L)).symm
      ((unitaryRationalPointsEquiv E L).symm p)) ↔ R p)
    (g : rationalPoints (IntegralChart.canonicalWeilGroup A k O E L)) :
    Q g ↔ R (IntegralChart.canonicalWeilRationalPointsEquiv A k O E L g) := by
  let e := AffineWeil.sectionsEquiv k E (unitaryParameterGroup E L)
  let f := unitaryRationalPointsEquiv E L
  have hcomp : e.symm (f.symm (f (e g))) = g :=
    (congrArg e.symm (f.symm_apply_apply (e g))).trans (e.symm_apply_apply g)
  exact (iff_of_eq (congrArg Q hcomp.symm)).trans (h (f (e g)))

/-- For coordinates that see the doubled root, the coordinate point of a parameter lies in
`U_{2a}(K)` exactly when its first coordinate vanishes. -/
theorem mem_rootGroupPoints_double_iff (hP : P.IsDoubleRootCentral)
    (g : rationalPoints P.weilGroup) :
    rationalPoints.map P.inclusion g ∈ rootGroupPoints B.i (2 • (a : characterLattice B.S)) ↔
      (P.pointsEquiv g).first = 0 := by
  let : Module.Free (inertiaFixedField F) P.base :=
    Module.Free.of_divisionRing (inertiaFixedField F) P.base
  let : Module.Projective (inertiaFixedField F) P.base := Module.Projective.of_free
  with_reducible
    exact canonicalWeilRationalPointsEquiv_prop_iff
      (MaximalUnramified.valuation F).valuationSubring (inertiaFixedField F) P.integers
      P.base P.extension
      (fun z => rationalPoints.map P.inclusion z ∈ rootGroupPoints B.i (2 • (a : characterLattice B.S)))
      (fun p => p.first = 0) hP g

private theorem le_two_nsmul_iff (t : ℝ) (w : WithTop ℝ) :
    (t : WithTop ℝ) ≤ 2 • w ↔ ((t / 2 : ℝ) : WithTop ℝ) ≤ w := by
  induction w with
  | top => simp [two_nsmul]
  | coe w =>
    simp only [two_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe]
    constructor <;> intro h <;> linarith

/-- On `U_{2a}(K)`, the value of `2a` at `y` is at least `t` exactly when
`ω(v) ≥ 2 latticeDepth y (t/2) + μ`. -/
theorem le_val_double_iff (hP : P.IsDoubleRootCentral)
    (h2 : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i) (y : B.Apartment) (t : ℝ)
    (g : rationalPoints P.weilGroup) (hg : (P.pointsEquiv g).first = 0) :
    (t : WithTop ℝ) ≤ y.val (2 • (a : characterLattice B.S)) (rationalPoints.map P.inclusion g) ↔
      ((2 * P.latticeDepth y (t / 2) + mu P.base P.extension P.normalizedValuation : ℝ) :
          WithTop ℝ) ≤ P.normalizedValuation (P.pointsEquiv g).second := by
  rw [y.isValuation.double (a : characterLattice B.S) a.2 h2 _
      ((P.mem_rootGroupPoints_double_iff hP g).mpr hg), le_two_nsmul_iff,
    P.le_val_map_inclusion_iff]

/-- A point of a subgroup of `R_{E/K} U_{L/E}(K)` maps into the image of that subgroup. -/
theorem map_inclusion_mem_map {S : Subgroup (rationalPoints P.weilGroup)}
    {g : rationalPoints P.weilGroup} (hg : g ∈ S) :
    rationalPoints.map P.inclusion g ∈ S.map (rationalPoints.map P.inclusion) :=
  Subgroup.mem_map_of_mem _ hg

private theorem mem_integralPoints_blockModel_iff (y : B.Apartment) (r : ℝ)
    (g : rationalPoints P.weilGroup) :
    g ∈ (P.blockModel y r).integralPoints ↔
      P.pointsEquiv g ∈ P.normalizedValuation_isRamified.filtrationProduct
        (P.latticeDepth y r) (2 * P.latticeDepth y (r / 2)) := by
  with_reducible
    exact P.normalizedValuation_isRamified.mem_integralPoints_canonicalWeilLatticeModel_iff
      (MaximalUnramified.valuation F).valuationSubring (inertiaFixedField F)
      P.integers P.base P.extension P.normalizedValuation_isValuationIntegers
      (P.latticeDepth y r) (2 * P.latticeDepth y (r / 2)) g

/-- The image of the integral points of the block model lies in the block
`U_{a,y,r} U_{2a,y,r}`. -/
theorem blockModel_integralPoints_map_subset (hP : P.IsDoubleRootCentral)
    (h2 : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i) (y : B.Apartment) (r : ℝ) :
    ((P.blockModel y r).integralPoints.map (rationalPoints.map P.inclusion) :
        Set (rationalPoints G)) ⊆ B.apartment.filtrationBlock y (fun _ => r) a := by
  have hq := P.isRootSubgroup
  rintro _ ⟨w, hw, rfl⟩
  simp only [KPApartmentData.mem_filtrationBlock]
  rw [B.apartment.doubleFiltration_of_mem y (a : characterLattice B.S) r h2]
  have hparams := (P.mem_integralPoints_blockModel_iff y r w).mp hw
  obtain ⟨p, hp, z, hz0, hz, hpz⟩ :=
    (P.normalizedValuation_isRamified.mem_filtrationProduct_iff
      (P.latticeDepth y r) (2 * P.latticeDepth y (r / 2)) (P.pointsEquiv w)).mp hparams
  have hz0' : (P.pointsEquiv (P.pointsEquiv.symm z)).first = 0 := by
    rw [MulEquiv.apply_symm_apply]
    exact hz0
  refine ⟨rationalPoints.map P.inclusion (P.pointsEquiv.symm p),
    KPApartmentData.mem_filtration.mpr ⟨?_, ?_⟩,
    rationalPoints.map P.inclusion (P.pointsEquiv.symm z),
    KPApartmentData.mem_filtration.mpr ⟨?_, ?_⟩, ?_⟩
  · exact (hq.pointsEquiv (Over.mk (𝟙 _)) _).property
  · rw [P.le_val_map_inclusion_iff, MulEquiv.apply_symm_apply]
    exact hp
  · exact (P.mem_rootGroupPoints_double_iff hP _).mpr hz0'
  · rw [P.le_val_double_iff hP h2 y r _ hz0', MulEquiv.apply_symm_apply]
    exact hz
  · have hprod : P.pointsEquiv.symm p * P.pointsEquiv.symm z = w :=
      (P.pointsEquiv.symm.map_mul p z).symm.trans
        ((congrArg P.pointsEquiv.symm hpz).trans (P.pointsEquiv.symm_apply_apply w))
    exact ((rationalPoints.map P.inclusion).map_mul _ _).symm.trans
      (congrArg (rationalPoints.map P.inclusion) hprod)

/-- The block `U_{a,y,r} U_{2a,y,r}` lies in the image of the integral points of the block
model. -/
theorem filtrationBlock_subset_blockModel_integralPoints_map (hP : P.IsDoubleRootCentral)
    (h2 : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i) (y : B.Apartment) (r : ℝ) :
    B.apartment.filtrationBlock y (fun _ => r) a ⊆
      ((P.blockModel y r).integralPoints.map (rationalPoints.map P.inclusion) :
        Set (rationalPoints G)) := by
  have hq := P.isRootSubgroup
  intro g hg
  simp only [KPApartmentData.mem_filtrationBlock] at hg
  rw [B.apartment.doubleFiltration_of_mem y (a : characterLattice B.S) r h2] at hg
  obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_mul.mp hg
  rw [SetLike.mem_coe]
  have hu' := KPApartmentData.mem_filtration.mp hu
  have hv' := KPApartmentData.mem_filtration.mp hv
  have hva : v ∈ rootGroupPoints B.i (a : characterLattice B.S) :=
    RelativeRoot.subgroup_nsmul_le B.i (a : characterLattice B.S)
      (show 0 < (2 : ℕ) by norm_num) _ hv'.1
  let w₁ : rationalPoints P.weilGroup := (hq.pointsEquiv (Over.mk (𝟙 _))).symm ⟨u, hu'.1⟩
  have hw₁ : rationalPoints.map P.inclusion w₁ = u := hq.pointsEquiv_symm_comp ⟨u, hu'.1⟩
  let w₂ : rationalPoints P.weilGroup := (hq.pointsEquiv (Over.mk (𝟙 _))).symm ⟨v, hva⟩
  have hw₂ : rationalPoints.map P.inclusion w₂ = v := hq.pointsEquiv_symm_comp ⟨v, hva⟩
  have h0 := (P.mem_rootGroupPoints_double_iff hP w₂).mp (by simpa only [hw₂] using hv'.1)
  have hfirst := (P.le_val_map_inclusion_iff y r w₁).mp (by simpa only [hw₁] using hu'.2)
  have hsecond := (P.le_val_double_iff hP h2 y r w₂ h0).mp (by simpa only [hw₂] using hv'.2)
  have hprod : P.pointsEquiv (w₁ * w₂) ∈ P.normalizedValuation_isRamified.filtrationProduct
      (P.latticeDepth y r) (2 * P.latticeDepth y (r / 2)) :=
    (P.normalizedValuation_isRamified.mem_filtrationProduct_iff
      (P.latticeDepth y r) (2 * P.latticeDepth y (r / 2)) (P.pointsEquiv (w₁ * w₂))).mpr
      ⟨P.pointsEquiv w₁, hfirst, P.pointsEquiv w₂, h0, hsecond,
        (P.pointsEquiv.map_mul w₁ w₂).symm⟩
  refine ⟨w₁ * w₂, (P.mem_integralPoints_blockModel_iff y r (w₁ * w₂)).mpr hprod, ?_⟩
  exact ((rationalPoints.map P.inclusion).map_mul w₁ w₂).trans
    ((congrArg₂ (· * ·) hw₁ hw₂).trans huv)

/-- **Integral points of the block model.** For every real `r`, the image in `G(K)` of the integral
points of the block model is the block `U_{a,y,r} U_{2a,y,r}`. -/
theorem blockModel_integralPoints_map (hP : P.IsDoubleRootCentral)
    (h2 : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i) (y : B.Apartment) (r : ℝ) :
    ((P.blockModel y r).integralPoints.map (rationalPoints.map P.inclusion) :
        Set (rationalPoints G)) = B.apartment.filtrationBlock y (fun _ => r) a :=
  Set.Subset.antisymm (P.blockModel_integralPoints_map_subset hP h2 y r)
    (P.filtrationBlock_subset_blockModel_integralPoints_map hP h2 y r)

/-- **Congruence subgroups of the block model.** For `r ≥ 0`, the `n`-th congruence subgroup
of the block model at depth `r` is the integral-point group of the block model at depth
`r + n`. -/
theorem blockModel_congruenceSubgroupAt (y : B.Apartment) {r : ℝ} (hr : 0 ≤ r) (n : ℕ+) :
    (P.blockModel y r).congruenceSubgroupAt n =
      (P.blockModel y (r + ((n : ℕ) : ℝ))).integralPoints := by
  obtain ⟨ϖ, hϖ, hpow⟩ := IntegralModel.exists_valuationSubring_uniformizer
    (MaximalUnramified.valuation F) (MaximalUnramified.valuation_surjective F)
  have hϖ0 : (ϖ : inertiaFixedField F) ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  -- The prolonged valuation of `ϖ^k` on `E` is `k`.
  have hw : ∀ k : ℕ, FieldTheory.henselianSeparableAddValuation (MaximalUnramified.valuation F)
      (MaximalUnramified.valuationSubring_isHenselian F) P.base
      (algebraMap (inertiaFixedField F) P.base ((ϖ : inertiaFixedField F) ^ k)) =
        (((k : ℤ) : ℝ) : WithTop ℝ) := by
    intro k
    rw [FieldTheory.henselianSeparableAddValuation_base _ _ _ (pow_ne_zero k hϖ0), map_pow, hϖ,
      ← WithZero.exp_nsmul, WithZero.log_exp]
    simp
  -- The normalizing scale is an integer `m₁`.
  obtain ⟨m₁, t₁, ht₁, hm₁⟩ := (towerScale_spec (MaximalUnramified.valuation F)
    (MaximalUnramified.valuation_surjective F) (MaximalUnramified.valuationSubring_isHenselian F)
    P.base).1 (algebraMap (inertiaFixedField F) P.base (ϖ : inertiaFixedField F))
    ((map_ne_zero _).mpr hϖ0)
  have h1 := hw 1
  rw [pow_one, ht₁] at h1
  have ht1 : t₁ = 1 := by
    have h1' := WithTop.coe_eq_coe.mp h1
    simpa using h1'
  have hc : P.scale = m₁ := by
    rw [← hm₁, ht1, mul_one]
  -- The generator of `𝔪^n O_E` and its normalized valuation.
  let t : P.integers :=
    algebraMap (MaximalUnramified.valuation F).valuationSubring P.integers (ϖ ^ (n : ℕ))
  have hJ : ((IsLocalRing.maximalIdeal (MaximalUnramified.valuation F).valuationSubring) ^
      (n : ℕ)).map (algebraMap (MaximalUnramified.valuation F).valuationSubring P.integers) =
        Ideal.span {t} := by
    rw [hpow, Ideal.map_span, Set.image_singleton]
  have hE : algebraMap P.integers P.base t =
      algebraMap (inertiaFixedField F) P.base ((ϖ : inertiaFixedField F) ^ (n : ℕ)) := by
    change algebraMap (inertiaFixedField F) P.base
      (algebraMap (MaximalUnramified.valuation F).valuationSubring (inertiaFixedField F)
        (ϖ ^ (n : ℕ))) = _
    rw [map_pow]
    rfl
  have ht : P.normalizedValuation (algebraMap P.base P.extension (algebraMap P.integers P.base t)) =
      ((((m₁ * (n : ℕ) : ℤ)) : ℝ) : WithTop ℝ) := by
    rw [hE, towerNormalizedValuation_algebraMap, hw, scaleTop_coe]
    have hcn : P.scale * (((n : ℕ) : ℤ) : ℝ) = (((m₁ * (n : ℕ) : ℤ)) : ℝ) := by
      rw [hc, Int.cast_mul]
    exact congrArg (fun z : ℝ => (z : WithTop ℝ)) hcn
  -- Shifting the depths.
  have hs : 2 * P.latticeDepth y (r / 2) ≤ 2 * P.latticeDepth y r := by
    have := P.latticeDepth_mono y (show r / 2 ≤ r by linarith)
    linarith
  have hd1 : P.latticeDepth y r + (((m₁ * (n : ℕ) : ℤ)) : ℝ) =
      P.latticeDepth y (r + ((n : ℕ) : ℝ)) := by
    unfold latticeDepth
    push_cast
    linear_combination (-(((n : ℕ) : ℝ))) * hc
  have hd2 : 2 * P.latticeDepth y (r / 2) + (((m₁ * (n : ℕ) : ℤ)) : ℝ) =
      2 * P.latticeDepth y ((r + ((n : ℕ) : ℝ)) / 2) := by
    unfold latticeDepth
    push_cast
    linear_combination (-(((n : ℕ) : ℝ))) * hc
  with_reducible
    have hshift := P.normalizedValuation_isRamified.congruenceSubgroupAt_canonicalWeilLatticeModel
      (MaximalUnramified.valuation F).valuationSubring (inertiaFixedField F)
      P.integers P.base P.extension P.normalizedValuation_isValuationIntegers
      (P.latticeDepth y r) (2 * P.latticeDepth y (r / 2)) hs n t (m₁ * (n : ℕ)) hJ ht
    exact hshift.trans (congrArg₂ (fun d c =>
      (P.normalizedValuation_isRamified.canonicalWeilLatticeModel
        (MaximalUnramified.valuation F).valuationSubring (inertiaFixedField F)
        P.integers P.base P.extension P.normalizedValuation_isValuationIntegers d c).integralPoints)
      hd1 hd2)

/-- The block model retargeted along the isomorphism between `R_{E/K} U_{L/E}` and a
representative `U` of the root subgroup, over the valuation ring of `K`. -/
theorem exists_blockModel_retarget (hP : P.IsDoubleRootCentral)
    (h2 : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i) (y : B.Apartment)
    {U : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom U.X.hom]
    (q : U ⟶ G) (hq : (RelativeRoot.subgroup B.i a).IsRepresentedBy q) (r : ℝ≥0) :
    ∃ M : IntegralModel (MaximalUnramified.valuation F).valuationSubring (inertiaFixedField F) U,
      M.IsSmooth ∧ M.HasGeometricallyConnectedFibres ∧
      ((M.integralPoints.map (rationalPoints.map q) : Subgroup (rationalPoints G)) :
          Set (rationalPoints G)) =
        B.apartment.filtrationBlock y (fun _ => (r : ℝ)) a ∧
      ∀ n : ℕ+, ((M.congruenceSubgroupAt n).map (rationalPoints.map q) :
          Set (rationalPoints G)) =
        B.apartment.filtrationBlock y (fun _ => ((r + ((n : ℕ) : ℝ≥0) : ℝ≥0) : ℝ)) a := by
  let e : U ≅ P.weilGroup := hq.isoOfIsRepresentedBy P.isRootSubgroup
  have he : e.hom ≫ P.inclusion = q :=
    SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp hq P.isRootSubgroup
  have hr : (0 : ℝ) ≤ r := r.2
  with_reducible
    have hsm : (P.blockModel y r).IsSmooth :=
      P.normalizedValuation_isRamified.canonicalWeilLatticeModel_isSmooth
        (MaximalUnramified.valuation F).valuationSubring (inertiaFixedField F) P.integers P.base
        P.extension P.normalizedValuation_isValuationIntegers (P.latticeDepth y r)
        (2 * P.latticeDepth y (r / 2))
    have hcon : (P.blockModel y r).HasGeometricallyConnectedFibres :=
      P.normalizedValuation_isRamified.canonicalWeilLatticeModel_hasGeometricallyConnectedFibres
        (MaximalUnramified.valuation F).valuationSubring (inertiaFixedField F) P.integers P.base
        P.extension P.normalizedValuation_isValuationIntegers (P.latticeDepth y r)
        (2 * P.latticeDepth y (r / 2))
  have hpts : ((((P.blockModel y r).retarget e.symm).integralPoints.map
      (rationalPoints.map q) : Subgroup (rationalPoints G)) : Set (rationalPoints G)) =
        B.apartment.filtrationBlock y (fun _ => (r : ℝ)) a := by
    rw [IntegralModel.retarget_integralPoints, rationalPoints_map_map_inv e he]
    exact P.blockModel_integralPoints_map hP h2 y r
  have hcong : ∀ n : ℕ+, ((((P.blockModel y r).retarget e.symm).congruenceSubgroupAt n).map
      (rationalPoints.map q) : Set (rationalPoints G)) =
        B.apartment.filtrationBlock y (fun _ => ((r + ((n : ℕ) : ℝ≥0) : ℝ≥0) : ℝ)) a := by
    intro n
    rw [IntegralModel.retarget_congruenceSubgroupAt, rationalPoints_map_map_inv e he,
      P.blockModel_congruenceSubgroupAt y hr n,
      P.blockModel_integralPoints_map hP h2 y _, NNReal.coe_add,
      NNReal.coe_natCast]
  exact ⟨(P.blockModel y r).retarget e.symm, hsm, hcon, hpts, hcong⟩

/-- **Block models over a valuation ring equal to that of `K`.** For every representative
`q : U → G` of the root subgroup of `a` and every `r ≥ 0`, the block model, retargeted to `U`,
is a smooth model with geometrically connected fibres whose integral points map onto the block
`U_{a,y,r} U_{2a,y,r}` and whose `n`-th congruence subgroup maps onto the block at `r + n`. -/
theorem exists_blockModel (hP : P.IsDoubleRootCentral)
    (h2 : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i)
    {O : ValuationSubring (inertiaFixedField F)}
    (hO : (MaximalUnramified.valuation F).valuationSubring = O) (y : B.Apartment)
    {U : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom U.X.hom]
    (q : U ⟶ G) (hq : (RelativeRoot.subgroup B.i a).IsRepresentedBy q) (r : ℝ≥0) :
    ∃ M : IntegralModel O (inertiaFixedField F) U,
      M.IsSmooth ∧ M.HasGeometricallyConnectedFibres ∧
      ((M.integralPoints.map (rationalPoints.map q) : Subgroup (rationalPoints G)) :
          Set (rationalPoints G)) =
        B.apartment.filtrationBlock y (fun _ => (r : ℝ)) a ∧
      ∀ n : ℕ+, ((M.congruenceSubgroupAt n).map (rationalPoints.map q) :
          Set (rationalPoints G)) =
        B.apartment.filtrationBlock y (fun _ => ((r + ((n : ℕ) : ℝ≥0) : ℝ≥0) : ℝ)) a := by
  subst hO
  exact P.exists_blockModel_retarget hP h2 y q hq r

end Langlands.Geometry.Building.ValuedUnitaryRootGroupCoordinates

namespace Langlands.BruhatTits.IntegralModels

/-- **KP Proposition C.5.1 for multipliable roots at constant depth.** The block models of
`MultipliableRootBlockModelStatement` exist: they are restrictions of unitary lattice models
along valued unitary coordinates that see the doubled root group. -/
theorem multipliableRootBlockModel : MultipliableRootBlockModelStatement.{u} := by
  intro F _ _ _ _ G _ C x a h2 U _ q hq r
  obtain ⟨P, hP⟩ := exists_valuedUnitaryRootGroupCoordinates_double C a h2
  exact P.exists_blockModel hP h2 (MaximalUnramified.valuationSubring_eq F) x q hq r

end Langlands.BruhatTits.IntegralModels
