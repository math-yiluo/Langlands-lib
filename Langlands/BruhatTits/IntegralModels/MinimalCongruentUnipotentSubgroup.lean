import Langlands.BruhatTits.IntegralModels.MinimalCongruentIntersections
import Langlands.Geometry.Building.KPMoyPrasadUnramifiedCongruenceProof
import Langlands.GroupScheme.IntegralModel.ClosureOrderedProduct
import Langlands.GroupScheme.IntegralModel.CocharacterConjugationAction
import Langlands.GroupScheme.Rational.DynamicRootOrderedProductProof
import Langlands.BruhatTits.IntegralModels.OrderedFixerFactorizationProof
import Langlands.Geometry.Building.KPLocalMoyPrasadIntersectionRoot

/-! # The unipotent subgroup schemes of a model of `G(K)ᵐᶜ_{x,r}`

Assume that the centralizer of the maximal split torus is a torus, represented by the torus
inclusion of a zero datum `E`. Let `N₀` be a model of `H` with `N₀(𝒪) = G(K)ᵐᶜ_{x,0}` and `A` a
torus/root model family over `{x}` with maps into `N₀`, whose ordered multiplication into `N₀`
(negative-root factors, torus factor, positive-root factors) is an open immersion for every
generic cocharacter and every pair of injective enumerations of the indivisible roots negative
and positive on it. Let `M` be a smooth model of `H` with `M(𝒪) = G(K)ᵐᶜ_{x,r}` and `N o → M`
smooth factor models whose integral points map onto the factor sets at depth `r`. Then, for a
generic cocharacter `ν`, there is a smooth closed subgroup scheme `V` of `M` with unipotent
generic and special fibres such that, for every ordering of the indivisible roots positive on
`ν`, the ordered multiplication of the root factor models is an isomorphism onto `V` followed by
its inclusion. The proof takes for `V` the schematic closure in `M` of the unipotent group
`U(ν)`.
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

/-- The positive roots of a cocharacter form a closed set of roots. -/
theorem isClosedRootSet_positiveRelativeRoots (B : MaximalUnramified.BuildingData F H)
    (ν : cocharacterLattice B.S) : B.IsClosedRootSet (positiveRelativeRoots B.i ν) := by
  refine ⟨fun b hb => hb.1, fun b hb c hc p q hp hq hroot => ⟨hroot, ?_⟩⟩
  rw [map_add, map_nsmul, map_nsmul]
  change 0 < p • latticePairing B.S b ν + q • latticePairing B.S c ν
  have h1 := hb.2
  have h2 := hc.2
  change 0 < latticePairing B.S b ν at h1
  change 0 < latticePairing B.S c ν at h2
  rw [nsmul_eq_mul, nsmul_eq_mul]
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  positivity

set_option maxHeartbeats 1600000 in
/-- **The positive root points of `G(K)ᵐᶜ_{x,r}`.** Every element of `G(K)ᵐᶜ_{x,r}` lying in the
span of the root groups of the roots positive on a generic cocharacter `ν` lies in the span
of their depth-`r` filtrations. -/
theorem mem_rootFiltrationSpan_of_mem_minimalCongruentMoyPrasad
    (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z) (x : B.Apartment)
    (r : ℝ≥0) (ν : cocharacterLattice B.S) (hν : IsGenericCocharacter B.i ν)
    {g : rationalPoints H} (hgspan : g ∈ B.rootGroupSpan (positiveRelativeRoots B.i ν))
    (hg : g ∈ B.minimalCongruentMoyPrasad hT x r) :
    g ∈ B.rootFiltrationSpan x (positiveRelativeRoots B.i ν) r := by
  by_cases h0 : r = 0
  · subst h0
    rw [B.minimalCongruentMoyPrasad_zero hT x] at hg
    have h4 := (MaximalUnramified.localMoyPrasadGroupProperties F H B hT).2.2.2.1
      (positiveRelativeRoots B.i ν) ((1 : ℝ) ⊗ₜ[ℤ] ν)
      (isClosedRootSet_positiveRelativeRoots B ν)
      (fun b hb => by
        rw [RealTorusSpace.eval_tmul, one_mul]
        exact_mod_cast hb.2) x 0
    rw [← h4]
    exact ⟨hgspan, hg⟩
  · have hr : 0 < r := pos_of_ne_zero h0
    have hg' : g ∈ (B.minimalCongruentMoyPrasad hT x r : Set (rationalPoints H)) := hg
    rw [B.minimalCongruentMoyPrasad_eq_negative_image_positive hT x r hr ν hν] at hg'
    obtain ⟨_, ⟨m, hm, _, ⟨t, ht, rfl⟩, rfl⟩, q, hq, hmq⟩ := hg'
    have hmq : m * rationalPoints.map B.centralizer.j t * q = g := hmq
    have h := B.eq_of_mul_eq_mul ν
      (B.rootFiltrationSpan_le_rootGroupSpan x _ r hm) (Subgroup.one_mem _)
      (B.rootFiltrationSpan_le_rootGroupSpan x _ r hq) hgspan
      (z := t) (z' := 1) (by rw [hmq, map_one, one_mul, one_mul])
    rw [← h.2.2]
    exact hq

section Family

open IntegralModel.SchematicClosureConstruction

variable {B : MaximalUnramified.BuildingData F H} (hT : IsTorus B.centralizer.Z)
  {E : UnramifiedZeroDatum F H} (hrep : (torusCentralizer B.i).IsRepresentedBy E.i)
  {x : B.Apartment} {N₀ : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H}
  (A : TorusRootModelFamilyData B E x {x} N₀)

include hrep in
set_option maxHeartbeats 3200000 in
/-- **The unipotent subgroup schemes.** Assume that the depth-zero model `N₀` has integral
points `G(K)ᵐᶜ_{x,0}` (`hN₀pts`) and that the ordered multiplication of the family `A` into `N₀`
is an open immersion for every generic cocharacter and every pair of injective enumerations of
the indivisible roots negative and positive on it (`hA`). Let `M` be a smooth model of `H` with
`M(𝒪) = G(K)ᵐᶜ_{x,r}`, `N o` smooth factor models whose integral points map onto the factor
sets at depth `r`, and `φ o : N o → M` model homomorphisms. For every generic cocharacter `ν`
there is a smooth closed subgroup scheme `V` of `M` with unipotent generic and special fibres
such that, for every injective enumeration `a` of the indivisible roots positive on `ν`, the
ordered multiplication of the `φ (some (a k))` is an isomorphism onto `V` followed by its
inclusion. -/
theorem TorusRootModelFamilyData.exists_minimalCongruentUnipotentSubgroup
    (hN₀pts : N₀.integralPoints = B.minimalCongruentMoyPrasad hT x 0)
    (hA : ∀ (ν : cocharacterLattice B.S), IsGenericCocharacter B.i ν →
      ∀ (nneg npos : ℕ) (aneg : Fin nneg → relativeRoots B.i)
        (apos : Fin npos → relativeRoots B.i),
        Function.Injective aneg →
        Set.range (fun j => (aneg j : characterLattice B.S)) =
          RelativeRoot.indivisiblePositiveRoots B.i (-ν) →
        Function.Injective apos →
        Set.range (fun j => (apos j : characterLattice B.S)) =
          RelativeRoot.indivisiblePositiveRoots B.i ν →
        IsOpenImmersion (A.orderedIntegralMultiplication aneg apos).left)
    (r : ℝ≥0) (M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H)
    (hM : M.IsSmooth) (hpts : M.integralPoints = B.minimalCongruentMoyPrasad hT x r)
    (N : ∀ o, IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) (A.genericGroup o))
    (hNs : ∀ o, (N o).IsSmooth)
    (hNpts : ∀ o, (((N o).integralPoints.map (rationalPoints.map (A.genericMap o)) :
        Subgroup (rationalPoints H)) : Set (rationalPoints H)) =
      B.minimalCongruentFactorSet hT x r o)
    (φ : ∀ o, (N o).Hom M (A.genericMap o))
    (ν : cocharacterLattice B.S) (hν : IsGenericCocharacter B.i ν) :
    ∃ (V : GroupScheme (Spec (CommRingCat.of (fixedFieldIntegers F)))) (j : V ⟶ M.group),
      IsClosedSubgroup j ∧ Smooth V.X.hom ∧
      IsUnipotent ((GroupScheme.baseChange
        (Spec.algebraMap (fixedFieldIntegers F) (inertiaFixedField F))).obj V) ∧
      IsUnipotent ((GroupScheme.baseChange
        (IntegralModel.residueBaseMap (fixedFieldIntegers F))).obj V) ∧
      ∀ (n : ℕ) (a : Fin n → relativeRoots B.i), Function.Injective a →
        Set.range (fun k => (a k : characterLattice B.S)) =
          RelativeRoot.indivisiblePositiveRoots B.i ν →
        ∃ e : (∏ᶜ fun k => (N (some (a k))).group).X ≅ V.X,
          e.hom ≫ j.hom.hom =
            RelativeRoot.orderedMultiplication (fun k => (φ (some (a k))).hom) := by
  classical
  obtain ⟨hdvr, hhens, hsep⟩ := fixedFieldIntegers_strictHenselian F
  let := hdvr
  let := hhens
  let := hsep
  have : IsAlgClosed (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
    (fixedFieldResidueIsAlgClosure F).isAlgClosed
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  obtain ⟨n₀, a₀, ha₀i, ha₀⟩ := B.exists_indivisiblePositiveRoots_injective_enumeration ν
  have ha₀i' : Function.Injective (fun k => (a₀ k : characterLattice B.S)) :=
    fun k l h => ha₀i (Subtype.ext h)
  obtain ⟨U, jU, H₀, j₀, e₀, hUrep, hUcl, -, -, hUu, -, hfac₀, he₀⟩ :=
    RelativeRoot.dynamicRootOrderedProduct (inertiaFixedField F) H B.isConnectedReductive B.S
      B.i B.isMaximalSplitTorus ν n₀ _ ha₀i' ha₀
  have : IsClosedImmersion jU.hom.hom.left := hUcl
  -- the rational points of `U` lie in the span of the positive root groups
  have hUspan : ∀ g ∈ (rationalPoints.map jU).range,
      g ∈ B.rootGroupSpan (positiveRelativeRoots B.i ν) := by
    rintro _ ⟨u, rfl⟩
    have hu : rationalPoints.map jU u =
        RelativeRoot.orderedPoints j₀
          (RelativeRoot.finiteProductPointsEquiv H₀ _ (u ≫ e₀.inv)) := by
      rw [← RelativeRoot.comp_orderedMultiplication, ← he₀]
      simp only [rationalPoints.map_apply, Category.assoc, Iso.inv_hom_id_assoc]
    rw [hu]
    refine (B.rootGroupSpan (positiveRelativeRoots B.i ν)).list_prod_mem fun g hg => ?_
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hg
    have hk : (a₀ k : characterLattice B.S) ∈ positiveRelativeRoots B.i ν := by
      have h1 : (a₀ k : characterLattice B.S) ∈ RelativeRoot.indivisiblePositiveRoots B.i ν := by
        rw [← ha₀]
        exact ⟨k, rfl⟩
      exact ⟨h1.1.1, h1.2⟩
    refine le_iSup₂_of_le (f := fun b (_ : b ∈ positiveRelativeRoots B.i ν) => B.rootGroup b)
      _ hk le_rfl ?_
    change _ ∈ (RelativeRoot.subgroup B.i (a₀ k)).carrier (Over.mk (𝟙 _))
    rw [← (hfac₀ k).1.2]
    exact SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩
  -- the claim for each ordering
  have hclaim : ∀ (n : ℕ) (a : Fin n → relativeRoots B.i), Function.Injective a →
      Set.range (fun k => (a k : characterLattice B.S)) =
        RelativeRoot.indivisiblePositiveRoots B.i ν →
      Smooth (closureModel M jU).group.X.hom ∧
        ∃ e : (∏ᶜ fun k => (N (some (a k))).group).X ≅ (closureModel M jU).group.X,
          e.hom ≫ (closureModelHom M jU).hom.hom.hom =
            RelativeRoot.orderedMultiplication fun k => (φ (some (a k))).hom := by
    intro n a hai ha
    have hai' : Function.Injective (fun k => (a k : characterLattice B.S)) :=
      fun k l h => hai (Subtype.ext h)
    obtain ⟨U', jU', H', j', e', hrep', -, -, -, -, -, hfac', he'⟩ :=
      RelativeRoot.dynamicRootOrderedProduct (inertiaFixedField F) H B.isConnectedReductive B.S
        B.i B.isMaximalSplitTorus ν n _ hai' ha
    let f := hrep'.isoOfIsRepresentedBy hUrep
    have hf : f.hom ≫ jU = jU' :=
      SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp hrep' hUrep
    let g : ∀ k, A.genericGroup (some (a k)) ≅ H' k := fun k =>
      (A.rootModel (a k)).isRootSubgroup.isoOfIsRepresentedBy (hfac' k).1
    have hg : ∀ k, (g k).hom ≫ j' k = A.genericMap (some (a k)) := fun k =>
      SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp
        (A.rootModel (a k)).isRootSubgroup (hfac' k).1
    let P := (Grp.forget (Over (Spec (CommRingCat.of (inertiaFixedField F))))).mapIso
      (CategoryTheory.Limits.Pi.mapIso g)
    let eK := P ≪≫ e' ≪≫
      (Grp.forget (Over (Spec (CommRingCat.of (inertiaFixedField F))))).mapIso f
    have heK : eK.hom ≫ jU.hom.hom =
        RelativeRoot.orderedMultiplication (fun k => A.genericMap (some (a k))) := by
      have hmap := RelativeRoot.orderedMultiplication_map
        (fun k => A.genericMap (some (a k))) j' (𝟙 H) (fun k => (g k).hom)
        (fun k => by rw [Category.comp_id, hg k])
      have hfj : f.hom.hom.hom ≫ jU.hom.hom = jU'.hom.hom := by
        rw [← Grp.comp_hom_hom, hf]
      change RelativeRoot.productFactorMap (fun k => (g k).hom) ≫ e'.hom ≫
          f.hom.hom.hom ≫ jU.hom.hom = _
      rw [hfj, he', hmap]
      simp
    -- the open cell and the tail immersion
    obtain ⟨nneg, aneg, hanegi, haneg⟩ :=
      B.exists_indivisiblePositiveRoots_injective_enumeration (-ν)
    have hcell := hA ν hν nneg n aneg a hanegi haneg hai ha
    have hopen := A.isOpenImmersion_minimalCongruentCell hT hrep hN₀pts ν hν aneg a haneg ha
      hcell r M hM hpts
      (fun j => N (TorusRootModelFamilyData.orderedIntegralIndex aneg a j))
      (fun j => hNs _) (fun j => hNpts _)
      (fun j => φ (TorusRootModelFamilyData.orderedIntegralIndex aneg a j))
    have : IsImmersion (RelativeRoot.orderedMultiplication (fun j =>
        (φ (TorusRootModelFamilyData.orderedIntegralIndex aneg a j)).hom)).left := by
      have := hopen
      infer_instance
    have himm : IsImmersion (RelativeRoot.orderedMultiplication fun k =>
        (φ (some (a k))).hom).left :=
      isImmersion_orderedMultiplication_tail (fun o => (N o).group)
        (TorusRootModelFamilyData.orderedIntegralIndex aneg a) (fun k => some (a k))
        (fun o => (φ o).hom)
        (fun k => OrderedFixerFactorizationProof.orderedIntegralIndex_natAdd_succ aneg a k)
    -- integral points of `M` in `U(K)` are ordered products of factor points
    have hpts' : ∀ y ∈ M.integralPoints, y ∈ (rationalPoints.map jU).range →
        ∃ w : ∀ k, rationalPoints (A.genericGroup (some (a k))),
          (∀ k, w k ∈ (N (some (a k))).integralPoints) ∧
            (List.ofFn fun k => rationalPoints.map (A.genericMap (some (a k))) (w k)).prod =
              y := by
      intro y hyM hyU
      rw [hpts] at hyM
      have hyf := mem_rootFiltrationSpan_of_mem_minimalCongruentMoyPrasad B hT x r ν hν
        (hUspan y hyU) hyM
      obtain ⟨u, hu, hprod⟩ := B.exists_orderedBlocks_of_mem_rootFiltrationSpan x r ν a ha hyf
      have hlift : ∀ k, ∃ w ∈ (N (some (a k))).integralPoints,
          rationalPoints.map (A.genericMap (some (a k))) w = u k := by
        intro k
        have h1 : u k ∈ B.minimalCongruentFactorSet hT x r (some (a k)) := hu k
        rw [← hNpts] at h1
        exact Subgroup.mem_map.mp h1
      choose w hw hwu using hlift
      refine ⟨w, hw, ?_⟩
      rw [← hprod]
      exact congrArg List.prod (congrArg List.ofFn (funext hwu))
    exact IntegralModel.smooth_closureModel_and_exists_orderedMultiplication_iso M jU
      (fun k => A.genericMap (some (a k))) eK heK (fun k => N (some (a k))) (fun k => hNs _)
      (fun k => φ (some (a k))) hpts'
  refine ⟨(closureModel M jU).group, (closureModelHom M jU).hom,
    (closureModelHom_isSchematicClosure M jU).1, (hclaim n₀ a₀ ha₀i ha₀).1,
    IntegralModel.isUnipotent_closureModel_genericFibre M jU hUu,
    IntegralModel.isUnipotent_specialFibre_closureModel M (CommGroupScheme.groupHom ν ≫ B.i) hM
      (fun t ht y hy => by
        rw [hpts] at hy ⊢
        exact cocharacter_conj_mem_minimalCongruentMoyPrasad B hT x ν r t ht y hy)
      jU (le_of_eq hUrep.2), fun n a hai ha => (hclaim n a hai ha).2⟩

end Family

end Langlands.BruhatTits.IntegralModels
