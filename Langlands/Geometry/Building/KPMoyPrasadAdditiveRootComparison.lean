import Langlands.Geometry.Building.KPMoyPrasadRootComparisonCommon
import Langlands.Geometry.Building.KPMoyPrasadVectorEvaluation
import Langlands.Geometry.Building.UnramifiedRootVectorLattice
import Langlands.Geometry.Building.UnramifiedRootBlockCoordinates
import Langlands.Geometry.Building.HeisenbergRootVectorLie
import Langlands.BruhatTits.IntegralModels.RootFiltrationCongruence

/-! # The specified Moy–Prasad comparison on an additive root group -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal Matrix
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096

namespace Langlands.Geometry.Building.MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H) (hT : IsTorus B.centralizer.Z) (x : B.Apartment)

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F
local notation "V" => VectorGroup.groupScheme (CommRingCat.of K)

private theorem exists_standardRootCoordinates (a : B.IndivisibleRoot)
    (ha : HasNoHigherRoots B.i a.1.val) :
    ∃ (d : ℕ) (j : V d ⟶ H) (hj : (subgroup B.i a.1.val).IsRepresentedBy j),
      IsWeightVectorCoordinates (subgroupAction B.i a.1.val j hj) a.1.val
        (VectorGroup.coordinates (CommRingCat.of K) d) := by
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  let hS := B.isMaximalSplitTorus.1.1
  obtain ⟨U, q, hq, _, _, _⟩ := subgroup_has_smooth_closed_representative
    hS B.i a.1.val a.1.property.1
  obtain ⟨d, e, he⟩ := exists_weightVectorCoordinates_of_noHigherRoots
    hS B.i a.1.property.1 ha hq
  let E := vectorGroupIso e he.1
  let j := E.inv ≫ q
  have : Mono q.hom.hom := hq.1
  have hj : (subgroup B.i a.1.val).IsRepresentedBy j := by
    refine ⟨?_, (SubgroupFunctor.range_iso_comp E.symm q).trans hq.2⟩
    change Mono ((E.inv ≫ q).hom.hom)
    rw [Grp.comp_hom_hom]
    infer_instance
  refine ⟨d, j, hj, VectorGroup.isNaturalVectorCoordinates, ?_⟩
  intro T t g
  have hcoord (z : T ⟶ (V d).X) :
      e T (z ≫ E.inv.hom.hom) = VectorGroup.coordinates (CommRingCat.of K) d T z := by
    rw [← coordinates_comp_vectorGroupIso_hom e he.1, Category.assoc]
    change VectorGroup.coordinates (CommRingCat.of K) d T
      (z ≫ (E.inv ≫ E.hom).hom.hom) = _
    rw [Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  rw [← hcoord, ← hcoord]
  have hact :
      (subgroupAction B.i a.1.val j hj).act t g ≫ E.inv.hom.hom =
        (subgroupAction B.i a.1.val q hq).act t (g ≫ E.inv.hom.hom) := by
    apply (cancel_mono q.hom.hom).mp
    rw [Category.assoc, ← Grp.comp_hom_hom, subgroupAction_act_comp,
      subgroupAction_act_comp, Category.assoc, ← Grp.comp_hom_hom]
  rw [hact]
  exact he.2 T t _

private theorem filtrationBlock_eq_filtration_of_nonmultipliable (a : B.IndivisibleRoot)
    (ha : 2 • a.1.val ∉ relativeRoots B.i) (t : ℝ) :
    B.apartment.filtrationBlock x (fun _ => t) a.1 =
      (B.apartment.filtration x a.1.val t : Set (rationalPoints H)) := by
  rw [KPApartmentData.filtrationBlock, B.apartment.doubleFiltration_of_not_mem x a.1.val t ha,
    Subgroup.coe_bot, Set.mul_singleton]
  simp

private theorem rootBlockSubgroup_eq_filtration_of_nonmultipliable (a : B.IndivisibleRoot)
    (ha : 2 • a.1.val ∉ relativeRoots B.i) (t : ℝ≥0) :
    B.rootBlockSubgroup x t a.1 = B.apartment.filtration x a.1.val t := by
  unfold rootBlockSubgroup
  rw [B.filtrationBlock_eq_filtration_of_nonmultipliable x a ha, Subgroup.closure_eq]

/-- The shift of the additive root lattice models gives an admissible congruence
presentation at any two depths on a root block without a doubled root. -/
theorem exists_congruenceData_of_nonmultipliable (a : B.IndivisibleRoot)
    (ha : 2 • a.1.val ∉ relativeRoots B.i) (hhigh : HasNoHigherRoots B.i a.1.val)
    (r s : ℝ≥0) {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom]
    {j : U ⟶ H} (hj : (subgroup B.i a.1.val).IsRepresentedBy j) :
    Nonempty (B.MoyPrasadRootCongruenceData x a r s j) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((s : ℝ) - (r : ℝ))
  let n : ℕ+ := ⟨N + 1, Nat.succ_pos _⟩
  have hbound : (s : ℝ) ≤ (r : ℝ) + (n : ℕ) := by
    change (s : ℝ) ≤ (r : ℝ) + ((N + 1 : ℕ) : ℝ)
    push_cast
    linarith
  obtain ⟨P, hP, _, hPpts, hPc⟩ :=
    exists_unramifiedRootModel_congruence_of_noHigherRoots B x a.1 hhigh j hj
      ((r : ℝ) - (n : ℕ))
  obtain ⟨Q, hQ, _, hQpts, hQc⟩ :=
    exists_unramifiedRootModel_congruence_of_noHigherRoots B x a.1 hhigh j hj
      ((s : ℝ) - (n : ℕ))
  have hs : (P.congruenceSubgroupAt n).map (rationalPoints.map j) =
      B.rootBlockSubgroup x r a.1 := by
    rw [hPc, B.rootBlockSubgroup_eq_filtration_of_nonmultipliable x a ha, sub_add_cancel]
  have ht : (Q.congruenceSubgroupAt n).map (rationalPoints.map j) =
      B.rootBlockSubgroup x s a.1 := by
    rw [hQc, B.rootBlockSubgroup_eq_filtration_of_nonmultipliable x a ha, sub_add_cancel]
  have hd : (P.congruenceSubgroupAt (n + n)).map (rationalPoints.map j) =
      B.rootBlockSubgroup x (r + ((n : ℕ) : ℝ≥0)) a.1 := by
    rw [hPc, B.rootBlockSubgroup_eq_filtration_of_nonmultipliable x a ha, PNat.add_coe]
    congr 1
    push_cast
    ring
  have hle : P.lieLatticeAt (n + n) ≤ Q.lieLatticeAt n := by
    let : IsDiscreteValuationRing O := (fixedFieldIntegers_strictHenselian F).1
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    have hPs := IntegralModel.dilatationStructure.2 O K U P π hπ hP (n + n)
    rw [P.congruenceModel_coe_pnat] at hPs
    have hpts : (P.positiveCongruenceModel hπ (n + n)).integralPoints.map (rationalPoints.map j) ≤
        (Q.positiveCongruenceModel hπ n).integralPoints.map (rationalPoints.map j) := by
      rw [P.integralPoints_positiveCongruenceModel hπ, Q.integralPoints_positiveCongruenceModel hπ,
        hd, ht, B.rootBlockSubgroup_eq_filtration_of_nonmultipliable x a ha,
        B.rootBlockSubgroup_eq_filtration_of_nonmultipliable x a ha]
      apply B.apartment.filtration_antitone
      simpa only [NNReal.coe_add, NNReal.coe_natCast] using hbound
    have hl := compare_lie_images_of_integralPoints_le hj.1 (𝟙 U) (Category.id_comp j) hPs.1 hpts
    rw [P.positiveCongruenceModel_lieLattice hπ, Q.positiveCongruenceModel_lieLattice hπ] at hl
    intro X hX
    obtain ⟨Y, hY, heq⟩ := hl (Submodule.mem_map_of_mem hX)
    have hinj : Function.Injective (GenericLie.map O j) :=
      fun _ _ h => Additive.toMul.injective (lieKernelTarget_injective j K hj.1
        (congrArg Additive.toMul h))
    exact hinj heq ▸ hY
  exact ⟨⟨n, hbound, P, Q, hP, hQ,
    by rw [hPpts, B.filtrationBlock_eq_filtration_of_nonmultipliable x a ha],
    by rw [hQpts, B.filtrationBlock_eq_filtration_of_nonmultipliable x a ha],
    hs, ht, hle⟩⟩

private noncomputable def standardVectorPointLie (d : ℕ) :
    Additive (rationalPoints (V d)) ≃+ GenericLie O (V d) :=
  (VectorGroup.sectionCoordinates (CommRingCat.of K) d).toAdditive.trans
    (vectorLieCoordinates (VectorGroup.coordinates (CommRingCat.of K) d)
      VectorGroup.isNaturalVectorCoordinates (CommAlgCat.of K K)).symm.toAddEquiv

set_option backward.isDefEq.respectTransparency true in
private theorem standardVectorPointLie_coordinates (d : ℕ) (g : rationalPoints (V d)) :
    vectorLieCoordinates (VectorGroup.coordinates (CommRingCat.of K) d)
      VectorGroup.isNaturalVectorCoordinates (CommAlgCat.of K K)
      (standardVectorPointLie (F := F) d (Additive.ofMul g)) =
      (VectorGroup.sectionCoordinates (CommRingCat.of K) d g).toAdd := by
  let e := vectorLieCoordinates (VectorGroup.coordinates (CommRingCat.of K) d)
    VectorGroup.isNaturalVectorCoordinates (CommAlgCat.of K K)
  let v := (VectorGroup.sectionCoordinates (CommRingCat.of K) d g).toAdd
  change e (e.symm v) = v
  exact e.apply_symm_apply v

private theorem standardVectorPointLie_map_eq_rootVectorLie [Smooth H.X.hom]
    (a : B.IndivisibleRoot) (hhigh : HasNoHigherRoots B.i a.1.val) {d : ℕ}
    {j : V d ⟶ H} (hj : (subgroup B.i a.1.val).IsRepresentedBy j)
    (he : IsWeightVectorCoordinates (subgroupAction B.i a.1.val j hj) a.1.val
      (VectorGroup.coordinates (CommRingCat.of K) d)) (g : rationalPoints (V d)) :
    GenericLie.map O j (standardVectorPointLie (F := F) d (Additive.ofMul g)) =
      rootVectorLie B.i B.isMaximalSplitTorus.1.1 a.1.property.1 hhigh O (rationalPoints.map j g) := by
  let hS := B.isMaximalSplitTorus.1.1
  let e := representedRootLieEquiv hS B.i a.1.property.1 hhigh hj
  let w := rootPointLieEquiv hS B.i a.1.property.1 hhigh (Additive.ofMul (hj.pointsEquiv _ g))
  let Z : GenericLie O (V d) := e.symm w
  have hZ : standardVectorPointLie (F := F) d (Additive.ofMul g) = Z := by
    apply (vectorLieCoordinates (VectorGroup.coordinates (CommRingCat.of K) d)
      VectorGroup.isNaturalVectorCoordinates (CommAlgCat.of K K)).injective
    refine (standardVectorPointLie_coordinates d g).trans ?_
    exact (vectorLieCoordinates_representedRootLieEquiv_symm_rootPointLieEquiv
      hS B.i a.1.property.1 hhigh hj he g).symm
  exact (congrArg (GenericLie.map O j) hZ).trans
    (map_representedRootLie_eq_rootVectorLie B.i hS a.1.property.1 hhigh hj O g)

private theorem standardVectorPointLie_mem (d : ℕ)
    (C : (Matrix (Fin d) (Fin d) K)ˣ) (g : rationalPoints (V d)) :
    standardVectorPointLie (F := F) d (Additive.ofMul g) ∈ (IntegralModel.matrixVector O K d C).lieLattice ↔
      g ∈ (IntegralModel.matrixVector O K d C).integralPoints := by
  rw [IntegralModel.matrixVector_mem_lieLattice_iff, IntegralModel.matrixVector_mem_integralPoints,
    standardVectorPointLie_coordinates]

private theorem exists_matrixRootModel (a : B.IndivisibleRoot)
    (ha : HasNoHigherRoots B.i a.1.val) {d : ℕ}
    {j : V d ⟶ H} (hj : (subgroup B.i a.1.val).IsRepresentedBy j)
    (he : IsWeightVectorCoordinates (subgroupAction B.i a.1.val j hj) a.1.val
      (VectorGroup.coordinates (CommRingCat.of K) d)) (t : ℝ) :
    ∃ C : (Matrix (Fin d) (Fin d) K)ˣ,
      (IntegralModel.matrixVector O K d C).integralPoints.map (rationalPoints.map j) =
        B.apartment.filtration x a.1.val t := by
  obtain ⟨C, hC⟩ := B.exists_vectorRootCoordinateLattice a.1 ha hj he x t
  refine ⟨C, le_antisymm ?_ ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact (hC g).2 ((IntegralModel.matrixVector_mem_integralPoints O K d C g).1 hg)
  · intro g hg
    let g₀ : rootGroupPoints B.i a.1.val :=
      ⟨g, B.filtration_le_rootGroup x a.1.val t hg⟩
    let z := (hj.pointsEquiv (Over.mk (𝟙 _))).symm g₀
    have hz : rationalPoints.map j z = g := hj.pointsEquiv_symm_comp g₀
    refine ⟨z, (IntegralModel.matrixVector_mem_integralPoints O K d C z).2 ?_, hz⟩
    exact (hC z).1 (hz.symm ▸ hg)

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 2600000 in
private theorem isMoyPrasadRootHom_of_standardVector
    (a : B.IndivisibleRoot) (ha : 2 • a.1.val ∉ relativeRoots B.i)
    (hhigh : HasNoHigherRoots B.i a.1.val) {r s : ℝ≥0} {d : ℕ}
    {j : V d ⟶ H} (hj : (subgroup B.i a.1.val).IsRepresentedBy j)
    (he : IsWeightVectorCoordinates (subgroupAction B.i a.1.val j hj) a.1.val
      (VectorGroup.coordinates (CommRingCat.of K) d))
    (σ : B.rootBlockSubgroup x r a.1 → rationalPoints (V d))
    (hσ : ∀ g, rationalPoints.map j (σ g) = g.val)
    (θ : B.rootBlockSubgroup x r a.1 → B.moyPrasadRootBlockLie hT x a r)
    (hθ : ∀ g, (θ g).val = GenericLie.map O j
      (standardVectorPointLie (F := F) d (Additive.ofMul (σ g))))
    (φ : B.MoyPrasadRootHom hT x a r s)
    (hvalue : ∀ g, φ g = Multiplicative.ofAdd (QuotientAddGroup.mk (θ g))) :
    B.IsMoyPrasadRootHom hT x a φ := by
  have hjinj : Function.Injective (rationalPoints.map j) :=
    fun _ _ h => hj.1.right_cancellation _ _ h
  refine ⟨?_, fun h => (ha h).elim⟩
  intro U _ k hk D
  refine ⟨(D.lie_images B hT x hk).1, (D.lie_images B hT x hk).2, ?_⟩
  obtain ⟨A, hA⟩ := B.exists_matrixRootModel x a hhigh hj he ((r : ℝ) - (D.n : ℕ))
  have hpts : (IntegralModel.matrixVector O K d A).integralPoints.map (rationalPoints.map j) =
      D.source.integralPoints.map (rationalPoints.map k) := by
    apply SetLike.coe_injective
    rw [hA, D.source_points, B.filtrationBlock_eq_filtration_of_nonmultipliable x a ha]
  apply D.commutes_of_model_evaluation B hT x hk hj _
    (IntegralModel.matrixVector_isSmooth O K d A) hpts φ
  intro g g' hg'
  let : IsDiscreteValuationRing O := (fixedFieldIntegers_strictHenselian F).1
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hb : IsLocalRing.maximalIdeal O ^ (D.n : ℕ) = Ideal.span {π ^ (D.n : ℕ)} := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ, Ideal.span_singleton_pow]
  obtain ⟨X, hX, hcoord⟩ := IntegralModel.matrixVector_congruenceLieHom_eq_mk_of_principal A
    (congruenceLevel_le_double D.n) (congruenceDoubleLevel_bound D.n) _ hb g
  have heq : X.val = standardVectorPointLie (F := F) d (Additive.ofMul (σ g')) := by
    have hσ' : σ g' = g.val := hjinj ((hσ g').trans hg')
    rw [hσ']
    apply (vectorLieCoordinates (VectorGroup.coordinates (CommRingCat.of K) d)
      VectorGroup.isNaturalVectorCoordinates (CommAlgCat.of K K)).injective
    exact hcoord.trans (standardVectorPointLie_coordinates d g.val).symm
  refine ⟨X, θ g', ?_, hX, hvalue g'⟩
  rw [hθ, heq]

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1800000 in
private theorem exists_standardVector_blockCoordinate (a : B.IndivisibleRoot) (r s : ℝ≥0)
    {d : ℕ} {j : V d ⟶ H} (hj : (subgroup B.i a.1.val).IsRepresentedBy j)
    (C E : (Matrix (Fin d) (Fin d) K)ˣ)
    (hPr : (IntegralModel.matrixVector O K d C).integralPoints.map (rationalPoints.map j) =
      B.rootBlockSubgroup x r a.1)
    (hQs : (IntegralModel.matrixVector O K d E).integralPoints.map (rationalPoints.map j) =
      B.rootBlockSubgroup x s a.1) :
    ∃ (σ : B.rootBlockSubgroup x r a.1 → rationalPoints (V d))
      (θ : B.rootBlockSubgroup x r a.1 → B.moyPrasadRootBlockLie hT x a r),
      (∀ g, rationalPoints.map j (σ g) = g.val) ∧
      (∀ g, (θ g).val = GenericLie.map O j
        (standardVectorPointLie (F := F) d (Additive.ofMul (σ g)))) ∧
      (∀ g h, (θ (g * h) : GenericLie O H) = (θ g : GenericLie O H) + θ h) ∧
      Function.Surjective θ ∧
      (∀ g, (θ g : GenericLie O H) ∈ B.moyPrasadRootBlockLie hT x a s ↔
        (g : rationalPoints H) ∈ B.rootBlockSubgroup x s a.1) := by
  let P := IntegralModel.matrixVector O K d C
  let Q := IntegralModel.matrixVector O K d E
  let J := GenericLie.map O j
  have hJ : Function.Injective J := fun _ _ h =>
    Additive.toMul.injective (lieKernelTarget_injective j K hj.1 (congrArg Additive.toMul h))
  have hmapP := B.map_lieLattice_eq_moyPrasadRootBlockLie hT x a r hj P
    (IntegralModel.matrixVector_isSmooth O K d C) hPr
  have hmapQ := B.map_lieLattice_eq_moyPrasadRootBlockLie hT x a s hj Q
    (IntegralModel.matrixVector_isSmooth O K d E) hQs
  let z := (hj.pointsEquiv (Over.mk (𝟙 _))).symm
  let b : B.rootBlockSubgroup x r a.1 →* rootGroupPoints B.i a.1.val :=
    Subgroup.inclusion (by
      rw [← hPr]
      rintro _ ⟨z, _, rfl⟩
      exact (hj.pointsEquiv _ z).property)
  let σ := z.toMonoidHom.comp b
  have hσ (g : B.rootBlockSubgroup x r a.1) : rationalPoints.map j (σ g) = g :=
    hj.pointsEquiv_symm_comp (b g)
  have hjinj : Function.Injective (rationalPoints.map j) :=
    fun _ _ h => hj.1.right_cancellation _ _ h
  have hmem {M : IntegralModel O K (V d)} {t : ℝ≥0}
      (hM : M.integralPoints.map (rationalPoints.map j) = B.rootBlockSubgroup x t a.1)
      (g : B.rootBlockSubgroup x r a.1) :
      σ g ∈ M.integralPoints ↔ (g : rationalPoints H) ∈ B.rootBlockSubgroup x t a.1 := by
    rw [← hM, ← hσ g, Subgroup.mem_map_iff_mem hjinj]
  let L := standardVectorPointLie (F := F) d
  let θ (g : B.rootBlockSubgroup x r a.1) : B.moyPrasadRootBlockLie hT x a r :=
    ⟨J (L (Additive.ofMul (σ g))), by
      rw [← hmapP]
      exact Submodule.mem_map_of_mem ((standardVectorPointLie_mem d C _).2 ((hmem hPr g).2 g.2))⟩
  have hadd (g h : B.rootBlockSubgroup x r a.1) :
      (θ (g * h) : GenericLie O H) = (θ g : GenericLie O H) + θ h := by
    change J (L (Additive.ofMul (σ (g * h)))) =
      J (L (Additive.ofMul (σ g))) + J (L (Additive.ofMul (σ h)))
    rw [map_mul, ofMul_mul, map_add, map_add]
  have hsurj : Function.Surjective θ := by
    intro X
    have hX : (X : GenericLie O H) ∈ (IntegralModel.matrixVector O K d C).lieLattice.map J :=
      (SetLike.ext_iff.mp hmapP (X : GenericLie O H)).2 X.property
    obtain ⟨Y, hY, heq⟩ := hX
    let g := Additive.toMul (L.symm Y)
    have hg : g ∈ P.integralPoints := (standardVectorPointLie_mem d C g).1
      (by change L (L.symm Y) ∈ P.lieLattice; rw [L.apply_symm_apply]; exact hY)
    let g' : B.rootBlockSubgroup x r a.1 :=
      ⟨rationalPoints.map j g, hPr ▸ Subgroup.mem_map_of_mem _ hg⟩
    have hg' : σ g' = g := hjinj (hσ g')
    refine ⟨g', Subtype.ext ?_⟩
    change J (L (Additive.ofMul (σ g'))) = X.val
    rw [hg', show Additive.ofMul g = L.symm Y from rfl, L.apply_symm_apply]
    exact heq
  have hker (g : B.rootBlockSubgroup x r a.1) :
      (θ g : GenericLie O H) ∈ B.moyPrasadRootBlockLie hT x a s ↔
        (g : rationalPoints H) ∈ B.rootBlockSubgroup x s a.1 := by
    change J (L (Additive.ofMul (σ g))) ∈ B.moyPrasadRootBlockLie hT x a s ↔ _
    rw [← hmapQ]
    have hiff (X : GenericLie O (V d)) : J X ∈ Q.lieLattice.map J ↔ X ∈ Q.lieLattice := by
      constructor
      · rintro ⟨Y, hY, heq⟩
        exact hJ heq ▸ hY
      · exact Submodule.mem_map_of_mem
    rw [hiff, standardVectorPointLie_mem]
    exact hmem hQs g
  exact ⟨σ, θ, hσ, fun _ => rfl, hadd, hsurj, hker⟩

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1200000 in
private theorem exists_moyPrasadRootHom_with_vectorValue [Smooth H.X.hom]
    (a : B.IndivisibleRoot) (ha : 2 • a.1.val ∉ relativeRoots B.i)
    (hhigh : HasNoHigherRoots B.i a.1.val) (r s : ℝ≥0) :
    ∃ φ : B.MoyPrasadRootHom hT x a r s,
      (B.IsMoyPrasadRootHom hT x a φ ∧ Function.Surjective φ ∧
        φ.ker = (B.rootBlockSubgroup x s a.1).subgroupOf (B.rootBlockSubgroup x r a.1) ∧
        ∀ ψ : B.MoyPrasadRootHom hT x a r s, B.IsMoyPrasadRootHom hT x a ψ → ψ = φ) ∧
      ∀ g : B.rootBlockSubgroup x r a.1, ∃ X : B.moyPrasadRootBlockLie hT x a r,
        (X : GenericLie O H) =
          rootVectorLie B.i B.isMaximalSplitTorus.1.1 a.1.property.1 hhigh O g.val ∧
        φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) := by
  obtain ⟨d, j, hj, he⟩ := B.exists_standardRootCoordinates a hhigh
  obtain ⟨C, hC⟩ := B.exists_matrixRootModel x a hhigh hj he r
  obtain ⟨E, hE⟩ := B.exists_matrixRootModel x a hhigh hj he s
  have hPr := hC.trans (B.rootBlockSubgroup_eq_filtration_of_nonmultipliable x a ha r).symm
  have hQs := hE.trans (B.rootBlockSubgroup_eq_filtration_of_nonmultipliable x a ha s).symm
  obtain ⟨σ, θ, hσ, hθ, hadd, hsurj, hker⟩ :=
    B.exists_standardVector_blockCoordinate hT x a r s hj C E hPr hQs
  have hdefect (g h : B.rootBlockSubgroup x r a.1) :
      (θ (g * h) : GenericLie O H) - ((θ g : GenericLie O H) + θ h) ∈
        (B.moyPrasadRootBlockLie hT x a s).toAddSubgroup := by
    rw [hadd, sub_self]
    exact AddSubgroup.zero_mem _
  let L := (B.moyPrasadRootBlockLie hT x a r).toAddSubgroup
  let M := (B.moyPrasadRootBlockLie hT x a s).toAddSubgroup
  let φ : B.MoyPrasadRootHom hT x a r s :=
    MoyPrasadHom.ofCoordinate (L := L) (M := M) θ hdefect
  have hφ : B.IsMoyPrasadRootHom hT x a φ :=
    B.isMoyPrasadRootHom_of_standardVector hT x a ha hhigh hj he σ hσ θ hθ φ (fun _ => rfl)
  obtain ⟨D⟩ := B.exists_congruenceData_of_nonmultipliable x a ha hhigh r s hj
  refine ⟨φ, ⟨hφ, ?_, ?_, ?_⟩, ?_⟩
  · exact MoyPrasadHom.ofCoordinate_surjective (L := L) (M := M) θ hdefect hsurj
  · exact MoyPrasadHom.ofCoordinate_ker (L := L) (M := M) (Q := B.rootBlockSubgroup x s a.1)
      θ hdefect hker
  · intro ψ hψ
    exact D.comparison_unique B hT x hj (φ := φ) (ψ := ψ) hφ hψ
  · intro g
    refine ⟨θ g, (hθ g).trans ?_, rfl⟩
    exact (B.standardVectorPointLie_map_eq_rootVectorLie a hhigh hj he (σ g)).trans
      (congrArg (rootVectorLie B.i B.isMaximalSplitTorus.1.1 a.1.property.1 hhigh O) (hσ g))

/-- The point-to-tangent coordinate on an additive root induces the specified
comparison for every smooth congruence presentation. -/
theorem exists_moyPrasadRootHom_of_nonmultipliable (a : B.IndivisibleRoot)
    (ha : 2 • a.1.val ∉ relativeRoots B.i) (r s : ℝ≥0) :
    ∃ φ : B.MoyPrasadRootHom hT x a r s,
      B.IsMoyPrasadRootHom hT x a φ ∧ Function.Surjective φ ∧
      φ.ker = (B.rootBlockSubgroup x s a.1).subgroupOf (B.rootBlockSubgroup x r a.1) ∧
      ∀ ψ : B.MoyPrasadRootHom hT x a r s, B.IsMoyPrasadRootHom hT x a ψ → ψ = φ := by
  let : Smooth H.X.hom := B.isConnectedReductive.smooth
  have ha' : (2 : ℤ) • a.1.val ∉ relativeRoots B.i := by
    rwa [two_zsmul, ← two_nsmul]
  have hhigh := B.hasOppositeFactorPairs.hasNoHigherRoots_of_two_not_mem B.i
    B.isMaximalSplitTorus.1.1 ha'
  obtain ⟨φ, hφ, _⟩ := B.exists_moyPrasadRootHom_with_vectorValue hT x a ha hhigh r s
  exact ⟨φ, hφ⟩

/-- The value of the specified comparison on an additive root is the class
of its intrinsic root vector. -/
theorem moyPrasadRootHom_apply_of_nonmultipliable [Smooth H.X.hom] (a : B.IndivisibleRoot)
    (ha : 2 • a.1.val ∉ relativeRoots B.i) (hhigh : HasNoHigherRoots B.i a.1.val)
    {r s : ℝ≥0} {φ : B.MoyPrasadRootHom hT x a r s}
    (hφ : B.IsMoyPrasadRootHom hT x a φ) (g : B.rootBlockSubgroup x r a.1) :
    ∃ X : B.moyPrasadRootBlockLie hT x a r,
      (X : GenericLie O H) =
        rootVectorLie B.i B.isMaximalSplitTorus.1.1 a.1.property.1 hhigh O g.val ∧
      φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) := by
  obtain ⟨ψ, hψ, hval⟩ := B.exists_moyPrasadRootHom_with_vectorValue hT x a ha hhigh r s
  rw [hψ.2.2.2 φ hφ]
  exact hval g

end Langlands.Geometry.Building.MaximalUnramified.BuildingData
