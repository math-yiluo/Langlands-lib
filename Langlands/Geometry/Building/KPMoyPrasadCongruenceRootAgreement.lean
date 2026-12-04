import Langlands.BruhatTits.IntegralModels.MultipliableRootBlockModels
import Langlands.BruhatTits.IntegralModels.RootFiltrationCongruence
import Langlands.Geometry.Building.KPMoyPrasadProductGeneration
import Langlands.Geometry.Building.KPUnramifiedMoyPrasadAssemblyProof
import Langlands.Geometry.Building.MoyPrasadRootSeparation
import Langlands.GroupScheme.Dilatation.StructureProof
import Langlands.GroupScheme.IntegralModel.CongruenceLieFunctorialityProof
import Langlands.GroupScheme.IntegralModel.CongruenceModelLieLatticeProof
import Langlands.GroupScheme.IntegralModel.FixedFieldExtension

/-! # Agreement of the product and congruence comparisons on root blocks -/

noncomputable section


universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.IntegralModel Langlands.GroupScheme.RelativeRoot
open Langlands.BruhatTits.IntegralModels Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

set_option maxRecDepth 1024 in
/-- The value of the truncated congruence comparison on a representative of the
original congruence–Lie value. -/
theorem MoyPrasadHom.ofTruncatedCongruenceLieHom_eq_mk
    {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
    {N M : IntegralModel R K H} (hN : N.IsSmooth) {n m : ℕ+} (hnm : n ≤ m)
    (hm : (m : ℕ) ≤ 2 * (n : ℕ)) (hL : N.lieLatticeAt m ≤ M.lieLatticeAt n)
    {J : Subgroup (rationalPoints H)} {Lr Ls : Submodule R (GenericLie R H)}
    (hJ : J = N.congruenceSubgroupAt n) (hr : Lr = N.lieLatticeAt n)
    (hs : Ls = M.lieLatticeAt n) {g : J} {a : N.congruenceSubgroupAt n}
    {Y : Lr.toAddSubgroup} {X : N.lieLatticeAt n}
    (ha : a.val = g.val) (hX : X.val = Y.val)
    (h : N.congruenceLieHom hN hnm hm a = Multiplicative.ofAdd (Submodule.Quotient.mk X)) :
    MoyPrasadHom.ofTruncatedCongruenceLieHom hN hnm hm hL hJ hr hs g =
      Multiplicative.ofAdd (QuotientAddGroup.mk Y) := by
  subst J Lr Ls
  have ha' : a = g := Subtype.ext ha
  have hX' : X = Y := Subtype.ext hX
  subst a X
  apply Multiplicative.toAdd.injective
  change Multiplicative.toAdd (truncatedCongruenceLieHom hN hnm hm hL g) = _
  rw [truncatedCongruenceLieHom_apply, h]
  rfl

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H)

local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F

private local instance : IsDiscreteValuationRing O :=
  fixedFieldIntegersIsDVR_of_valuesFromBase F (fixedFieldValuesFromBase F)

/-- Smooth models of indivisible root blocks at nonnegative depths realize the
integral shifts by congruence subgroups. -/
theorem exists_rootBlockModel_congruence (x : B.Apartment) (a : B.IndivisibleRoot)
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom]
    (j : U ⟶ H) (hj : (RelativeRoot.subgroup B.i a.1).IsRepresentedBy j) (t : ℝ≥0) :
    ∃ M : IntegralModel O K U, M.IsSmooth ∧
      M.integralPoints.map (rationalPoints.map j) = B.rootBlockSubgroup x t a.1 ∧
      ∀ n : ℕ+, (M.congruenceSubgroupAt n).map (rationalPoints.map j) =
        B.rootBlockSubgroup x (t + (n : ℕ)) a.1 := by
  have hBlock (v : ℝ≥0) :
      (B.rootBlockSubgroup x v a.1 : Set (rationalPoints H)) =
        B.apartment.filtrationBlock x (fun _ => (v : ℝ)) a.1 := by
    rw [B.rootBlockSubgroup_eq_filtrationBlockSubgroup x v a.1]
    rfl
  obtain ⟨M, hM, _, hpt, hcong⟩ := exists_rootBlockModel
    multipliableRootBlockModel B x a.1 j hj t
  exact ⟨M, hM, SetLike.coe_injective (hpt.trans (hBlock t).symm),
    fun n => SetLike.coe_injective ((hcong n).trans (hBlock (t + (n : ℕ))).symm)⟩

variable {B} {hT : IsTorus B.centralizer.Z} {x : B.Apartment} {r s : ℝ≥0}

private theorem rootBlockSubgroup_antitone (a : B.IndivisibleRoot) :
    Antitone (fun t : ℝ≥0 => B.rootBlockSubgroup x t a.1) := by
  intro t t' ht
  exact Subgroup.closure_mono (B.apartment.filtrationBlock_antitone x a.1 (by exact_mod_cast ht))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 600000 in
/-- A raw level-`n` congruence class in a smooth model mapping to the source depth model
projects to the class of its ambient differential under the Moy–Prasad comparison. -/
theorem MoyPrasadCongruenceData.hom_eq_mk_of_modelHom
    (D : B.MoyPrasadCongruenceData hT x r s)
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom]
    {j : U ⟶ H} {N : IntegralModel O K U} (hN : N.IsSmooth)
    (f : N.Hom D.source.model j)
    (g : B.minimalCongruentMoyPrasad hT x r) (z : N.congruenceSubgroupAt D.n)
    (hg : g.val = rationalPoints.map j z)
    (Z : N.lieLatticeAt D.n) (Y : (B.moyPrasadDepthLie hT x r).toAddSubgroup)
    (hY : Y.val = GenericLie.map O j Z.val)
    (hZ : N.congruenceLieHom hN
      (by rw [← PNat.coe_le_coe, PNat.add_coe]; exact Nat.le_add_right _ _ : D.n ≤ D.n + D.n)
      (by rw [PNat.add_coe, two_mul] : ((D.n + D.n : ℕ+) : ℕ) ≤ 2 * (D.n : ℕ)) z =
      Multiplicative.ofAdd (Submodule.Quotient.mk Z)) :
    D.hom g = Multiplicative.ofAdd (QuotientAddGroup.mk Y) := by
  have hn : D.n ≤ D.n + D.n := by rw [← PNat.coe_le_coe, PNat.add_coe]; exact Nat.le_add_right _ _
  have hm : ((D.n + D.n : ℕ+) : ℕ) ≤ 2 * (D.n : ℕ) := by rw [PNat.add_coe, two_mul]
  let z' := f.congruenceSubgroupMap D.n z
  have hZ'mem : Y.val ∈ D.source.model.lieLatticeAt D.n := D.source_lie_eq.le Y.2
  let Z' : D.source.model.lieLatticeAt D.n := ⟨Y.val, hZ'mem⟩
  have hZ' : D.source.model.congruenceLieHom D.source.smooth hn hm z' =
      Multiplicative.ofAdd (Submodule.Quotient.mk Z') := by
    have hnaturality := DFunLike.congr_fun
      (f.congruenceLieHom_naturality hN D.source.smooth hn hm) z
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hZ] at hnaturality
    refine hnaturality.trans (congrArg Multiplicative.ofAdd (congrArg Submodule.Quotient.mk ?_))
    exact Subtype.ext hY.symm
  exact MoyPrasadHom.ofTruncatedCongruenceLieHom_eq_mk D.source.smooth hn hm D.lattice_bound
    D.points_eq D.source_lie_eq D.denominator_lie_eq hg.symm rfl hZ'

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- If the level-`2n` congruence subgroup of one root-block model lies, through the root
inclusion, in the level-`n` congruence subgroup of another, the corresponding Lie lattices
are nested. -/
theorem rootBlock_congruence_lattice_bound (a : B.IndivisibleRoot)
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] {j : U ⟶ H}
    (hj : (RelativeRoot.subgroup B.i a.1).IsRepresentedBy j)
    {N M : IntegralModel O K U} (hN : N.IsSmooth) {n : ℕ+} {r₀ t : ℝ≥0}
    (hn : (N.congruenceSubgroupAt (n + n)).map (rationalPoints.map j) =
      B.rootBlockSubgroup x (r₀ + ((n + n : ℕ+) : ℕ)) a.1)
    (hm : (M.congruenceSubgroupAt n).map (rationalPoints.map j) = B.rootBlockSubgroup x t a.1)
    (hbound : t ≤ r₀ + 2 * (n : ℕ)) :
    N.lieLatticeAt (n + n) ≤ M.lieLatticeAt n := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hNs := (IntegralModel.dilatationStructure.2 O K U N π hπ hN (n + n)).1
  rw [N.congruenceModel_coe_pnat] at hNs
  have hinj : Function.Injective (rationalPoints.map j) := fun g₁ g₂ heq =>
    hj.1.right_cancellation g₁ g₂ heq
  have hNM : (N.positiveCongruenceModel hπ (n + n)).integralPoints ≤
      (M.positiveCongruenceModel hπ n).integralPoints := by
    apply (Subgroup.map_le_map_iff_of_injective hinj).mp
    rw [N.integralPoints_positiveCongruenceModel hπ, M.integralPoints_positiveCongruenceModel hπ,
      hn, hm]
    apply rootBlockSubgroup_antitone a
    simpa only [PNat.add_coe, Nat.cast_add, two_mul] using hbound
  obtain ⟨f⟩ := fixedField_hasSmoothHomExtension smoothHomExtension F U U (𝟙 U)
    _ _ hNs (fun z hz => by
      simpa only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id] using hNM hz)
  have hl := f.lieLattice_le_of_id
  rw [N.positiveCongruenceModel_lieLattice hπ, M.positiveCongruenceModel_lieLattice hπ] at hl
  exact hl

private theorem sub_level_add_level (D : B.MoyPrasadCongruenceData hT x r s) :
    s - ((D.n : ℕ) : ℝ≥0) + (D.n : ℕ) = s := by
  apply tsub_add_cancel_of_le
  calc
    ((D.n : ℕ) : ℝ≥0) ≤ D.r₀ + (D.n : ℕ) := le_add_of_nonneg_left zero_le
    _ = r := D.depth_eq.symm
    _ ≤ s := D.depth_le

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Root congruence data built from two smooth root-block models at the starting depths
and the level of a congruence datum. -/
def MoyPrasadCongruenceData.rootData (D : B.MoyPrasadCongruenceData hT x r s)
    (a : B.IndivisibleRoot)
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] (j : U ⟶ H)
    (N M : IntegralModel O K U) (hN : N.IsSmooth) (hM : M.IsSmooth)
    (hp : N.integralPoints.map (rationalPoints.map j) = B.rootBlockSubgroup x D.r₀ a.1)
    (hq : M.integralPoints.map (rationalPoints.map j) =
      B.rootBlockSubgroup x (s - ((D.n : ℕ) : ℝ≥0)) a.1)
    (hnr : (N.congruenceSubgroupAt D.n).map (rationalPoints.map j) = B.rootBlockSubgroup x r a.1)
    (hms : (M.congruenceSubgroupAt D.n).map (rationalPoints.map j) = B.rootBlockSubgroup x s a.1)
    (hL : N.lieLatticeAt (D.n + D.n) ≤ M.lieLatticeAt D.n) :
    B.MoyPrasadRootCongruenceData x a r s j where
  n := D.n
  upper_bound := by
    have h : (s : ℝ) ≤ (D.r₀ : ℝ) + 2 * (D.n : ℕ) := by exact_mod_cast D.upper_bound
    have hr₀' : (D.r₀ : ℝ) + (D.n : ℕ) = (r : ℝ) := by exact_mod_cast D.depth_eq.symm
    linarith
  source := N
  denominator := M
  source_smooth := hN
  denominator_smooth := hM
  source_points := by
    have hr₀' : (D.r₀ : ℝ) + (D.n : ℕ) = (r : ℝ) := by exact_mod_cast D.depth_eq.symm
    rw [hp, B.rootBlockSubgroup_eq_filtrationBlockSubgroup, B.coe_filtrationBlockSubgroup,
      (eq_sub_of_add_eq hr₀').symm]
  denominator_points := by
    have ht' : ((s - ((D.n : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) + (D.n : ℕ) = (s : ℝ) := by
      exact_mod_cast sub_level_add_level D
    rw [hq, B.rootBlockSubgroup_eq_filtrationBlockSubgroup, B.coe_filtrationBlockSubgroup,
      (eq_sub_of_add_eq ht').symm]
  source_congruence := hnr
  denominator_congruence := hms
  lattice_bound := hL

set_option maxRecDepth 4000 in
/-- The root congruence comparison of a root congruence datum is the truncation of the
congruence–Lie map of its source model. -/
theorem MoyPrasadRootCongruenceData.hom_eq_mk_of_congruenceLieHom {a : B.IndivisibleRoot}
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] {j : U ⟶ H}
    (D : B.MoyPrasadRootCongruenceData x a r s j)
    (hnn : D.n ≤ D.n + D.n) (hmm : ((D.n + D.n : ℕ+) : ℕ) ≤ 2 * (D.n : ℕ))
    (z : D.source.congruenceSubgroupAt D.n) (Z : D.source.lieLatticeAt D.n)
    (hZ : D.source.congruenceLieHom D.source_smooth hnn hmm z =
      Multiplicative.ofAdd (Submodule.Quotient.mk Z)) :
    D.hom B x z = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨Z.val, Z.2⟩) := by
  have hdef : D.hom B x = MoyPrasadHom.ofTruncatedCongruenceLieHom D.source_smooth hnn hmm
      D.lattice_bound rfl rfl rfl := rfl
  rw [hdef]
  exact MoyPrasadHom.ofTruncatedCongruenceLieHom_eq_mk D.source_smooth hnn hmm D.lattice_bound
    rfl rfl rfl rfl rfl hZ

/-- The value of a root congruence comparison, for a source model and level given up to
equality. -/
theorem MoyPrasadRootCongruenceData.hom_eq_mk_of_eq {a : B.IndivisibleRoot}
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] {j : U ⟶ H}
    (D : B.MoyPrasadRootCongruenceData x a r s j) {N : IntegralModel O K U} {n : ℕ+}
    (hsrc : D.source = N) (hn : D.n = n) (hN : N.IsSmooth)
    (hnn : n ≤ n + n) (hmm : ((n + n : ℕ+) : ℕ) ≤ 2 * (n : ℕ))
    (z : N.congruenceSubgroupAt n) (Z : N.lieLatticeAt n)
    (hZ : N.congruenceLieHom hN hnn hmm z = Multiplicative.ofAdd (Submodule.Quotient.mk Z))
    (hz : z.val ∈ D.source.congruenceSubgroupAt D.n) (hZm : Z.val ∈ D.source.lieLatticeAt D.n) :
    D.hom B x ⟨z.val, hz⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨Z.val, hZm⟩) := by
  subst hsrc hn
  exact D.hom_eq_mk_of_congruenceLieHom hnn hmm z Z hZ

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A root comparison commutes with the root congruence comparison of the assembled data. -/
theorem MoyPrasadCongruenceData.rootData_commutes
    (D : B.MoyPrasadCongruenceData hT x r s) (a : B.IndivisibleRoot)
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] {j : U ⟶ H}
    {N M : IntegralModel O K U} (hN : N.IsSmooth) (hM : M.IsSmooth)
    (hp : N.integralPoints.map (rationalPoints.map j) = B.rootBlockSubgroup x D.r₀ a.1)
    (hq : M.integralPoints.map (rationalPoints.map j) =
      B.rootBlockSubgroup x (s - ((D.n : ℕ) : ℝ≥0)) a.1)
    (hnr : (N.congruenceSubgroupAt D.n).map (rationalPoints.map j) =
      B.rootBlockSubgroup x r a.1)
    (hms : (M.congruenceSubgroupAt D.n).map (rationalPoints.map j) =
      B.rootBlockSubgroup x s a.1)
    (hL : N.lieLatticeAt (D.n + D.n) ≤ M.lieLatticeAt D.n)
    (hj : (RelativeRoot.subgroup B.i a.1).IsRepresentedBy j)
    {ρ : B.MoyPrasadRootHom hT x a r s} (hρ : B.IsMoyPrasadRootHom hT x a ρ) :
    (N.lieLatticeAt D.n).map (GenericLie.map O j) = B.moyPrasadRootBlockLie hT x a r ∧
      MoyPrasadHom.Commutes (rationalPoints.map j) (GenericLie.map O j).toAddMonoidHom
        ((D.rootData a j N M hN hM hp hq hnr hms hL).hom B x) ρ := by
  have h := hρ.1 U j hj (D.rootData a j N M hN hM hp hq hnr hms hL)
  exact ⟨h.1, h.2.2⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 600000 in
/-- A root comparison that commutes with the root congruence data of two root-block models
and with a product comparison makes the product comparison agree with the integer-shift
comparison on the root block. -/
theorem MoyPrasadCongruenceData.eq_of_rootData
    (D : B.MoyPrasadCongruenceData hT x r s) (a : B.IndivisibleRoot)
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] {j : U ⟶ H}
    {N M : IntegralModel O K U} (hN : N.IsSmooth) (hM : M.IsSmooth)
    (hp : N.integralPoints.map (rationalPoints.map j) = B.rootBlockSubgroup x D.r₀ a.1)
    (hq : M.integralPoints.map (rationalPoints.map j) =
      B.rootBlockSubgroup x (s - ((D.n : ℕ) : ℝ≥0)) a.1)
    (hnr : (N.congruenceSubgroupAt D.n).map (rationalPoints.map j) =
      B.rootBlockSubgroup x r a.1)
    (hms : (M.congruenceSubgroupAt D.n).map (rationalPoints.map j) =
      B.rootBlockSubgroup x s a.1)
    (hL : N.lieLatticeAt (D.n + D.n) ≤ M.lieLatticeAt D.n)
    (hj : (RelativeRoot.subgroup B.i a.1).IsRepresentedBy j)
    (f : N.Hom D.source.model j)
    {φ : B.UnramifiedMoyPrasadHom hT x r s} {ρ : B.MoyPrasadRootHom hT x a r s}
    (hρ : B.IsMoyPrasadRootHom hT x a ρ)
    (hprod : MoyPrasadHom.Commutes (MonoidHom.id (rationalPoints H))
      (AddMonoidHom.id (GenericLie O H)) ρ φ)
    (g : B.minimalCongruentMoyPrasad hT x r) (hg : g.val ∈ B.rootBlockSubgroup x r a.1) :
    φ g = D.hom g := by
  obtain ⟨hLie, hroot⟩ := D.rootData_commutes a hN hM hp hq hnr hms hL hj hρ
  have hg' : (g : rationalPoints H) ∈ (N.congruenceSubgroupAt D.n).map (rationalPoints.map j) := by
    rw [hnr]
    exact hg
  obtain ⟨z, hz, hzg⟩ := Subgroup.mem_map.mp hg'
  let z' : N.congruenceSubgroupAt D.n := ⟨z, hz⟩
  have hnn : D.n ≤ D.n + D.n := by rw [← PNat.coe_le_coe, PNat.add_coe]; exact Nat.le_add_right _ _
  have hmm : ((D.n + D.n : ℕ+) : ℕ) ≤ 2 * (D.n : ℕ) := by rw [PNat.add_coe, two_mul]
  obtain ⟨Z, hZ⟩ := Submodule.Quotient.mk_surjective _
    (Multiplicative.toAdd (N.congruenceLieHom hN hnn hmm z'))
  have hZ₀ : N.congruenceLieHom hN hnn hmm z' = Multiplicative.ofAdd (Submodule.Quotient.mk Z) :=
    Multiplicative.toAdd.injective hZ.symm
  have hsrc : (D.rootData a j N M hN hM hp hq hnr hms hL).source = N := rfl
  have hn' : (D.rootData a j N M hN hM hp hq hnr hms hL).n = D.n := rfl
  have hz' : z ∈ (D.rootData a j N M hN hM hp hq hnr hms hL).source.congruenceSubgroupAt
      (D.rootData a j N M hN hM hp hq hnr hms hL).n := by
    rw [hsrc, hn']
    exact hz
  have hZm : Z.val ∈ (D.rootData a j N M hN hM hp hq hnr hms hL).source.lieLatticeAt
      (D.rootData a j N M hN hM hp hq hnr hms hL).n := by
    rw [hsrc, hn']
    exact Z.2
  have hZE := MoyPrasadRootCongruenceData.hom_eq_mk_of_eq
    (D.rootData a j N M hN hM hp hq hnr hms hL) hsrc hn' hN hnn hmm z' Z hZ₀ hz' hZm
  have hXmem : GenericLie.map O j Z.val ∈ B.moyPrasadRootBlockLie hT x a r := by
    rw [← hLie]
    exact Submodule.mem_map_of_mem Z.2
  let X : (B.moyPrasadRootBlockLie hT x a r).toAddSubgroup := ⟨GenericLie.map O j Z.val, hXmem⟩
  let Y : (B.moyPrasadDepthLie hT x r).toAddSubgroup :=
    ⟨GenericLie.map O j Z.val, (Submodule.mem_inf.mp hXmem).1⟩
  let u : B.rootBlockSubgroup x r a.1 := ⟨g, hg⟩
  have hρg : ρ u = Multiplicative.ofAdd (QuotientAddGroup.mk X) :=
    hroot ⟨z, hz'⟩ u hzg.symm ⟨Z.val, hZm⟩ X rfl hZE
  have hφg : φ g = Multiplicative.ofAdd (QuotientAddGroup.mk Y) :=
    hprod u g rfl X Y rfl hρg
  rw [hφg]
  exact (D.hom_eq_mk_of_modelHom hN f g z' hzg.symm Z Y rfl hZ₀).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 600000 in
/-- The product and integer-shift comparisons agree on every indivisible root factor. -/
theorem IsMoyPrasadProductHom.eq_congruence_on_rootBlock
    {hr : 0 < r} {hrs : r ≤ s} {hs : s ≤ 2 * r}
    {hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT)}
    {φ : B.UnramifiedMoyPrasadHom hT x r s}
    (hφ : B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ)
    (D : B.MoyPrasadCongruenceData hT x r s) (a : B.IndivisibleRoot)
    (g : B.minimalCongruentMoyPrasad hT x r) (hg : g.val ∈ B.rootBlockSubgroup x r a.1) :
    φ g = D.hom g := by
  let : Smooth H.X.hom := B.isConnectedReductive.smooth
  obtain ⟨U, j, hj, hjc, _, _⟩ := subgroup_has_smooth_closed_representative
    B.isMaximalSplitTorus.1.1 B.i a.1.val (mem_relativeRoots.mp a.1.2).1
  let : IsAffineHom U.X.hom := hjc.isAffineHom
  obtain ⟨N, hN, hp, hn⟩ := B.exists_rootBlockModel_congruence x a j hj D.r₀
  obtain ⟨M, hM, hq, hm⟩ := B.exists_rootBlockModel_congruence x a j hj
    (s - ((D.n : ℕ) : ℝ≥0))
  have hnr : (N.congruenceSubgroupAt D.n).map (rationalPoints.map j) =
      B.rootBlockSubgroup x r a.1 :=
    (hn D.n).trans (congrArg (fun v => B.rootBlockSubgroup x v a.1) D.depth_eq.symm)
  have hms : (M.congruenceSubgroupAt D.n).map (rationalPoints.map j) =
      B.rootBlockSubgroup x s a.1 :=
    (hm D.n).trans (congrArg (fun v => B.rootBlockSubgroup x v a.1) (sub_level_add_level D))
  have hL : N.lieLatticeAt (D.n + D.n) ≤ M.lieLatticeAt D.n :=
    rootBlock_congruence_lattice_bound a hj hN (hn (D.n + D.n)) hms D.upper_bound
  obtain ⟨f⟩ := fixedField_hasSmoothHomExtension smoothHomExtension F U H j N D.source.model hN
    (fun z hz => by
      rw [D.source.points_eq]
      apply B.rootBlockSubgroup_le_minimalCongruentMoyPrasad hT x D.r₀ a.1
      rw [← hp]
      exact Subgroup.mem_map_of_mem _ hz)
  obtain ⟨ρ, hρ, hprod⟩ := hφ.2 a
  exact D.eq_of_rootData a hN hM hp hq hnr hms hL hj f hρ hprod g hg

end MaximalUnramified.BuildingData
end Langlands.Geometry.Building
