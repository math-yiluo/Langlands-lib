import Langlands.Stabilization.Local.WeightedPadic.CentralContraction
import Langlands.Stabilization.Local.WeightedPadic.IntertwiningCoordinates
import Langlands.Stabilization.Local.WeightedPadic.RationalChambers
import Langlands.Representation.Plancherel.SplitComponentLatticeProof
import Langlands.GroupScheme.Dynamic.OppositeEnvelope
import Langlands.GroupScheme.Rational.PointContainmentFromDensity
import Langlands.GroupScheme.Rational.LeviSplitComponentCentralizerProof
import Langlands.GroupScheme.Rational.RationalCocharacterRealization
import Langlands.Representation.Plancherel.ParabolicRootCone
import Langlands.GroupScheme.Rational.ParabolicRootPresentationProof
import Langlands.GroupScheme.Rational.RelativeRootSystemProof

/-! # Comparing twisted chamber heights with split-component cocharacters -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic.RationalChambers
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral Weighted GMFamily
open Plancherel Plancherel.RenardCartan Plancherel.DynamicCommonLeviPresentationComparison
open BruhatTits.DynamicUnipotentContainment
open scoped Endoscopy.SimultaneousTransfer.PointInstances

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option quotPrecheck false
universe v r

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {L : SourceLevi X M} {e : HeightImage M.α ≃+ Λ} {R : Finset B} {a : Submodule ℝ B}
  (C : RationalChambers L e R a)
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {t : S.toGrp ⟶ M.G}
  (ht : IsSplitComponent t)

local notation "G₀" => rationalPoints X.G
local notation "M₀" => rationalPoints M.G
local notation "ι₀" => t ≫ L.L.levi ≫ L.L.incl
local notation "coch" => cocharacterLattice S
local notation "ev" d:max => rationalPoints.map t (uniformizerSection S (Multiplicative.ofAdd d))
local notation "vM" => rationalCharacterValuation M.G
local notation "pt" m:max => C.realize (e ((twistedHeight M.α).height m)).val

/-- This relation matches a height to a cocharacter using the inverse uniformizer. -/
def Ray (t : S.toGrp ⟶ M.G) (x : a) (d : coch) : Prop :=
  ∃ m ∈ Subgroup.center M₀, rationalPoints.mapEquiv M.α m = m ∧ pt m = x ∧
    vM (rationalPoints.map t (uniformizerSection S (Multiplicative.ofAdd d))) = (vM m)⁻¹

variable {C} in
theorem Ray.add {x y : a} {d f : coch} (hx : C.Ray t x d) (hy : C.Ray t y f) :
    C.Ray t (x + y) (d + f) := by
  obtain ⟨m,hm,hf,rfl,hv⟩ := hx
  obtain ⟨n,hn,hg,rfl,hw⟩ := hy
  refine ⟨m*n,Subgroup.mul_mem _ hm hn,by rw [map_mul,hf,hg],?_,?_⟩
  · rw [twistedHeight_mul,map_add,AddSubgroup.coe_add,map_add]
  · rw [ofAdd_add,map_mul,map_mul,map_mul,hv,hw,map_mul,mul_inv_rev,mul_comm]

variable {C} in
theorem Ray.nsmul {x : a} {d : coch} (hx : C.Ray t x d) (n : ℕ) :
    C.Ray t (n • x) (n • d) := by
  induction n with
  | zero =>
    rw [zero_smul,zero_smul]
    exact ⟨1,Subgroup.one_mem _,map_one _,by rw [StandardChart.height_one,map_zero,
      AddSubgroup.coe_zero,map_zero],by simp⟩
  | succ n ih => rw [succ_nsmul,succ_nsmul]; exact ih.add hx

include ht in
theorem chamberRay (P : ↥(parabolics R a)) :
    ∃ (x : a) (d : coch), C.Ray t x d ∧ IsRegular R a x ∧ posSet R x = P.val := by
  obtain ⟨m,hm,hf,hr,hp⟩ := C.chambers P
  obtain ⟨hi,hfin⟩ := characterRestriction F M.G M.D.reductive S t ht
  let n := (characterRestrict t).range.index
  have hn : 0 < n := Nat.pos_of_ne_zero AddSubgroup.FiniteIndex.index_ne_zero
  obtain ⟨w,hw⟩ := pow_index_mem_splitValuationImage t ht.1.1.1 hi ((vM).rangeRestrict m⁻¹)
  obtain ⟨d,hd⟩ := exists_rationalCharacterValuation_map_eq t ht.1.1.1 w
  have he : vM (ev d) = (vM (m ^ n))⁻¹ := by
    rw [hd,show vM (rationalPoints.map t w) = (vM m⁻¹) ^ n from congrArg Subtype.val hw,
      map_inv,map_pow,inv_pow]
  have hmul : (twistedHeight M.α).height (m ^ n) = n • (twistedHeight M.α).height m := by
    clear hn he
    induction n with
    | zero => rw [zero_smul,pow_zero,StandardChart.height_one]
    | succ n ih => rw [pow_succ,twistedHeight_mul,ih,succ_nsmul]
  refine ⟨(n : ℝ) • pt m,d,⟨m^n,Subgroup.pow_mem _ hm n,by rw [map_pow,hf],?_,he⟩,?_,?_⟩
  · rw [hmul,map_nsmul,AddSubgroup.coe_nsmul,map_nsmul,Nat.cast_smul_eq_nsmul]
  · refine ⟨Subtype.property _,fun β hβ hβ' => ?_⟩
    rw [Submodule.coe_smul_of_tower,real_inner_smul_right]
    exact mul_ne_zero (by positivity) (hr.2 β hβ hβ')
  · rw [← hp]
    ext β
    simp only [posSet,Finset.mem_filter,Submodule.coe_smul_of_tower,real_inner_smul_right,
      mul_pos_iff_of_pos_left (show 0 < (n : ℝ) by positivity)]

include ht in
private theorem ray_contracts (m : M₀) (hm : m ∈ Subgroup.center M₀) (d : coch)
    (he : vM (ev d) = (vM m)⁻¹) (u : G₀) :
    u ∈ (Dynamic.unipotent (CommGroupScheme.groupHom d ≫ ι₀)).carrier (Over.mk (𝟙 _)) ↔
      ContractsBy (L.L.chart.i m) u := by
  let b := (SplitTorusValuation.uniformizerUnit F)⁻¹
  have hb : 1 < LocalField.residueNormalizedAbsoluteValue F (b : F) := by
    rw [show (b : F) = (LocalField.uniformizer F)⁻¹ from Units.val_inv_eq_inv_val _,map_inv₀,
      LocalField.residueNormalizedAbsoluteValue_uniformizer,zpow_neg_one,inv_inv]
    exact_mod_cast LocalField.residueCardinality_gt_one F
  rw [chamberPoint_contracts L (t := t) rfl d hb]
  let x := chamberPoint t d b
  have hx := chamberPoint_central (ht.1.2.comp (CommGroupScheme.groupHom d)) b
  have hv : vM x = vM m := by
    unfold x chamberPoint b
    rw [cocharPointHom_apply,cocharPoint_comp_torus,map_inv,map_inv,map_inv]
    exact (congrArg Inv.inv he).trans (inv_inv _)
  let K := schemeCenterPoints M.G ⊓ rationalCommonNormKernel M.G
  have hc : IsCompact (K : Set M₀) :=
    BruhatTits.RationalPoints.centralNormKernelCompactness F M.G M.D.reductive
  have hz : x⁻¹ * m ∈ K := by
    constructor
    · rw [show schemeCenterPoints M.G = Subgroup.center M₀ from
        rationalCenterComparison F M.G M.D.reductive]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hx) hm
    · rw [← rationalCharacterValuation_ker]
      change vM (x⁻¹ * m) = 1
      rw [map_mul,map_inv,hv,inv_mul_cancel]
  have hK : IsCompact ((K.map L.L.chart.i.toMonoidHom) : Set G₀) := hc.image L.L.chart.i.continuous
  have hcomm : Commute x (x⁻¹ * m) := (Subgroup.mem_center_iff.mp hx _).symm
  have h := ContractsBy.mul_iff (u := u) (hcomm.map L.L.chart.i.toMonoidHom) hK
    (Subgroup.mem_map.mpr ⟨_, hz, rfl⟩)
  rw [← map_mul, mul_inv_cancel_left] at h
  exact h.symm

local notation "co" d:max => CommGroupScheme.groupHom d ≫ ι₀
local notation "root" => characterLattice S

/-- The cocharacter on the common split component defining a chamber. -/
def Presents (P : ↥(parabolics R a)) (d : coch) : Prop :=
  Realizes (co d) (co d) (C.chart P).L.incl (C.chart P).L.levi (C.chart P).L.radical

include ht in
theorem chamberPresentation (P : ↥(parabolics R a)) : ∃ d : coch, C.Presents (t := t) P d := by
  let J := C.chart P
  obtain ⟨r⟩ := parabolicRootPresentationExistence F X.G X.D.reductive J.L.P M.G S
    J.L.incl J.L.levi t J.L.parabolic J.L.rational ht
  have := X.D.reductive.smooth
  have he : J.L.levi ≫ J.L.incl = L.L.levi ≫ L.L.incl := C.inclusions P
  refine ⟨r.splitComponentCocharacter,?_⟩
  unfold Presents
  rw [← he]
  exact ⟨r.parabolic_eq_splitComponentCocharacter,r.levi_eq_splitComponentCocharacter,
    r.range_comp_radical_eq J.L.unipotent⟩

variable {C}

include ht in
theorem Presents.generic {P : ↥(parabolics R a)} {d : coch} (h : C.Presents (t := t) P d) :
    IsGenericCocharacter ι₀ d := by
  have := X.D.reductive.smooth
  apply RationalCocharacter.isGenericCocharacter_of_centralizer_eq_torusCentralizer ht.1.1.1
  rw [← h.levi,leviSplitComponentCentralizer F X.G X.D.reductive _ _ _ _ L.L.parabolic
    L.L.rational S t ht]
  exact congrArg SubgroupFunctor.range (C.inclusions P)

include ht in
theorem neg_root {α : root} (hα : α ∈ relativeRoots ι₀) : -α ∈ relativeRoots ι₀ := by
  obtain ⟨r⟩ := parabolicRootPresentationExistence F X.G X.D.reductive L.L.P M.G S
    L.L.incl L.L.levi t L.L.parabolic L.L.rational ht
  have := X.D.reductive.smooth
  let : Mono r.data.i.hom.hom.left := r.isCompatible.maximalSplit.isSplitSubtorus.mono
  exact parabolic_neg_mem_relativeRoots r
    (relativeRootSystem F X.G X.D.reductive r.data.T r.data.i r.isCompatible.maximalSplit) ht.1.1.1
    r.isCompatible.maximalSplit.isSplitSubtorus.1 hα

private theorem unipotent_le {χ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ X.G}
    (h : (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)) ≤
      (Dynamic.unipotent ψ).carrier (Over.mk (𝟙 _))) :
    Dynamic.unipotent χ ≤ Dynamic.unipotent ψ := by
  have := X.D.reductive.smooth
  have := Dynamic.OppositeEnvelope.unipotentScheme_smooth χ
  have := Dynamic.OppositeEnvelope.unipotentScheme_isAffineHom χ
  have := Dynamic.OppositeEnvelope.unipotentScheme_connectedSpace χ
  rw [← (Dynamic.Affine.isRepresentedBy_unipotentHom χ).2,
    ← (Dynamic.Affine.isRepresentedBy_unipotentHom ψ).2] at h ⊢
  exact SubgroupFunctor.range_le_of_localField_points
    (Dynamic.Affine.isClosedSubgroup_unipotentHom ψ) h

include ht in
theorem Ray.pos_iff {x : a} {d z : coch} {P : ↥(parabolics R a)}
    (h : C.Ray t x d) (hr : IsRegular R a x) (hp : posSet R x = P.val)
    (hz : C.Presents (t := t) P z) {α : root} (hα : α ∈ relativeRoots ι₀) :
    0 < latticePairing S α d ↔ 0 < latticePairing S α z := by
  obtain ⟨m,hm,hf,rfl,hv⟩ := h
  have he : (Dynamic.unipotent (co d)).carrier (Over.mk (𝟙 _)) =
      (Dynamic.unipotent (co z)).carrier (Over.mk (𝟙 _)) := by
    change _ = Plancherel.DynamicOppositeStandardIntertwining.radical (co z)
    rw [← StandardChart.radical_eq (L := C.chart P) hz]
    ext u
    exact (ray_contracts ht m hm d hv u).trans (C.contracts m hm hf hr P hp u).symm
  have hu := le_antisymm (unipotent_le (X := X) he.le) (unipotent_le (X := X) he.ge)
  have := X.D.reductive.smooth
  have h1 := RelativeRoot.subgroupRelativeRoots_dynamicUnipotent ι₀ ht.1.1.1 d
  rw [hu,RelativeRoot.subgroupRelativeRoots_dynamicUnipotent ι₀ ht.1.1.1 z] at h1
  have h2 := Set.ext_iff.mp h1.symm α
  simpa only [positiveRelativeRoots, Set.mem_ofPred_eq,hα,true_and] using h2

include ht in
theorem Ray.generic {x : a} {d : coch} (h : C.Ray t x d) (hr : IsRegular R a x) :
    IsGenericCocharacter ι₀ d := by
  let P : ↥(parabolics R a) := ⟨posSet R x,mem_parabolics_iff.mpr ⟨_,hr,rfl⟩⟩
  obtain ⟨z,hz⟩ := C.chamberPresentation ht P
  intro α hα
  rcases lt_or_gt_of_ne (hz.generic ht α hα) with hn|hp
  · have hneg := h.pos_iff ht hr rfl hz (neg_root ht hα)
    simp only [map_neg,LinearMap.neg_apply,Left.neg_pos_iff] at hneg
    exact (hneg.mpr hn).ne
  · exact (h.pos_iff ht hr rfl hz hα |>.mpr hp).ne'

end Langlands.Stabilization.Local.WeightedPadic.RationalChambers
