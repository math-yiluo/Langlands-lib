import Langlands.Geometry.Building.KPMoyPrasadCongruenceExistence
import Langlands.Geometry.Building.KPMoyPrasadModelCongruenceProof
import Langlands.GroupScheme.Dilatation.StructureProof
import Langlands.GroupScheme.IntegralModel.CongruenceLieFunctorialityProof
import Langlands.GroupScheme.IntegralModel.CongruenceLieTruncationProof
import Langlands.GroupScheme.IntegralModel.CongruenceModelLieLatticeProof
import Langlands.GroupScheme.IntegralModel.FixedFieldExtension
import Langlands.GroupScheme.IntegralModel.LieLatticeDescent

/-! # The specified Moy–Prasad comparison in the integer-shift range -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.IntegralModel
open Langlands.GroupScheme.GaloisPointComparison Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

private theorem le_twice (n : ℕ+) : n ≤ n + n := by
  rw [← PNat.coe_le_coe, PNat.add_coe]
  exact Nat.le_add_right _ _

private theorem twice_bound (n : ℕ+) : ((n + n : ℕ+) : ℕ) ≤ 2 * (n : ℕ) := by
  rw [PNat.add_coe, two_mul]

private theorem shift_floor {t r : ℝ≥0} (ht : t < 1) (n : ℕ) (hr : r = t + n) : ⌊r⌋₊ = n := by
  subst r
  rw [Nat.floor_add_natCast zero_le, Nat.floor_eq_zero.mpr ht, zero_add]

private theorem sub_shift_add {r₀ r s : ℝ≥0} {n : ℕ+}
    (hr : r = r₀ + (n : ℕ)) (hrs : r ≤ s) : (s - (n : ℕ)) + (n : ℕ) = s := by
  apply tsub_add_cancel_of_le
  calc
    ((n : ℕ) : ℝ≥0) ≤ r₀ + (n : ℕ) := by simp
    _ = r := hr.symm
    _ ≤ s := hrs

section Transport

variable {R K : Type u} [CommRing R] [IsDomain R] [HenselianLocalRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  {N M : IntegralModel R K G} {n m : ℕ+}
  {J Js : Subgroup (rationalPoints G)} {Lr Ls : Submodule R (GenericLie R G)}

/- After transporting the three subobjects, comparison on representatives is the
same as for the original truncated map. -/
private theorem comparison_apply_iff (hN : N.IsSmooth) (hnm : n ≤ m)
    (hm : (m : ℕ) ≤ 2 * (n : ℕ)) (hL : N.lieLatticeAt m ≤ M.lieLatticeAt n)
    (hJ : J = N.congruenceSubgroupAt n) (hr : Lr = N.lieLatticeAt n)
    (hs : Ls = M.lieLatticeAt n) {g : J} {a : N.congruenceSubgroupAt n}
    {Y : Lr} {X : N.lieLatticeAt n} (ha : a.val = g.val) (hX : X.val = Y.val) :
    MoyPrasadHom.ofTruncatedCongruenceLieHom hN hnm hm hL hJ hr hs g =
        Multiplicative.ofAdd (QuotientAddGroup.mk Y) ↔
      truncatedCongruenceLieHom hN hnm hm hL a =
        Multiplicative.ofAdd (Submodule.Quotient.mk X) := by
  subst J
  subst Lr
  subst Ls
  cases (show a = g from Subtype.ext ha)
  cases (show X = Y from Subtype.ext hX)
  rfl

private theorem comparison_properties (hN : N.IsSmooth) (hM : M.IsSmooth)
    (f : M.Hom N (𝟙 G)) (hnm : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ))
    (hL : N.lieLatticeAt m ≤ M.lieLatticeAt n)
    (hP : N.congruenceSubgroupAt m ≤ M.congruenceSubgroupAt n)
    (hJ : J = N.congruenceSubgroupAt n) (hJs : Js = M.congruenceSubgroupAt n)
    (hr : Lr = N.lieLatticeAt n) (hs : Ls = M.lieLatticeAt n) :
    let φ := MoyPrasadHom.ofTruncatedCongruenceLieHom hN hnm hm hL hJ hr hs
    Function.Surjective φ ∧ φ.ker = Js.subgroupOf J := by
  subst J
  subst Js
  subst Lr
  subst Ls
  exact ⟨truncatedCongruenceLieSurjectivity R K G M N hN n m hnm hm hL,
    truncatedCongruenceLieKernel R K G M N f hM hN n m hnm hm hL hP⟩

private theorem project_class (hN : N.IsSmooth) (hnm : n ≤ m)
    (hm : (m : ℕ) ≤ 2 * (n : ℕ)) (hL : N.lieLatticeAt m ≤ M.lieLatticeAt n)
    {g : N.congruenceSubgroupAt n} {X : N.lieLatticeAt n}
    (hX : N.congruenceLieHom hN hnm hm g = Multiplicative.ofAdd (Submodule.Quotient.mk X)) :
    truncatedCongruenceLieHom hN hnm hm hL g =
      Multiplicative.ofAdd (Submodule.Quotient.mk X) := by
  apply Multiplicative.toAdd.injective
  rw [truncatedCongruenceLieHom_apply, hX]
  rfl

/- A morphism above the identity preserves the generic point and tangent
representative in the congruence comparison. -/
private theorem comparison_eq_of_hom {N' M' : IntegralModel R K G}
    (hN : N.IsSmooth) (hN' : N'.IsSmooth) (f : N.Hom N' (𝟙 G)) (hnm : n ≤ m)
    (hm : (m : ℕ) ≤ 2 * (n : ℕ))
    (hL : N.lieLatticeAt m ≤ M.lieLatticeAt n) (hL' : N'.lieLatticeAt m ≤ M'.lieLatticeAt n)
    (hJ : J = N.congruenceSubgroupAt n) (hJ' : J = N'.congruenceSubgroupAt n)
    (hr : Lr = N.lieLatticeAt n) (hr' : Lr = N'.lieLatticeAt n)
    (hs : Ls = M.lieLatticeAt n) (hs' : Ls = M'.lieLatticeAt n) :
    MoyPrasadHom.ofTruncatedCongruenceLieHom hN hnm hm hL hJ hr hs =
      MoyPrasadHom.ofTruncatedCongruenceLieHom hN' hnm hm hL' hJ' hr' hs' := by
  apply MonoidHom.ext
  intro g
  let a : N.congruenceSubgroupAt n := ⟨g.val, hJ ▸ g.property⟩
  let a' := f.congruenceSubgroupMap n a
  have ha' : a'.val = g.val := by
    change rationalPoints.map (𝟙 G) g.val = g.val
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  obtain ⟨X, hX⟩ := Submodule.Quotient.mk_surjective _
    (Multiplicative.toAdd (N.congruenceLieHom hN hnm hm a))
  have hx : N.congruenceLieHom hN hnm hm a =
      Multiplicative.ofAdd (Submodule.Quotient.mk X) := Multiplicative.toAdd.injective hX.symm
  let Y : Lr := ⟨X.val, hr.symm ▸ X.property⟩
  let X' : N'.lieLatticeAt n := ⟨Y.val, hr' ▸ Y.property⟩
  have hx' : N'.congruenceLieHom hN' hnm hm a' =
      Multiplicative.ofAdd (Submodule.Quotient.mk X') := by
    have he := DFunLike.congr_fun (f.congruenceLieHom_naturality hN hN' hnm hm) a
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hx] at he
    refine he.trans (congrArg Multiplicative.ofAdd (congrArg Submodule.Quotient.mk ?_))
    exact Subtype.ext (GenericLie.map_id R (X : GenericLie R G))
  exact ((comparison_apply_iff hN hnm hm hL hJ hr hs (a := a) (X := X) (Y := Y)
    rfl rfl).2 (project_class hN hnm hm hL hx)).trans
    (((comparison_apply_iff hN' hnm hm hL' hJ' hr' hs' ha' (Y := Y) (X := X') rfl).2
      (project_class hN' hnm hm hL' hx')).symm)

end Transport

private theorem comparison_eq_of_commutes
    {Γ Γ' V V' : Type u} [Group Γ] [Group Γ'] [AddCommGroup V] [AddCommGroup V']
    {J : Subgroup Γ} {J' : Subgroup Γ'} {Lr Ls : AddSubgroup V} {Lr' Ls' : AddSubgroup V'}
    {f : Γ →* Γ'} {d : V →+ V'}
    {φ ψ : MoyPrasadHom J Lr Ls} {φ' : MoyPrasadHom J' Lr' Ls'}
    (hJ : ∀ g ∈ J, f g ∈ J') (hLr : ∀ X ∈ Lr, d X ∈ Lr')
    (hLs : ∀ X, d X ∈ Ls' → X ∈ Ls)
    (hφ : MoyPrasadHom.Commutes f d φ φ') (hψ : MoyPrasadHom.Commutes f d ψ φ') : ψ = φ := by
  apply MonoidHom.ext
  intro g
  obtain ⟨X, hX⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd (ψ g))
  obtain ⟨Y, hY⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd (φ g))
  let g' : J' := ⟨f g.val, hJ g.val g.property⟩
  let X' : Lr' := ⟨d X.val, hLr X.val X.property⟩
  let Y' : Lr' := ⟨d Y.val, hLr Y.val Y.property⟩
  have hx := hψ g g' rfl X X' rfl (Multiplicative.toAdd.injective hX.symm)
  have hy := hφ g g' rfl Y Y' rfl (Multiplicative.toAdd.injective hY.symm)
  have hXY := congrArg Multiplicative.toAdd (hx.symm.trans hy)
  have hmem := QuotientAddGroup.eq_iff_sub_mem.mp hXY
  change d X.val - d Y.val ∈ Ls' at hmem
  rw [← map_sub] at hmem
  apply Multiplicative.toAdd.injective
  rw [← hX, ← hY]
  exact QuotientAddGroup.eq_iff_sub_mem.mpr (hLs _ hmem)

private local instance {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : HenselianLocalRing (fixedFieldIntegers F) :=
  (BruhatTits.IntegralModels.fixedFieldIntegers_strictHenselian F).2.1

private local instance {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : HenselianLocalRing ↥𝒪[F] :=
  BruhatTits.IntegralModels.henselianLocalRing_integer

section Unramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z) (x : B.Apartment)

local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F

omit [IsAffineHom H.X.hom] in
private theorem modelHom_of_points_le {N M : IntegralModel O K H}
    (hN : N.IsSmooth) (hNM : N.integralPoints ≤ M.integralPoints) : Nonempty (N.Hom M (𝟙 H)) :=
  fixedField_hasSmoothHomExtension smoothHomExtension F H H (𝟙 H) N M hN (fun g hg => by
    simpa only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id] using hNM hg)

private theorem modelLie_eq_of_points_eq {N M : IntegralModel O K H}
    (hN : N.IsSmooth) (hM : M.IsSmooth) (hNM : N.integralPoints = M.integralPoints) :
    N.lieLattice = M.lieLattice :=
  le_antisymm (modelHom_of_points_le hN hNM.le).some.lieLattice_le_of_id
    (modelHom_of_points_le hM hNM.ge).some.lieLattice_le_of_id

local notation "depthPoints" => B.minimalCongruentMoyPrasad hT x
local notation "depthLie" => B.moyPrasadDepthLie hT x

private theorem depthModel_congruence {t : ℝ≥0} (N : B.MoyPrasadDepthModel hT x t) (k : ℕ+) :
    N.model.congruenceSubgroupAt k = depthPoints (t + (k : ℕ)) :=
  unramifiedMoyPrasadCongruence F H B hT x t N.model N.smooth N.points_eq k

private theorem depthModel_lie_shift {t : ℝ≥0} (N : B.MoyPrasadDepthModel hT x t) (k : ℕ+) :
    depthLie (t + (k : ℕ)) = N.model.lieLatticeAt k := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let Q := B.moyPrasadDepthModel hT x (t + (k : ℕ))
  have hC : (N.model.congruenceModel hπ (k : ℕ)).IsSmooth :=
    (IntegralModel.dilatationStructure.2 O K H N.model π hπ N.smooth k).1
  have hp : Q.model.integralPoints = (N.model.congruenceModel hπ (k : ℕ)).integralPoints :=
    Q.points_eq.trans ((N.model.integralPoints_congruenceModel hπ k).trans
      (depthModel_congruence B hT x N k)).symm
  exact (modelLie_eq_of_points_eq Q.smooth hC hp).trans
    (IntegralModel.congruenceModelLieLattice O K H N.model π hπ k)

private theorem depthLie_antitone {t t' : ℝ≥0} (h : t ≤ t') : depthLie t' ≤ depthLie t := by
  let N := B.moyPrasadDepthModel hT x t'
  let M := B.moyPrasadDepthModel hT x t
  have hp : N.model.integralPoints ≤ M.model.integralPoints := by
    rw [N.points_eq, M.points_eq]
    exact BruhatTits.IntegralModels.minimalCongruentMoyPrasad_antitone B hT x h
  exact (modelHom_of_points_le N.smooth hp).some.lieLattice_le_of_id

private def mkCongruenceData {r₀ r s : ℝ≥0} {n : ℕ+} (h₀ : r₀ < 1)
    (hr : r = r₀ + (n : ℕ)) (hrs : r ≤ s) (hupper : s ≤ r₀ + 2 * (n : ℕ))
    (N : B.MoyPrasadDepthModel hT x r₀) (M : B.MoyPrasadDepthModel hT x (s - (n : ℕ))) :
    B.MoyPrasadCongruenceData hT x r s where
  r₀ := r₀
  n := n
  r₀_lt_one := h₀
  depth_eq := hr
  depth_le := hrs
  upper_bound := hupper
  source := N
  denominator := M
  points_eq := hr.symm ▸ (depthModel_congruence B hT x N n).symm
  source_lie_eq := hr.symm ▸ depthModel_lie_shift B hT x N n
  denominator_lie_eq :=
    (congrArg depthLie (sub_shift_add (n := n) hr hrs)).symm.trans
      (depthModel_lie_shift B hT x M n)
  lattice_bound := by
    rw [← depthModel_lie_shift B hT x N (n + n), ← depthModel_lie_shift B hT x M n,
      sub_shift_add hr hrs]
    apply depthLie_antitone B hT x
    simpa only [PNat.add_coe, Nat.cast_add, two_mul] using hupper

private theorem congruenceData_hom_eq {r s : ℝ≥0}
    (D E : B.MoyPrasadCongruenceData hT x r s) : D.hom = E.hom := by
  have hD := shift_floor D.r₀_lt_one D.n D.depth_eq
  have hE := shift_floor E.r₀_lt_one E.n E.depth_eq
  have hn : D.n = E.n := Subtype.ext (hD.symm.trans hE)
  have h₀ : D.r₀ = E.r₀ := by
    apply add_right_cancel (b := ((D.n : ℕ) : ℝ≥0))
    rw [← D.depth_eq, hn, ← E.depth_eq]
  obtain ⟨r₀, n, h₀D, hr, hrs, hb, N, M, hp, hl, hs, hL⟩ := D
  obtain ⟨r₀', n', h₀E, hr', hrs', hb', N', M', hp', hl', hs', hL'⟩ := E
  change n = n' at hn
  change r₀ = r₀' at h₀
  subst n'
  subst r₀'
  obtain ⟨f⟩ := modelHom_of_points_le N.smooth (N.points_eq.trans N'.points_eq.symm).le
  unfold MaximalUnramified.BuildingData.MoyPrasadCongruenceData.hom
  exact comparison_eq_of_hom N.smooth N'.smooth f (le_twice n) (twice_bound n)
    hL hL' hp hp' hl hl' hs hs'

private theorem upstairsSpecifiedHom_unique {r s : ℝ≥0}
    {φ ψ : B.UnramifiedMoyPrasadHom hT x r s}
    (hφ : B.IsMoyPrasadCongruenceHom hT x (r := r) (s := s) φ)
    (hψ : B.IsMoyPrasadCongruenceHom hT x (r := r) (s := s) ψ) : ψ = φ := by
  obtain ⟨D, hD⟩ := hφ
  obtain ⟨E, hE⟩ := hψ
  exact hE.symm.trans ((congruenceData_hom_eq B hT x E D).trans hD)

private theorem congruenceData_properties {r s : ℝ≥0}
    (D : B.MoyPrasadCongruenceData hT x r s) :
    Function.Surjective D.hom ∧ D.hom.ker = (depthPoints s).subgroupOf (depthPoints r) := by
  have hstart : D.r₀ ≤ s - (D.n : ℕ) :=
    le_tsub_of_add_le_right (D.depth_eq.symm.le.trans D.depth_le)
  have hinc : D.denominator.model.integralPoints ≤ D.source.model.integralPoints := by
    rw [D.denominator.points_eq, D.source.points_eq]
    exact BruhatTits.IntegralModels.minimalCongruentMoyPrasad_antitone B hT x hstart
  obtain ⟨f⟩ := modelHom_of_points_le D.denominator.smooth hinc
  have hs : D.denominator.model.congruenceSubgroupAt D.n = depthPoints s :=
    (depthModel_congruence B hT x D.denominator D.n).trans
      (congrArg depthPoints (sub_shift_add D.depth_eq D.depth_le))
  have hp : D.source.model.congruenceSubgroupAt (D.n + D.n) ≤
      D.denominator.model.congruenceSubgroupAt D.n := by
    rw [depthModel_congruence B hT x D.source, hs]
    apply BruhatTits.IntegralModels.minimalCongruentMoyPrasad_antitone B hT x
    simpa only [PNat.add_coe, Nat.cast_add, two_mul] using D.upper_bound
  exact comparison_properties D.source.smooth D.denominator.smooth f (le_twice D.n)
    (twice_bound D.n) D.lattice_bound hp D.points_eq hs.symm D.source_lie_eq D.denominator_lie_eq

end Unramified

private theorem unramifiedCongruenceExistence : UnramifiedMoyPrasadCongruenceExistenceStatement.{u} := by
  intro F _ _ _ _ H _ B hT x r s hrs hRange
  refine ⟨?_, ?_⟩
  · intro r₀ n h₀ hr hupper N M
    exact ⟨mkCongruenceData B hT x h₀ hr hrs hupper N M, rfl, rfl, rfl, rfl⟩
  · obtain ⟨r₀, n, h₀, hn, hr, hupper⟩ := hRange
    let k : ℕ+ := ⟨n, hn⟩
    let N := B.moyPrasadDepthModel hT x r₀
    let M := B.moyPrasadDepthModel hT x (s - (k : ℕ))
    let D := mkCongruenceData B hT x (n := k) h₀ hr hrs hupper N M
    obtain ⟨hsurj, hker⟩ := congruenceData_properties B hT x D
    refine ⟨D.hom, ⟨D, rfl⟩, hsurj, hker, ?_⟩
    intro ψ hψ
    exact upstairsSpecifiedHom_unique B hT x (φ := D.hom) (ψ := ψ) ⟨D, rfl⟩ hψ

section Base

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
  (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder) (x : P.Apartment)

local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F
local notation "chosenLift" => Sigma.snd P.unramifiedApartmentLift
local notation "depthModel" => P.moyPrasadModel hG hP h x
local notation "basePoints" => P.minimalCongruentMoyPrasad h x
local notation "baseLie" => P.moyPrasadLie hG hP h x
set_option quotPrecheck false in
local notation "upstairsPoints" => (chosenLift).buildingData.minimalCongruentMoyPrasad
  (chosenLift).centralizer_isTorus ((chosenLift).e x)
set_option quotPrecheck false in
local notation "upstairsLie" => (chosenLift).buildingData.moyPrasadDepthLie
  (chosenLift).centralizer_isTorus ((chosenLift).e x)

attribute [local instance] congruenceLieFixedFieldIntegerAlgebra
  congruenceLieFixedFieldScalarTower congruenceLieBaseChangedAffineHom

private def baseChangedDepthModel (t : ℝ≥0) :
    (chosenLift).buildingData.MoyPrasadDepthModel (chosenLift).centralizer_isTorus
      ((chosenLift).e x) t where
  model := (depthModel t).baseChangeUnramified
  smooth := (depthModel t).isSmooth_baseChange O K (P.moyPrasadModel_isSmooth hG hP h x t)
  points_eq := P.moyPrasadModel_unramifiedIntegralPoints hG hP h x t

private theorem upstairsLie_eq (t : ℝ≥0) :
    upstairsLie t = (depthModel t).baseChangeUnramified.lieLattice := by
  let Q := (chosenLift).buildingData.moyPrasadDepthModel (chosenLift).centralizer_isTorus
    ((chosenLift).e x) t
  let M := baseChangedDepthModel P hG hP h x t
  exact modelLie_eq_of_points_eq Q.smooth M.smooth (Q.points_eq.trans M.points_eq.symm)

private theorem baseModel_congruence (t : ℝ≥0) (k : ℕ+) :
    (depthModel t).congruenceSubgroupAt k = basePoints (t + (k : ℕ)) :=
  moyPrasadModelCongruence F G P hP h P.unramifiedApartmentLift.1 chosenLift x t
    (depthModel t) (P.moyPrasadModel_isSmooth hG hP h x t)
    (P.moyPrasadModel_unramifiedIntegralPoints hG hP h x t) k

private theorem baseModel_lie_shift (t : ℝ≥0) (k : ℕ+) :
    baseLie (t + (k : ℕ)) = (depthModel t).lieLatticeAt k := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible ↥𝒪[F]
  let M := depthModel t
  let Q := depthModel (t + (k : ℕ))
  have hC : (M.congruenceModel hπ (k : ℕ)).IsSmooth :=
    (IntegralModel.dilatationStructure.2 ↥𝒪[F] F G M π hπ
      (P.moyPrasadModel_isSmooth hG hP h x t) k).1
  have hp : Q.baseChangeUnramified.integralPoints =
      (M.congruenceModel hπ (k : ℕ)).baseChangeUnramified.integralPoints := by
    rw [M.baseChangeUnramified_congruenceModel_integralPoints hπ k]
    exact (P.moyPrasadModel_unramifiedIntegralPoints hG hP h x _).trans
      (depthModel_congruence (chosenLift).buildingData (chosenLift).centralizer_isTorus
        ((chosenLift).e x) (baseChangedDepthModel P hG hP h x t) k).symm
  exact (IntegralModel.lieLattice_eq_of_unramified (P.moyPrasadModel_isSmooth hG hP h x _) hC hp).trans
    (IntegralModel.congruenceModelLieLattice ↥𝒪[F] F G M π hπ k)

include hP in
private theorem basePoints_antitone {t t' : ℝ≥0} (ht : t ≤ t') : basePoints t' ≤ basePoints t := by
  rw [← (chosenLift).comap_minimalCongruentMoyPrasad_eq hP h x t',
    ← (chosenLift).comap_minimalCongruentMoyPrasad_eq hP h x t]
  exact Subgroup.comap_mono (BruhatTits.IntegralModels.minimalCongruentMoyPrasad_antitone
    (chosenLift).buildingData (chosenLift).centralizer_isTorus ((chosenLift).e x) ht)

private theorem baseLie_antitone {t t' : ℝ≥0} (ht : t ≤ t') : baseLie t' ≤ baseLie t := by
  apply IntegralModel.lieLattice_le_of_unramified (P.moyPrasadModel_isSmooth hG hP h x t')
  rw [P.moyPrasadModel_unramifiedIntegralPoints hG hP h x t',
    P.moyPrasadModel_unramifiedIntegralPoints hG hP h x t]
  exact BruhatTits.IntegralModels.minimalCongruentMoyPrasad_antitone
    (chosenLift).buildingData (chosenLift).centralizer_isTorus ((chosenLift).e x) ht

private theorem baseLie_mem_iff (t : ℝ≥0) (X : GenericLie ↥𝒪[F] G) :
    GenericLie.baseChangeMap ↥𝒪[F] O K G X ∈ upstairsLie t ↔ X ∈ baseLie t := by
  rw [upstairsLie_eq P hG hP h x t]
  exact (depthModel t).baseChangeMap_mem_lieLattice_baseChangeUnramified_iff X

include hP in
private theorem extend_mem_points (t : ℝ≥0) {g : rationalPoints G} (hg : g ∈ basePoints t) :
    rationalExtend F K G g ∈ upstairsPoints t := by
  rw [← (chosenLift).comap_minimalCongruentMoyPrasad_eq hP h x t] at hg
  exact hg

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 180000

private theorem class_of_comp_eq {A B C D : Type u} [Group A] [Group B] [Group C] [Group D]
    {φ : A →* B} {φK : C →* D} {f : A →* C} {d : B →* D}
    (he : φK.comp f = d.comp φ) (a : A) {b : B} (hb : φ a = b) :
    φK (f a) = d b :=
  (DFunLike.congr_fun he a).trans (congrArg d hb)

set_option maxRecDepth 1200 in
set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem extend_comparison_class {N M : IntegralModel ↥𝒪[F] F G}
    (hN : N.IsSmooth) {n m : ℕ+} (hnm : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ))
    (hL : N.lieLatticeAt m ≤ M.lieLatticeAt n)
    (hLK : N.baseChangeUnramified.lieLatticeAt m ≤ M.baseChangeUnramified.lieLatticeAt n)
    {a : N.congruenceSubgroupAt n} {Z : N.lieLatticeAt n}
    (hZ : truncatedCongruenceLieHom hN hnm hm hL a =
      Multiplicative.ofAdd (Submodule.Quotient.mk Z)) :
    truncatedCongruenceLieHom (N := N.baseChangeUnramified) (M := M.baseChangeUnramified)
        (N.isSmooth_baseChange O K hN) hnm hm hLK
        (N.unramifiedCongruenceSubgroupExtend n a) =
      Multiplicative.ofAdd (Submodule.Quotient.mk ⟨GenericLie.baseChange ↥𝒪[F] O G Z,
        N.baseChangeUnramified_mem_lieLatticeAt n Z.property⟩) := by
  let φ := truncatedCongruenceLieHom hN hnm hm hL
  let φK := truncatedCongruenceLieHom (N := N.baseChangeUnramified) (M := M.baseChangeUnramified)
    (N.isSmooth_baseChange O K hN) hnm hm hLK
  let f := N.unramifiedCongruenceSubgroupExtend n
  let extend := (N.unramifiedTruncatedCongruenceLieQuotientMap M n).toAddMonoidHom.toMultiplicative
  have he₀ := truncatedCongruenceLieUnramifiedCompatibility F G M N hN n m hnm hm hL hLK
  have he : φK.comp f = extend.comp φ := by
    exact he₀
  let q : N.truncatedCongruenceLieQuotient M n := Submodule.Quotient.mk Z
  let qK : N.baseChangeUnramified.truncatedCongruenceLieQuotient M.baseChangeUnramified n :=
    Submodule.Quotient.mk ⟨GenericLie.baseChange ↥𝒪[F] O G Z,
      N.baseChangeUnramified_mem_lieLatticeAt n Z.property⟩
  have hclass : φK (f a) = extend (Multiplicative.ofAdd q) :=
    class_of_comp_eq (φ := φ) (φK := φK) (f := f) (d := extend) he a hZ
  have hmk : extend (Multiplicative.ofAdd q) = Multiplicative.ofAdd qK := rfl
  exact hclass.trans hmk

set_option maxRecDepth 1200 in
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem baseComparison_commutes {N M : IntegralModel ↥𝒪[F] F G}
    {J : Subgroup (rationalPoints G)} {Lr Ls : Submodule ↥𝒪[F] (GenericLie ↥𝒪[F] G)}
    {JK : Subgroup (rationalPoints (baseChanged F K G))}
    {LrK LsK : Submodule O (GenericLie O (baseChanged F K G))}
    (hN : N.IsSmooth) {n m : ℕ+} (hnm : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ))
    (hL : N.lieLatticeAt m ≤ M.lieLatticeAt n)
    (hLK : N.baseChangeUnramified.lieLatticeAt m ≤ M.baseChangeUnramified.lieLatticeAt n)
    (hJ : J = N.congruenceSubgroupAt n)
    (hLr : Lr = N.lieLatticeAt n) (hLs : Ls = M.lieLatticeAt n)
    (hJK : JK = N.baseChangeUnramified.congruenceSubgroupAt n)
    (hLrK : LrK = N.baseChangeUnramified.lieLatticeAt n)
    (hLsK : LsK = M.baseChangeUnramified.lieLatticeAt n) :
    MoyPrasadHom.Commutes (rationalExtend F K G) (GenericLie.baseChangeMap ↥𝒪[F] O K G)
      (MoyPrasadHom.ofTruncatedCongruenceLieHom hN hnm hm hL hJ hLr hLs)
      (MoyPrasadHom.ofTruncatedCongruenceLieHom (N.isSmooth_baseChange O K hN)
        hnm hm hLK hJK hLrK hLsK) := by
  intro g gK hgK X XK hXK hX
  let a : N.congruenceSubgroupAt n := ⟨g.val, hJ ▸ g.property⟩
  let Z : N.lieLatticeAt n := ⟨X.val, hLr ▸ X.property⟩
  have hz := (comparison_apply_iff (N := N) (M := M) hN hnm hm hL hJ hLr hLs
    (a := a) (X := Z) rfl rfl).1 hX
  let ZK : N.baseChangeUnramified.lieLatticeAt n :=
    ⟨GenericLie.baseChange ↥𝒪[F] O G Z, N.baseChangeUnramified_mem_lieLatticeAt n Z.property⟩
  have hzK := extend_comparison_class (N := N) (M := M) (n := n) (m := m)
    (a := a) (Z := Z) hN hnm hm hL hLK hz
  apply (comparison_apply_iff (N := N.baseChangeUnramified) (M := M.baseChangeUnramified)
    (N.isSmooth_baseChange O K hN) hnm hm hLK hJK hLrK hLsK
    (a := N.unramifiedCongruenceSubgroupExtend n a) (X := ZK) hgK.symm hXK.symm).2
  exact hzK

set_option maxRecDepth 1200 in
set_option maxHeartbeats 850000 in
private theorem baseComparison_specified {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)
    {r s : ℝ≥0} {φ : P.BaseMoyPrasadHom hG hP h x r s}
    (D : L.buildingData.MoyPrasadCongruenceData L.centralizer_isTorus (L.e x) r s)
    (hp : ∀ (v : ℝ≥0) (g : rationalPoints G), g ∈ basePoints v →
      rationalExtend F K G g ∈ L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) v)
    (hl : ∀ (v : ℝ≥0) (Z : GenericLie ↥𝒪[F] G), Z ∈ baseLie v →
      GenericLie.baseChangeMap ↥𝒪[F] O K G Z ∈
        L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) v)
    (hC : MoyPrasadHom.Commutes (rationalExtend F K G) (GenericLie.baseChangeMap ↥𝒪[F] O K G)
      φ D.hom) : P.IsMoyPrasadCongruenceHomInLift hG hP h x L (r := r) (s := s) φ := by
  have hD : L.buildingData.IsMoyPrasadCongruenceHom L.centralizer_isTorus (L.e x)
      (r := r) (s := s) D.hom := by
    unfold MaximalUnramified.BuildingData.IsMoyPrasadCongruenceHom
    with_reducible exact ⟨D, rfl⟩
  have hcompat : P.IsUnramifiedMoyPrasadCompatible hG hP h x L (r := r) (s := s) φ D.hom := by
    unfold ParahoricBuildingData.IsUnramifiedMoyPrasadCompatible
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · with_reducible exact hp
    · with_reducible exact hl
    · with_reducible exact hC
  unfold ParahoricBuildingData.IsMoyPrasadCongruenceHomInLift
  with_reducible exact Exists.intro D.hom (And.intro hD hcompat)

set_option maxRecDepth 1200 in
set_option maxHeartbeats 4000000 in
private theorem baseComparison_unique {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)
    {r s : ℝ≥0} {φ ψ : P.BaseMoyPrasadHom hG hP h x r s}
    {φK : L.buildingData.UnramifiedMoyPrasadHom L.centralizer_isTorus (L.e x) r s}
    (hmem : ∀ (X : GenericLie ↥𝒪[F] G),
      GenericLie.baseChangeMap ↥𝒪[F] O K G X ∈
        L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) s → X ∈ baseLie s)
    (hφ : P.IsUnramifiedMoyPrasadCompatible hG hP h x L (r := r) (s := s) φ φK)
    (hψ : P.IsUnramifiedMoyPrasadCompatible hG hP h x L (r := r) (s := s) ψ φK) : ψ = φ := by
  obtain ⟨hp, hl, hψC⟩ := hψ
  have hφC := hφ.2.2
  refine comparison_eq_of_commutes (φ := φ) (ψ := ψ) (φ' := φK)
    (f := rationalExtend F K G) (d := GenericLie.baseChangeMap ↥𝒪[F] O K G) ?_ ?_ ?_ ?_ ?_
  · with_reducible exact hp r
  · intro X hX
    have hX' := (Submodule.mem_toAddSubgroup (baseLie r) (x := X)).mp hX
    have hXK := hl r X hX'
    exact (Submodule.mem_toAddSubgroup
      (L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) r)).mpr hXK
  · intro X hX
    have hX' := (Submodule.mem_toAddSubgroup
      (L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) s)
      (x := GenericLie.baseChangeMap ↥𝒪[F] O K G X)).mp hX
    have hXF := hmem X hX'
    exact (Submodule.mem_toAddSubgroup (baseLie s)).mpr hXF
  · with_reducible exact hφC
  · with_reducible exact hψC

private theorem eq_of_compatible_exists {A B : Type u} {S : B → Prop} {C : A → B → Prop}
    {φ ψ : A} (hS : ∀ a b, S a → S b → b = a)
    (hC : ∀ b, C φ b → C ψ b → ψ = φ)
    (hφ : ∃ b, S b ∧ C φ b) (hψ : ∃ b, S b ∧ C ψ b) : ψ = φ := by
  obtain ⟨a, ha, hCa⟩ := hφ
  obtain ⟨b, hb, hCb⟩ := hψ
  have he := hS a b ha hb
  subst b
  exact hC a hCa hCb

set_option maxRecDepth 1200 in
set_option maxHeartbeats 850000 in
private theorem baseSpecifiedHom_unique {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)
    {r s : ℝ≥0} {φ ψ : P.BaseMoyPrasadHom hG hP h x r s}
    (hmem : ∀ (X : GenericLie ↥𝒪[F] G),
      GenericLie.baseChangeMap ↥𝒪[F] O K G X ∈
        L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) s → X ∈ baseLie s)
    (hφ : P.IsMoyPrasadCongruenceHomInLift hG hP h x L (r := r) (s := s) φ)
    (hψ : P.IsMoyPrasadCongruenceHomInLift hG hP h x L (r := r) (s := s) ψ) : ψ = φ := by
  unfold ParahoricBuildingData.IsMoyPrasadCongruenceHomInLift at hφ hψ
  with_reducible
    exact eq_of_compatible_exists
      (S := fun b : L.buildingData.UnramifiedMoyPrasadHom L.centralizer_isTorus (L.e x) r s =>
        L.buildingData.IsMoyPrasadCongruenceHom L.centralizer_isTorus (L.e x)
          (r := r) (s := s) b)
      (C := fun (a : P.BaseMoyPrasadHom hG hP h x r s)
          (b : L.buildingData.UnramifiedMoyPrasadHom L.centralizer_isTorus (L.e x) r s) =>
        P.IsUnramifiedMoyPrasadCompatible hG hP h x L (r := r) (s := s) a b)
      (φ := φ) (ψ := ψ)
      (fun a b ha hb => upstairsSpecifiedHom_unique L.buildingData L.centralizer_isTorus (L.e x)
        (r := r) (s := s) (φ := a) (ψ := b) ha hb)
      (fun b => baseComparison_unique P hG hP h x L (r := r) (s := s) (φ := φ) (ψ := ψ)
        (φK := b) hmem)
      hφ hψ

set_option maxRecDepth 1600 in
set_option maxHeartbeats 1600000 in
private theorem baseCongruenceExistence : BaseMoyPrasadCongruenceExistenceStatement.{u} := by
  intro F _ _ _ _ G _ P hG hP h x r s hrs hRange
  refine ⟨upstairsLie_eq P hG hP h x, ?_⟩
  obtain ⟨r₀, k, h₀, hk, hr, hupper⟩ := hRange
  let n : ℕ+ := ⟨k, hk⟩
  let s₀ : ℝ≥0 := s - (n : ℕ)
  have hshift : s₀ + (n : ℕ) = s := sub_shift_add (n := n) hr hrs
  let N := P.moyPrasadModel hG hP h x r₀
  let M := P.moyPrasadModel hG hP h x s₀
  have hN := P.moyPrasadModel_isSmooth hG hP h x r₀
  have hM := P.moyPrasadModel_isSmooth hG hP h x s₀
  let L := P.unramifiedApartmentLift.2
  let D := mkCongruenceData L.buildingData L.centralizer_isTorus (L.e x) (n := n)
    h₀ hr hrs hupper (baseChangedDepthModel P hG hP h x r₀) (baseChangedDepthModel P hG hP h x s₀)
  have hJ : P.minimalCongruentMoyPrasad h x r = N.congruenceSubgroupAt n :=
    hr.symm ▸ (baseModel_congruence P hG hP h x r₀ n).symm
  have hJs : P.minimalCongruentMoyPrasad h x s = M.congruenceSubgroupAt n :=
    hshift ▸ (baseModel_congruence P hG hP h x s₀ n).symm
  have hLr : P.moyPrasadLie hG hP h x r = N.lieLatticeAt n :=
    hr.symm ▸ baseModel_lie_shift P hG hP h x r₀ n
  have hLs : P.moyPrasadLie hG hP h x s = M.lieLatticeAt n :=
    hshift ▸ baseModel_lie_shift P hG hP h x s₀ n
  have hdepth : s ≤ r₀ + ((n + n : ℕ+) : ℕ) := by
    rw [PNat.add_coe, Nat.cast_add, ← two_mul]
    exact hupper
  have hL : N.lieLatticeAt (n + n) ≤ M.lieLatticeAt n := by
    rw [← baseModel_lie_shift P hG hP h x r₀ (n + n), ← hLs]
    exact baseLie_antitone P hG hP h x hdepth
  have hp : N.congruenceSubgroupAt (n + n) ≤ M.congruenceSubgroupAt n := by
    rw [baseModel_congruence P hG hP h x r₀ (n + n), ← hJs]
    exact basePoints_antitone P hP h x hdepth
  have hstart : r₀ ≤ s₀ := le_tsub_of_add_le_right (hr.symm.le.trans hrs)
  obtain ⟨f⟩ : Nonempty (M.Hom N (𝟙 G)) := by
    refine unramifiedSmoothHomExtension F G G (𝟙 G) M N hM (fun g hg => ?_)
    rw [CategoryTheory.Functor.map_id]
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
    rw [P.moyPrasadModel_unramifiedIntegralPoints hG hP h x s₀] at hg
    rw [P.moyPrasadModel_unramifiedIntegralPoints hG hP h x r₀]
    exact BruhatTits.IntegralModels.minimalCongruentMoyPrasad_antitone
      L.buildingData L.centralizer_isTorus (L.e x) hstart hg
  let φ : P.BaseMoyPrasadHom hG hP h x r s :=
    MoyPrasadHom.ofTruncatedCongruenceLieHom hN (le_twice n) (twice_bound n) hL hJ hLr hLs
  obtain ⟨hsurj, hker⟩ := comparison_properties hN hM f (le_twice n) (twice_bound n)
    hL hp hJ hJs hLr hLs
  have hLK : N.baseChangeUnramified.lieLatticeAt (n + n) ≤
      M.baseChangeUnramified.lieLatticeAt n := D.lattice_bound
  have hC := baseComparison_commutes (N := N) (M := M) (n := n) (m := n + n)
    hN (le_twice n) (twice_bound n) hL hLK hJ hLr hLs
    D.points_eq D.source_lie_eq D.denominator_lie_eq
  have hφ := baseComparison_specified P hG hP h x L (r := r) (s := s) (φ := φ) D
    (fun v _ hg => extend_mem_points P hP h x v hg)
    (fun v Z hZ => (baseLie_mem_iff P hG hP h x v Z).2 hZ) hC
  refine ⟨φ, hφ, hsurj, hker, ?_⟩
  intro ψ hψ
  exact baseSpecifiedHom_unique P hG hP h x L (r := r) (s := s) (φ := φ) (ψ := ψ)
    (fun X => (baseLie_mem_iff P hG hP h x s X).1) hφ hψ

end Base

/-- The specified Moy–Prasad congruence homomorphism in alternative (2) is independent
of the smooth starting models and descends uniquely through the chosen unramified lift. -/
theorem moyPrasadCongruenceExistence : MoyPrasadCongruenceExistenceStatement.{u} :=
  ⟨unramifiedCongruenceExistence, baseCongruenceExistence⟩

end Langlands.Geometry.Building
