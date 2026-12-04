import Langlands.Geometry.Building.KPMoyPrasadAgreement
import Langlands.BruhatTits.IntegralModels.MinimalCongruentFactorModels
import Langlands.BruhatTits.IntegralModels.MinimalCongruentCell
import Langlands.BruhatTits.IntegralModels.MultipliableRootBlockModels
import Langlands.Geometry.Building.KPUnramifiedMoyPrasadAssemblyProof
import Langlands.GroupScheme.IntegralModel.CongruenceLieFunctorialityProof
import Langlands.GroupScheme.IntegralModel.CongruenceLieTruncationProof
import Langlands.GroupScheme.IntegralModel.CongruenceModelLieLatticeProof
import Langlands.GroupScheme.Dilatation.StructureProof
import Langlands.GroupScheme.IntegralModel.FixedFieldExtension
import Langlands.GroupScheme.IntegralModel.LieLatticeDescent
import Langlands.GroupScheme.IntegralModel.SmoothHomExtensionProof
import Langlands.GroupScheme.IntegralModel.VectorModelLieLattice
import Langlands.GroupScheme.Rational.A2OrbitGeneration
import Langlands.GroupScheme.Rational.RootSubgroupRepresentability

/-! # Proof of the agreement of the two Moy–Prasad comparisons -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.BruhatTits.IntegralModels
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

section Congruence

variable {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {G H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- Naturality at the unprojected levels transports the actual Lie representative. -/
private theorem congruenceClass_map {M : IntegralModel R K G} {N : IntegralModel R K H}
    {j : G ⟶ H} (inc : M.Hom N j) (hM : M.IsSmooth) (hN : N.IsSmooth)
    {n m : ℕ+} (hnm : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ))
    (g : M.congruenceSubgroupAt n) (X : M.lieLatticeAt n)
    (hX : M.congruenceLieHom hM hnm hm g =
      Multiplicative.ofAdd (Submodule.Quotient.mk X)) :
    ∃ Y : N.lieLatticeAt n, (Y : GenericLie R H) = GenericLie.map R j X ∧
      N.congruenceLieHom hN hnm hm (inc.congruenceSubgroupMap n g) =
        Multiplicative.ofAdd (Submodule.Quotient.mk Y) := by
  have hmap : M.lieLatticeAt n ≤ (N.lieLatticeAt n).comap (GenericLie.map R j) := by
    refine Submodule.smul_le.mpr fun a ha Z hz => ?_
    change GenericLie.map R j (a • Z) ∈ N.lieLatticeAt n
    rw [LinearMap.map_smul]
    exact Submodule.smul_mem_smul ha (inc.map_lieLattice_le (Submodule.mem_map_of_mem hz))
  let Y : N.lieLatticeAt n := ⟨GenericLie.map R j X, hmap X.property⟩
  have he := DFunLike.congr_fun (inc.congruenceLieHom_naturality hM hN hnm hm) g
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hX] at he
  exact ⟨Y, rfl, he.trans
    (congrArg Multiplicative.ofAdd (congrArg Submodule.Quotient.mk (Subtype.ext rfl)))⟩

/-- After truncation and the identifications of the depth lattices, the value is still
the class of the original representative. -/
private theorem depthComparison_class {N M : IntegralModel R K G} {n m : ℕ+}
    {J : Subgroup (rationalPoints G)} {Lr Ls : Submodule R (GenericLie R G)}
    (hN : N.IsSmooth) (hnm : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ))
    (hL : N.lieLatticeAt m ≤ M.lieLatticeAt n)
    (hJ : J = N.congruenceSubgroupAt n) (hr : Lr = N.lieLatticeAt n)
    (hs : Ls = M.lieLatticeAt n) (g : J) (a : N.congruenceSubgroupAt n)
    (ha : (a : rationalPoints G) = g) (X : N.lieLatticeAt n) (Y : Lr)
    (hY : (X : GenericLie R G) = Y)
    (hX : N.congruenceLieHom hN hnm hm a =
      Multiplicative.ofAdd (Submodule.Quotient.mk X)) :
    MoyPrasadHom.ofTruncatedCongruenceLieHom hN hnm hm hL hJ hr hs g =
      Multiplicative.ofAdd (QuotientAddGroup.mk Y) := by
  subst J
  subst Lr
  subst Ls
  cases (show a = g from Subtype.ext ha)
  cases (show X = Y from Subtype.ext hY)
  apply Multiplicative.toAdd.injective
  change Multiplicative.toAdd (IntegralModel.truncatedCongruenceLieHom hN hnm hm hL a) = _
  rw [IntegralModel.truncatedCongruenceLieHom_apply, hX]
  rfl

/-- A homomorphism equal to the truncated comparison sends a point to the class of a
representative of its congruence class. -/
private theorem truncated_class {N M : IntegralModel R K G} (hN : N.IsSmooth) {n m : ℕ+}
    (hnm : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ)) (hL : N.lieLatticeAt m ≤ M.lieLatticeAt n)
    (g : N.congruenceSubgroupAt n) (X : N.lieLatticeAt n)
    (hX : N.congruenceLieHom hN hnm hm g = Multiplicative.ofAdd (Submodule.Quotient.mk X))
    (φ : MoyPrasadHom (N.congruenceSubgroupAt n) (N.lieLatticeAt n).toAddSubgroup
      (M.lieLatticeAt n).toAddSubgroup)
    (hφ : φ = IntegralModel.truncatedCongruenceLieHom hN hnm hm hL) :
    φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) := by
  subst hφ
  apply Multiplicative.toAdd.injective
  change Multiplicative.toAdd (IntegralModel.truncatedCongruenceLieHom hN hnm hm hL g) = _
  rw [IntegralModel.truncatedCongruenceLieHom_apply, hX]
  rfl

end Congruence

section RootModels

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H U : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
  [IsAffineHom H.X.hom] [IsAffineHom U.X.hom]

local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F

private local instance : IsDiscreteValuationRing O :=
  (fixedFieldIntegers_strictHenselian F).1

/-- Inclusion of the integral points of two congruence models gives inclusion of their
scaled Lie lattices. -/
private theorem lieLatticeAt_le_of_points_le
    {N M : IntegralModel O K U} (hN : N.IsSmooth) {n m : ℕ+}
    (h : N.congruenceSubgroupAt m ≤ M.congruenceSubgroupAt n) :
    N.lieLatticeAt m ≤ M.lieLatticeAt n := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let N' := N.congruenceModel hπ (m : ℕ)
  let M' := M.congruenceModel hπ (n : ℕ)
  have hN' : N'.IsSmooth :=
    (IntegralModel.dilatationStructure.2 O K U N π hπ hN m).1
  have hpts : N'.integralPoints ≤ M'.integralPoints := by
    intro g hg
    exact (M.integralPoints_congruenceModel hπ n).symm ▸
      h ((N.integralPoints_congruenceModel hπ m) ▸ hg)
  obtain ⟨inc⟩ := IntegralModel.fixedField_hasSmoothHomExtension
    IntegralModel.smoothHomExtension F U U (𝟙 U) N' M' hN' (by
      intro g hg
      simpa only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id] using hpts hg)
  calc
    N.lieLatticeAt m = N'.lieLattice :=
      (IntegralModel.congruenceModelLieLattice O K U N π hπ m).symm
    _ ≤ M'.lieLattice := inc.lieLattice_le_of_id
    _ = M.lieLatticeAt n := IntegralModel.congruenceModelLieLattice O K U M π hπ n

/-- The two nonnegative starting depths of the ambient congruence comparison also give
admissible congruence models on each indivisible root block. -/
private theorem exists_rootCongruenceData
    (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z)
    (x : B.Apartment) {r s : ℝ≥0} (D : B.MoyPrasadCongruenceData hT x r s)
    (a : B.IndivisibleRoot) (j : U ⟶ H)
    (hj : (RelativeRoot.subgroup B.i a.1).IsRepresentedBy j)
    (hjInj : Function.Injective (rationalPoints.map j)) :
    ∃ E : B.MoyPrasadRootCongruenceData x a r s j, E.n = D.n := by
  let n := D.n
  have hnr : ((n : ℕ) : ℝ≥0) ≤ r := by
    rw [D.depth_eq]
    simp [n]
  have hns := hnr.trans D.depth_le
  have hsShift : s - (n : ℕ) + (n : ℕ) = s := tsub_add_cancel_of_le hns
  obtain ⟨N, hN, _, hpN, hcN⟩ :=
    exists_rootBlockModel multipliableRootBlockModel B x a.1 j hj D.r₀
  obtain ⟨M, hM, _, hpM, hcM⟩ :=
    exists_rootBlockModel multipliableRootBlockModel B x a.1 j hj (s - (n : ℕ))
  have hrReal : (r : ℝ) = (D.r₀ : ℝ) + (n : ℕ) := by exact_mod_cast D.depth_eq
  have hsBound : (s : ℝ) ≤ (D.r₀ : ℝ) + 2 * (n : ℕ) := by exact_mod_cast D.upper_bound
  have hm : (s : ℝ) ≤ ((D.r₀ + ((n + n : ℕ+) : ℕ) : ℝ≥0) : ℝ) := by
    push_cast [PNat.add_coe]
    linarith
  have hcong : N.congruenceSubgroupAt (n + n) ≤ M.congruenceSubgroupAt n := by
    intro g hg
    have hmap : rationalPoints.map j g ∈
        ((N.congruenceSubgroupAt (n + n)).map (rationalPoints.map j) : Set (rationalPoints H)) :=
      ⟨g, hg, rfl⟩
    rw [hcN (n + n)] at hmap
    have hg' := B.apartment.filtrationBlock_antitone x a.1.1 hm hmap
    rw [← hsShift] at hg'
    beta_reduce at hg'
    rw [← hcM n] at hg'
    obtain ⟨g', hg', hgg'⟩ := hg'
    exact hjInj hgg' ▸ hg'
  refine ⟨{
    n := n
    upper_bound := by linarith
    source := N
    denominator := M
    source_smooth := hN
    denominator_smooth := hM
    source_points := by rw [hpN, show (r : ℝ) - (n : ℕ) = D.r₀ by linarith]
    denominator_points := by rw [hpM, NNReal.coe_sub hns, NNReal.coe_natCast]
    source_congruence := ?_
    denominator_congruence := ?_
    lattice_bound := lieLatticeAt_le_of_points_le hN hcong }, rfl⟩
  · apply SetLike.coe_injective
    rw [hcN n, ← D.depth_eq]
    exact (B.coe_assemblyPieceGroup hT x r (some a)).symm
  · apply SetLike.coe_injective
    rw [hcM n, hsShift]
    exact (B.coe_assemblyPieceGroup hT x s (some a)).symm

end RootModels

section Factors

open MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z)
  (x : B.Apartment) {r s : ℝ≥0}

/-- Agreement on every positive-depth factor gives agreement on the entire group. -/
private theorem eq_of_factor_points (hr : 0 < r)
    {φ ψ : B.UnramifiedMoyPrasadHom hT x r s}
    (hfactor : ∀ (o : Option B.IndivisibleRoot) (g : B.minimalCongruentMoyPrasad hT x r),
      (g : rationalPoints H) ∈ B.assemblyPieceGroup hT x r o → φ g = ψ g) :
    φ = ψ := by
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  obtain ⟨ν, hν⟩ := B.exists_genericCocharacter
  obtain ⟨nneg, npos, neg, pos, _, hneg, _, hpos, _⟩ := B.exists_assemblyIndex hν
  apply MonoidHom.ext
  intro g
  obtain ⟨p, hp, hprod⟩ := B.minimalCongruentMoyPrasad_exists_orderedFactors hT x r hr ν hν
    (fun j => (neg j).1) (fun j => (pos j).1) hneg hpos g.property
  let a (j : Fin (nneg + (npos + 1))) : B.minimalCongruentMoyPrasad hT x r :=
    ⟨p j, minimalCongruentFactorSet_subset B hT x r _ (hp j)⟩
  have he : (List.ofFn a).prod = g := by
    apply Subtype.ext
    change (B.minimalCongruentMoyPrasad hT x r).subtype (List.ofFn a).prod = g.val
    rw [map_list_prod, List.map_ofFn]
    exact hprod
  have hval (j : Fin (nneg + (npos + 1))) : φ (a j) = ψ (a j) := by
    apply hfactor (assemblyIndex neg pos j)
    change p j ∈ (B.assemblyPieceGroup hT x r (assemblyIndex neg pos j) : Set (rationalPoints H))
    rw [B.coe_assemblyPieceGroup, ← orderedIntegralIndex_eq_map_assemblyIndex neg pos j]
    exact hp j
  rw [← he]
  simp only [map_list_prod, List.map_ofFn]
  exact congrArg (fun u => (List.ofFn u).prod) (funext hval)

end Factors

section Unramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z)
  (x : B.Apartment) {r s : ℝ≥0}

local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F
local notation "T" => B.centralizerTorus hT
local notation "J" => B.minimalCongruentMoyPrasad hT x
local notation "V" => B.moyPrasadDepthLie hT x

private theorem level_le_double (n : ℕ+) : n ≤ n + n := by
  rw [← PNat.coe_le_coe, PNat.add_coe]
  exact Nat.le_add_right _ _

private theorem double_level_bound (n : ℕ+) : ((n + n : ℕ+) : ℕ) ≤ 2 * (n : ℕ) := by
  rw [PNat.add_coe, two_mul]

private theorem level_le_two_mul (n : ℕ+) : n ≤ 2 * n := by
  rw [← PNat.coe_le_coe, PNat.mul_coe, PNat.val_ofNat]
  omega

private theorem two_mul_level_bound (n : ℕ+) : ((2 * n : ℕ+) : ℕ) ≤ 2 * (n : ℕ) := by
  rw [PNat.mul_coe, PNat.val_ofNat]

private theorem two_mul_level_eq (n : ℕ+) : 2 * n = n + n := by
  apply PNat.eq
  rw [PNat.mul_coe, PNat.add_coe, PNat.val_ofNat, two_mul]

private theorem ambientClass (D : B.MoyPrasadCongruenceData hT x r s)
    {n m : ℕ+} (hn : n = D.n) (hm : m = n + n)
    (hnm : n ≤ m) (hmBound : (m : ℕ) ≤ 2 * (n : ℕ))
    (g : J r) (a : D.source.model.congruenceSubgroupAt n)
    (ha : (a : rationalPoints H) = g) (X : D.source.model.lieLatticeAt n)
    (hX : D.source.model.congruenceLieHom D.source.smooth hnm hmBound a =
      Multiplicative.ofAdd (Submodule.Quotient.mk X)) :
    ∃ Y : V r, (Y : GenericLie O H) = X ∧
      D.hom g = Multiplicative.ofAdd (QuotientAddGroup.mk Y) := by
  subst n
  subst m
  have hXr : (X : GenericLie O H) ∈ V r := D.source_lie_eq.symm ▸ X.property
  exact ⟨⟨X.val, hXr⟩, rfl, depthComparison_class D.source.smooth hnm hmBound D.lattice_bound
    D.points_eq D.source_lie_eq D.denominator_lie_eq g a ha X ⟨X.val, hXr⟩ rfl hX⟩

/-- A homomorphism agrees with the congruence comparison at a point coming from a smooth
model mapping into the ambient source model, once its value there is the class of the
transported representative. -/
private theorem eq_of_transported_class (D : B.MoyPrasadCongruenceData hT x r s)
    {ψ : B.UnramifiedMoyPrasadHom hT x r s}
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] {j : U ⟶ H}
    {N : IntegralModel O K U} (hN : N.IsSmooth) (inc : N.Hom D.source.model j)
    {n m : ℕ+} (hn : n = D.n) (hnm : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ)) (hmn : m = n + n)
    (z : N.congruenceSubgroupAt n) (X : N.lieLatticeAt n)
    (hcl : N.congruenceLieHom hN hnm hm z = Multiplicative.ofAdd (Submodule.Quotient.mk X))
    (g : J r) (hg : (g : rationalPoints H) = rationalPoints.map j z)
    (hψ : ∀ Y : V r, (Y : GenericLie O H) = GenericLie.map O j X →
      ψ g = Multiplicative.ofAdd (QuotientAddGroup.mk Y)) :
    ψ g = D.hom g := by
  obtain ⟨Y₀, hY₀, hclass⟩ := congruenceClass_map inc hN D.source.smooth hnm hm z X hcl
  obtain ⟨Y, hY, hD⟩ := ambientClass B hT x D hn hmn hnm hm g (inc.congruenceSubgroupMap n z)
    hg.symm Y₀ hclass
  exact (hψ Y (hY.trans hY₀)).trans hD.symm

/-! ### Root blocks -/

/-- The source model of a root-block datum at the ambient level maps into the ambient
source model. -/
private theorem rootBlock_source_points (D : B.MoyPrasadCongruenceData hT x r s)
    (a : B.IndivisibleRoot) {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom]
    {j : U ⟶ H} (E : B.MoyPrasadRootCongruenceData x a r s j) (hn : E.n = D.n) :
    ∀ u ∈ E.source.integralPoints, rationalPoints.map j u ∈ D.source.model.integralPoints := by
  have hrShift : (r : ℝ) - (E.n : ℕ) = D.r₀ := by
    have h : (r : ℝ) = (D.r₀ : ℝ) + (D.n : ℕ) := by exact_mod_cast D.depth_eq
    rw [hn]
    linarith
  intro u hu
  rw [D.source.points_eq]
  apply minimalCongruentFactorSet_subset B hT x D.r₀ (some a.1)
  have hm : rationalPoints.map j u ∈
      (E.source.integralPoints.map (rationalPoints.map j) : Set (rationalPoints H)) :=
    ⟨u, hu, rfl⟩
  rw [E.source_points, hrShift] at hm
  exact hm

/-- The value of the projected comparison of a root-block datum at a representative. -/
private theorem rootData_hom_class {a : B.IndivisibleRoot}
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] {j : U ⟶ H}
    (E : B.MoyPrasadRootCongruenceData x a r s j)
    (hnm : E.n ≤ E.n + E.n) (hm : ((E.n + E.n : ℕ+) : ℕ) ≤ 2 * (E.n : ℕ))
    (z : E.source.congruenceSubgroupAt E.n) (X : E.source.lieLatticeAt E.n)
    (hX : E.source.congruenceLieHom E.source_smooth hnm hm z =
      Multiplicative.ofAdd (Submodule.Quotient.mk X)) :
    E.hom B x z = Multiplicative.ofAdd (QuotientAddGroup.mk X) :=
  truncated_class E.source_smooth hnm hm E.lattice_bound z X hX (E.hom B x) rfl

/-- Agreement on a root block, given a root-block datum at the ambient level and the
extension of its inclusion to the ambient source model. -/
private theorem eq_on_rootBlock_of_data (D : B.MoyPrasadCongruenceData hT x r s)
    {ψ : B.UnramifiedMoyPrasadHom hT x r s} {a : B.IndivisibleRoot}
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] {j : U ⟶ H}
    (E : B.MoyPrasadRootCongruenceData x a r s j) (hn : E.n = D.n)
    (inc : E.source.Hom D.source.model j) {ρ : B.MoyPrasadRootHom hT x a r s}
    (hLr : (E.source.lieLatticeAt E.n).map (GenericLie.map O j) =
      B.moyPrasadRootBlockLie hT x a r)
    (hcomm : MoyPrasadHom.Commutes (rationalPoints.map j) (GenericLie.map O j).toAddMonoidHom
      (E.hom B x) ρ)
    (hρψ : MoyPrasadHom.Commutes (MonoidHom.id (rationalPoints H))
      (AddMonoidHom.id (GenericLie O H)) ρ ψ)
    (g : J r) (hg : (g : rationalPoints H) ∈ B.rootBlockSubgroup x r a.1) :
    ψ g = D.hom g := by
  have hmem : (g : rationalPoints H) ∈
      (E.source.congruenceSubgroupAt E.n).map (rationalPoints.map j) := by
    rw [E.source_congruence]
    exact hg
  obtain ⟨z, hzg⟩ : ∃ z : E.source.congruenceSubgroupAt E.n,
      rationalPoints.map j (z : rationalPoints U) = g := by
    obtain ⟨z, hz, hzg⟩ := hmem
    exact ⟨⟨z, hz⟩, hzg⟩
  have hnm := level_le_double E.n
  have hm := double_level_bound E.n
  obtain ⟨X, hX⟩ := Submodule.Quotient.mk_surjective _
    (Multiplicative.toAdd (E.source.congruenceLieHom E.source_smooth hnm hm z))
  have hcl : E.source.congruenceLieHom E.source_smooth hnm hm z =
      Multiplicative.ofAdd (Submodule.Quotient.mk X) :=
    Multiplicative.toAdd.injective hX.symm
  have hXR : GenericLie.map O j (X : GenericLie O U) ∈ B.moyPrasadRootBlockLie hT x a r :=
    hLr ▸ Submodule.mem_map_of_mem X.property
  have hρg := hcomm z ⟨(g : rationalPoints H), hg⟩ hzg.symm X ⟨_, hXR⟩ rfl
    (rootData_hom_class B x E hnm hm z X hcl)
  refine eq_of_transported_class B hT x D E.source_smooth inc hn hnm hm rfl z X hcl g
    hzg.symm ?_
  intro Y hY
  exact hρψ ⟨(g : rationalPoints H), hg⟩ g rfl ⟨_, hXR⟩ Y hY hρg

/-- The inclusion of a root-block source model extends to the ambient source model. -/
private theorem rootBlock_source_hom (D : B.MoyPrasadCongruenceData hT x r s)
    (a : B.IndivisibleRoot) {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom]
    {j : U ⟶ H} (E : B.MoyPrasadRootCongruenceData x a r s j) (hn : E.n = D.n) :
    Nonempty (E.source.Hom D.source.model j) :=
  IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F U H j
    E.source D.source.model E.source_smooth (rootBlock_source_points B hT x D a E hn)

/-- The specified root comparison identifies the source lattice of a root-block datum. -/
private theorem rootHom_lattice (a : B.IndivisibleRoot)
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] (j : U ⟶ H)
    (hj : (RelativeRoot.subgroup B.i a.1).IsRepresentedBy j)
    (E : B.MoyPrasadRootCongruenceData x a r s j)
    {ρ : B.MoyPrasadRootHom hT x a r s} (hρ : B.IsMoyPrasadRootHom hT x a ρ) :
    (E.source.lieLatticeAt E.n).map (GenericLie.map O j) = B.moyPrasadRootBlockLie hT x a r :=
  (hρ.1 U j hj E).1

/-- The specified root comparison is compatible with the comparison of a root-block datum. -/
private theorem rootHom_commutes (a : B.IndivisibleRoot)
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] (j : U ⟶ H)
    (hj : (RelativeRoot.subgroup B.i a.1).IsRepresentedBy j)
    (E : B.MoyPrasadRootCongruenceData x a r s j)
    {ρ : B.MoyPrasadRootHom hT x a r s} (hρ : B.IsMoyPrasadRootHom hT x a ρ) :
    MoyPrasadHom.Commutes (rationalPoints.map j) (GenericLie.map O j).toAddMonoidHom
      (E.hom B x) ρ :=
  (hρ.1 U j hj E).2.2

/-- Agreement on a root block, given the specified root comparison and a root-block datum. -/
private theorem eq_on_rootBlock_of_rootHom (D : B.MoyPrasadCongruenceData hT x r s)
    {ψ : B.UnramifiedMoyPrasadHom hT x r s} (a : B.IndivisibleRoot)
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] (j : U ⟶ H)
    (hj : (RelativeRoot.subgroup B.i a.1).IsRepresentedBy j)
    (E : B.MoyPrasadRootCongruenceData x a r s j) (hn : E.n = D.n)
    {ρ : B.MoyPrasadRootHom hT x a r s} (hρ : B.IsMoyPrasadRootHom hT x a ρ)
    (hρψ : MoyPrasadHom.Commutes (MonoidHom.id (rationalPoints H))
      (AddMonoidHom.id (GenericLie O H)) ρ ψ)
    (g : J r) (hg : (g : rationalPoints H) ∈ B.rootBlockSubgroup x r a.1) :
    ψ g = D.hom g :=
  eq_on_rootBlock_of_data B hT x D E hn (rootBlock_source_hom B hT x D a E hn).some
    (rootHom_lattice B hT x a j hj E hρ) (rootHom_commutes B hT x a j hj E hρ) hρψ g hg

/-- Agreement on a root block, given a closed representative of its root subgroup. -/
private theorem eq_on_rootBlock_of_rep (D : B.MoyPrasadCongruenceData hT x r s)
    {hr : 0 < r} {hrs : r ≤ s} {hs : s ≤ 2 * r} {hWeak : IsWeaklyInducedTorus F T}
    {φ : B.UnramifiedMoyPrasadHom hT x r s}
    (hφ : B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ)
    (a : B.IndivisibleRoot) {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom]
    (j : U ⟶ H) (hj : (RelativeRoot.subgroup B.i a.1).IsRepresentedBy j)
    (hjInj : Function.Injective (rationalPoints.map j))
    (g : J r) (hg : (g : rationalPoints H) ∈ B.rootBlockSubgroup x r a.1) :
    φ g = D.hom g := by
  obtain ⟨E, hn⟩ := exists_rootCongruenceData B hT x D a j hj hjInj
  obtain ⟨ρ, hρ, hρφ⟩ := hφ.2 a
  exact eq_on_rootBlock_of_rootHom B hT x D a j hj E hn hρ hρφ g hg

omit [IsAffineHom H.X.hom] in
/-- The rational points of a closed subgroup inject. -/
private theorem rationalPoints_map_injective_of_closed
    {U : GroupScheme (Spec (CommRingCat.of K))} {j : U ⟶ H} (hj : IsClosedSubgroup j) :
    Function.Injective (rationalPoints.map j) := by
  have : IsClosedImmersion j.hom.hom.left := hj
  exact rationalPoints_map_injective_of_mono j

private theorem eq_on_rootBlock (D : B.MoyPrasadCongruenceData hT x r s)
    {hr : 0 < r} {hrs : r ≤ s} {hs : s ≤ 2 * r} {hWeak : IsWeaklyInducedTorus F T}
    {φ : B.UnramifiedMoyPrasadHom hT x r s}
    (hφ : B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ)
    (a : B.IndivisibleRoot) (g : J r) (hg : (g : rationalPoints H) ∈ B.rootBlockSubgroup x r a.1) :
    φ g = D.hom g := by
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  obtain ⟨U, j, hj, hjc, -, -⟩ := subgroup_has_smooth_closed_representative
    B.isMaximalSplitTorus.isSplitSubtorus.1 B.i a.1.1 (mem_relativeRoots.mp a.1.2).1
  have : IsAffineHom U.X.hom := hjc.isAffineHom_source
  exact eq_on_rootBlock_of_rep B hT x D hφ a j hj (rationalPoints_map_injective_of_closed hjc) g hg

/-! ### The torus -/

private theorem one_le_of_data (D : B.MoyPrasadCongruenceData hT x r s) : 1 ≤ r := by
  have hn₁ : (1 : ℝ≥0) ≤ ((D.n : ℕ) : ℝ≥0) := by
    exact_mod_cast (Nat.succ_le_of_lt D.n.2)
  exact hn₁.trans (le_add_self.trans_eq D.depth_eq.symm)

private theorem floor_eq_of_data (D : B.MoyPrasadCongruenceData hT x r s) :
    ⌊r⌋₊ = (D.n : ℕ) := by
  calc
    ⌊r⌋₊ = ⌊D.r₀ + (D.n : ℕ)⌋₊ := congrArg Nat.floor D.depth_eq
    _ = (D.n : ℕ) := by
      rw [Nat.floor_add_natCast zero_le, Nat.floor_eq_zero.mpr D.r₀_lt_one, zero_add]

private theorem torusBase_eq_of_data (D : B.MoyPrasadCongruenceData hT x r s) :
    torusMoyPrasadBase r = D.r₀ := by
  unfold torusMoyPrasadBase
  rw [floor_eq_of_data B hT x D]
  exact tsub_eq_of_eq_add D.depth_eq

private theorem upper_of_data (D : B.MoyPrasadCongruenceData hT x r s) : s ≤ r + ⌊r⌋₊ := by
  have hd := D.depth_eq
  calc
    s ≤ D.r₀ + 2 * (D.n : ℕ) := D.upper_bound
    _ = r + ⌊r⌋₊ := by rw [floor_eq_of_data B hT x D, two_mul, ← add_assoc, ← hd]

/-- The model of the torus at the fractional depth maps into the ambient source model. -/
private theorem torus_source_points (D : B.MoyPrasadCongruenceData hT x r s) :
    ∀ u ∈ (minimalCongruentModel F T hT (torusMoyPrasadBase r)).val.integralPoints,
      rationalPoints.map B.centralizer.j u ∈ D.source.model.integralPoints := by
  intro u hu
  have hu' : u ∈ minimalCongruentPoints F T hT D.r₀ := by
    rw [← torusBase_eq_of_data B hT x D, ← (minimalCongruentModel F T hT _).property.2.2]
    exact hu
  rw [D.source.points_eq]
  apply minimalCongruentFactorSet_subset B hT x D.r₀ none
  exact ⟨u, hu', rfl⟩

end Unramified

section TorusClass

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffine T.X.left]
  (hT : IsTorus T.toGrp)

attribute [local irreducible] IntegralModel.congruenceLieHom minimalCongruentModel

/-- The integer-shift torus comparison sends a point to the class of a representative of
its congruence class. -/
private theorem torusHom_class (hL : IntegralModel.CongruenceModelLieLatticeStatement.{u})
    {r s : ℝ≥0} (hr₁ : 1 ≤ r) (hs₁ : s ≤ r + ⌊r⌋₊)
    (hnm : torusMoyPrasadLevel r hr₁ ≤ 2 * torusMoyPrasadLevel r hr₁)
    (hm : ((2 * torusMoyPrasadLevel r hr₁ : ℕ+) : ℕ) ≤ 2 * (torusMoyPrasadLevel r hr₁ : ℕ))
    (z : minimalCongruentPoints F T hT r)
    (X : (minimalCongruentModel F T hT (torusMoyPrasadBase r)).val.lieLatticeAt
      (torusMoyPrasadLevel r hr₁))
    (hcl : (minimalCongruentModel F T hT (torusMoyPrasadBase r)).val.congruenceLieHom
      (minimalCongruentModel F T hT (torusMoyPrasadBase r)).property.1 hnm hm
      (MulEquiv.subgroupCongr (congruenceSubgroupAt_torusMoyPrasadLevel F T hT r hr₁).symm z) =
        Multiplicative.ofAdd (Submodule.Quotient.mk X))
    (hXT : (X : GenericLie (fixedFieldIntegers F) T.toGrp) ∈ minimalCongruentLie F T hT r) :
    minimalCongruentMoyPrasadHom F T hT hL r s hr₁ hs₁ z =
      Multiplicative.ofAdd (Submodule.Quotient.mk
        (⟨X.val, hXT⟩ : minimalCongruentLie F T hT r)) :=
  (minimalCongruentMoyPrasadHom_apply F T hT hL r s hr₁ hs₁ z).trans
    (congrArg (fun w => Multiplicative.ofAdd
      (minimalCongruentMoyPrasadLieMap F T hT hL r s hr₁ hs₁ (Multiplicative.toAdd w))) hcl)

/-- By agreement of the two torus comparisons, the weakly induced comparison is the
integer-shift comparison on representatives. -/
private theorem weaklyInducedTorusHom_eq
    (hAgreement : MinimalCongruentMoyPrasadAgreementStatement.{u})
    (hL : IntegralModel.CongruenceModelLieLatticeStatement.{u})
    (hF : IntegralModel.CongruenceLieFunctorialityStatement.{u})
    {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r) (hWeak : IsWeaklyInducedTorus F T)
    (hr₁ : 1 ≤ r) (hs₁ : s ≤ r + ⌊r⌋₊) (z : minimalCongruentPoints F T hT r) :
    moyPrasadWeaklyInducedTorusHom F T hT hr hrs hs hWeak z =
      minimalCongruentMoyPrasadHom F T hT hL r s hr₁ hs₁ z := by
  have he : minimalCongruentMoyPrasad F T hT hL hF r s hr₁ hrs hs₁ =
      (minimalCongruentMoyPrasadOfWeaklyInduced F T hT r s hr hrs hs hWeak).toMonoidHom :=
    hAgreement F T hT hWeak hL hF r s hr₁ hrs hs₁
  have h₁ : moyPrasadWeaklyInducedTorusHom F T hT hr hrs hs hWeak z =
      (minimalCongruentMoyPrasadOfWeaklyInduced F T hT r s hr hrs hs hWeak).toMonoidHom
        (QuotientGroup.mk z) := rfl
  rw [h₁, ← he]
  exact minimalCongruentMoyPrasad_mk F T hT hL hF r s hr₁ hrs hs₁ z

/-- The weakly induced torus comparison sends a point to the class of a representative of
its integer-shift class. -/
private theorem weaklyInducedTorusHom_class
    (hAgreement : MinimalCongruentMoyPrasadAgreementStatement.{u})
    {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r) (hWeak : IsWeaklyInducedTorus F T)
    (hr₁ : 1 ≤ r) (hs₁ : s ≤ r + ⌊r⌋₊)
    (hnm : torusMoyPrasadLevel r hr₁ ≤ 2 * torusMoyPrasadLevel r hr₁)
    (hm : ((2 * torusMoyPrasadLevel r hr₁ : ℕ+) : ℕ) ≤ 2 * (torusMoyPrasadLevel r hr₁ : ℕ))
    (z : minimalCongruentPoints F T hT r)
    (X : (minimalCongruentModel F T hT (torusMoyPrasadBase r)).val.lieLatticeAt
      (torusMoyPrasadLevel r hr₁))
    (hcl : (minimalCongruentModel F T hT (torusMoyPrasadBase r)).val.congruenceLieHom
      (minimalCongruentModel F T hT (torusMoyPrasadBase r)).property.1 hnm hm
      (MulEquiv.subgroupCongr (congruenceSubgroupAt_torusMoyPrasadLevel F T hT r hr₁).symm z) =
        Multiplicative.ofAdd (Submodule.Quotient.mk X))
    (hXT : (X : GenericLie (fixedFieldIntegers F) T.toGrp) ∈ minimalCongruentLie F T hT r) :
    moyPrasadWeaklyInducedTorusHom F T hT hr hrs hs hWeak z =
      Multiplicative.ofAdd (QuotientAddGroup.mk (⟨X.val, hXT⟩ : minimalCongruentLie F T hT r)) :=
  (weaklyInducedTorusHom_eq T hT hAgreement IntegralModel.congruenceModelLieLattice.{u}
    IntegralModel.congruenceLieFunctoriality.{u} hr hrs hs hWeak hr₁ hs₁ z).trans
    (torusHom_class T hT IntegralModel.congruenceModelLieLattice.{u} hr₁ hs₁ hnm hm z X hcl hXT)

end TorusClass

section UnramifiedTorus

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z)
  (x : B.Apartment) {r s : ℝ≥0}

local notation "T" => B.centralizerTorus hT
local notation "J" => B.minimalCongruentMoyPrasad hT x

/-- Agreement on the torus part, given the extension of the inclusion of the torus model
at the fractional depth to the ambient source model. -/
private theorem eq_on_torus_of_hom (hAgreement : MinimalCongruentMoyPrasadAgreementStatement.{u})
    (D : B.MoyPrasadCongruenceData hT x r s)
    {hr : 0 < r} {hrs : r ≤ s} {hs : s ≤ 2 * r} {hWeak : IsWeaklyInducedTorus F T}
    {φ : B.UnramifiedMoyPrasadHom hT x r s}
    (hφ : B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ)
    (hr₁ : 1 ≤ r) (hs₁ : s ≤ r + ⌊r⌋₊) (hn : torusMoyPrasadLevel r hr₁ = D.n)
    (inc : (minimalCongruentModel F T hT (torusMoyPrasadBase r)).val.Hom D.source.model
      B.centralizer.j)
    (z : minimalCongruentPoints F T hT r) (g : J r)
    (hg : (g : rationalPoints H) = rationalPoints.map B.centralizer.j z.1) :
    φ g = D.hom g := by
  have hnm := level_le_two_mul (torusMoyPrasadLevel r hr₁)
  have hm := two_mul_level_bound (torusMoyPrasadLevel r hr₁)
  obtain ⟨X, hX⟩ := Submodule.Quotient.mk_surjective _
    (Multiplicative.toAdd ((minimalCongruentModel F T hT (torusMoyPrasadBase r)).val.congruenceLieHom
      (minimalCongruentModel F T hT (torusMoyPrasadBase r)).property.1 hnm hm
      (MulEquiv.subgroupCongr (congruenceSubgroupAt_torusMoyPrasadLevel F T hT r hr₁).symm z)))
  have hcl : (minimalCongruentModel F T hT (torusMoyPrasadBase r)).val.congruenceLieHom
      (minimalCongruentModel F T hT (torusMoyPrasadBase r)).property.1 hnm hm
      (MulEquiv.subgroupCongr (congruenceSubgroupAt_torusMoyPrasadLevel F T hT r hr₁).symm z) =
        Multiplicative.ofAdd (Submodule.Quotient.mk X) :=
    Multiplicative.toAdd.injective hX.symm
  have hXT : (X : GenericLie (fixedFieldIntegers F) (B.centralizerTorus hT).toGrp) ∈
      minimalCongruentLie F T hT r :=
    lieLatticeAt_torusMoyPrasadLevel F T hT IntegralModel.congruenceModelLieLattice.{u} r hr₁ ▸
      X.property
  have htz := weaklyInducedTorusHom_class T hT hAgreement hr hrs hs hWeak hr₁ hs₁ hnm hm z X hcl
    hXT
  refine eq_of_transported_class B hT x D
    (minimalCongruentModel F T hT (torusMoyPrasadBase r)).property.1 inc hn hnm hm
    (two_mul_level_eq _) _ X hcl g hg ?_
  intro Y hY
  exact hφ.1 z g hg ⟨X.val, hXT⟩ Y hY htz

private theorem eq_on_torus (hAgreement : MinimalCongruentMoyPrasadAgreementStatement.{u})
    (D : B.MoyPrasadCongruenceData hT x r s)
    {hr : 0 < r} {hrs : r ≤ s} {hs : s ≤ 2 * r} {hWeak : IsWeaklyInducedTorus F T}
    {φ : B.UnramifiedMoyPrasadHom hT x r s}
    (hφ : B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ)
    (z : minimalCongruentPoints F T hT r) (g : J r)
    (hg : (g : rationalPoints H) = rationalPoints.map B.centralizer.j z.1) :
    φ g = D.hom g := by
  have hr₁ := one_le_of_data B hT x D
  have hn : torusMoyPrasadLevel r hr₁ = D.n := Subtype.ext (floor_eq_of_data B hT x D)
  obtain ⟨inc⟩ := IntegralModel.fixedField_hasSmoothHomExtension
    IntegralModel.smoothHomExtension F (B.centralizerTorus hT).toGrp H B.centralizer.j
    (minimalCongruentModel F T hT (torusMoyPrasadBase r)).val D.source.model
    (minimalCongruentModel F T hT (torusMoyPrasadBase r)).property.1
    (torus_source_points B hT x D)
  exact eq_on_torus_of_hom B hT x hAgreement D hφ hr₁ (upper_of_data B hT x D) hn inc z g hg

end UnramifiedTorus

private theorem unramifiedMoyPrasadAgreement
    (hAgreement : MinimalCongruentMoyPrasadAgreementStatement.{u}) :
    UnramifiedMoyPrasadAgreementStatement.{u} := by
  intro F _ _ _ _ H _ B hT x r s hr hrs hs hWeak _ φ ψ hφ hψ
  obtain ⟨D, rfl⟩ := hψ
  apply eq_of_factor_points B hT x hr
  intro o g hg
  cases o with
  | none =>
    change (g : rationalPoints H) ∈ (minimalCongruentPoints F (B.centralizerTorus hT) hT r).map
      (rationalPoints.map B.centralizer.j) at hg
    obtain ⟨z, hz, hz'⟩ := hg
    exact eq_on_torus B hT x hAgreement D hφ ⟨z, hz⟩ g hz'.symm
  | some a =>
    exact eq_on_rootBlock B hT x D hφ a g hg

/-- Two homomorphisms compatible with a common homomorphism agree when the map on Lie
algebras reflects the deeper lattice. -/
private theorem hom_eq_of_commutes_of_reflects {Γ Γ' V V' : Type*}
    [Group Γ] [Group Γ'] [AddCommGroup V] [AddCommGroup V']
    {J : Subgroup Γ} {J' : Subgroup Γ'} {Lr Ls : AddSubgroup V} {Lr' Ls' : AddSubgroup V'}
    {φ₁ φ₂ : MoyPrasadHom J Lr Ls} {ψ : MoyPrasadHom J' Lr' Ls'}
    {f : Γ →* Γ'} {d : V →+ V'}
    (h₁ : MoyPrasadHom.Commutes f d φ₁ ψ) (h₂ : MoyPrasadHom.Commutes f d φ₂ ψ)
    (hgrp : ∀ g ∈ J, f g ∈ J') (hlie : ∀ X ∈ Lr, d X ∈ Lr')
    (hreflect : ∀ X, d X ∈ Ls' → X ∈ Ls) :
    φ₁ = φ₂ := by
  ext g
  obtain ⟨X₁, hx₁⟩ := QuotientAddGroup.mk_surjective (s := Ls.addSubgroupOf Lr)
    (Multiplicative.toAdd (φ₁ g))
  obtain ⟨X₂, hx₂⟩ := QuotientAddGroup.mk_surjective (s := Ls.addSubgroupOf Lr)
    (Multiplicative.toAdd (φ₂ g))
  have hφ₁ := congrArg Multiplicative.ofAdd hx₁.symm
  have hφ₂ := congrArg Multiplicative.ofAdd hx₂.symm
  have hY₁ := h₁ g ⟨f g, hgrp g g.property⟩ rfl X₁ ⟨d X₁, hlie X₁ X₁.property⟩ rfl hφ₁
  have hY₂ := h₂ g ⟨f g, hgrp g g.property⟩ rfl X₂ ⟨d X₂, hlie X₂ X₂.property⟩ rfl hφ₂
  have heq : QuotientAddGroup.mk (s := Ls'.addSubgroupOf Lr')
      (⟨d X₁, hlie X₁ X₁.property⟩ : Lr') = QuotientAddGroup.mk ⟨d X₂, hlie X₂ X₂.property⟩ :=
    congrArg Multiplicative.toAdd (hY₁.symm.trans hY₂)
  have hYs := QuotientAddGroup.eq.mp heq
  have hXs : -X₁ + X₂ ∈ Ls.addSubgroupOf Lr := by
    change (-(X₁ : V) + X₂) ∈ Ls
    apply hreflect
    rw [map_add, map_neg]
    exact hYs
  exact hφ₁.trans ((congrArg Multiplicative.ofAdd (QuotientAddGroup.eq.mpr hXs)).trans hφ₂.symm)

section Lift

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
  (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)

private instance : IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

private local instance : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private local instance : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private theorem chosenLift_lieLattice_eq (x : P.Apartment) (v : ℝ≥0) :
    let L := P.unramifiedApartmentLift.2
    L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) v =
      (P.moyPrasadModel hG hP h x v).baseChangeUnramified.lieLattice := by
  let L := P.unramifiedApartmentLift.2
  let N := L.buildingData.moyPrasadDepthModel L.centralizer_isTorus (L.e x) v
  let M := P.moyPrasadModel hG hP h x v
  have hM : M.baseChangeUnramified.IsSmooth :=
    M.isSmooth_baseChange (fixedFieldIntegers F) (inertiaFixedField F)
      (P.moyPrasadModel_isSmooth hG hP h x v)
  have hpts : N.model.integralPoints = M.baseChangeUnramified.integralPoints :=
    N.points_eq.trans (P.moyPrasadModel_unramifiedIntegralPoints hG hP h x v).symm
  exact IntegralModel.lieLattice_eq_of_integralPoints_eq
    (IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F)
    N.smooth hM hpts

private theorem reflects_lieLattice {x : P.Apartment} {s : ℝ≥0}
    {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)
    (hlat : L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) s =
      (P.moyPrasadModel hG hP h x s).baseChangeUnramified.lieLattice)
    (X : GenericLie ↥𝒪[F] G) :
    GenericLie.baseChangeMap ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) G X ∈
        L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) s →
      X ∈ P.moyPrasadLie hG hP h x s := by
  intro hx
  apply ((P.moyPrasadModel hG hP h x s).baseChangeMap_mem_lieLattice_baseChangeUnramified_iff X).mp
  exact Eq.mp (congrArg (fun S =>
    GenericLie.baseChangeMap ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) G X ∈ S) hlat) hx

/-- Scalar extension carries the base-field lattice into the lattice of the lift. -/
private theorem lift_lie_mem {x : P.Apartment} {v : ℝ≥0}
    {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)
    (hlat : L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) v =
      (P.moyPrasadModel hG hP h x v).baseChangeUnramified.lieLattice) :
    ∀ X ∈ P.moyPrasadLie hG hP h x v,
      GenericLie.baseChangeMap ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) G X ∈
        L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) v := by
  intro X hX
  exact Eq.mpr (congrArg (fun S =>
    GenericLie.baseChangeMap ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) G X ∈ S) hlat)
    (((P.moyPrasadModel hG hP h x v).baseChangeMap_mem_lieLattice_baseChangeUnramified_iff X).mpr
      hX)

private theorem compatible_commutes {x : P.Apartment} {r s : ℝ≥0}
    {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)
    {φ : P.BaseMoyPrasadHom hG hP h x r s}
    {ψ : L.buildingData.UnramifiedMoyPrasadHom L.centralizer_isTorus (L.e x) r s}
    (hc : P.IsUnramifiedMoyPrasadCompatible hG hP h x L φ ψ) :
    MoyPrasadHom.Commutes (rationalExtend F (inertiaFixedField F) G)
      (GenericLie.baseChangeMap ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) G) φ ψ :=
  hc.2.2

private theorem compatible_points {x : P.Apartment} {r s : ℝ≥0}
    {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)
    {φ : P.BaseMoyPrasadHom hG hP h x r s}
    {ψ : L.buildingData.UnramifiedMoyPrasadHom L.centralizer_isTorus (L.e x) r s}
    (hc : P.IsUnramifiedMoyPrasadCompatible hG hP h x L φ ψ) (v : ℝ≥0) :
    ∀ g ∈ P.minimalCongruentMoyPrasad h x v, rationalExtend F (inertiaFixedField F) G g ∈
      L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) v :=
  hc.1 v

set_option maxHeartbeats 400000 in
private theorem hom_eq_of_compatible {x : P.Apartment} {r s : ℝ≥0}
    {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)
    {φ₁ φ₂ : P.BaseMoyPrasadHom hG hP h x r s}
    {ψ : L.buildingData.UnramifiedMoyPrasadHom L.centralizer_isTorus (L.e x) r s}
    (h₁ : P.IsUnramifiedMoyPrasadCompatible hG hP h x L φ₁ ψ)
    (h₂ : P.IsUnramifiedMoyPrasadCompatible hG hP h x L φ₂ ψ)
    (hlie : ∀ X ∈ P.moyPrasadLie hG hP h x r,
      GenericLie.baseChangeMap ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) G X ∈
        L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) r)
    (hreflect : ∀ X : GenericLie ↥𝒪[F] G,
      GenericLie.baseChangeMap ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) G X ∈
          L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) s →
        X ∈ P.moyPrasadLie hG hP h x s) :
    φ₁ = φ₂ :=
  hom_eq_of_commutes_of_reflects (compatible_commutes P hG hP h L h₁)
    (compatible_commutes P hG hP h L h₂) (compatible_points P hG hP h L h₁ r)
    hlie hreflect

set_option maxHeartbeats 400000 in
private theorem agreement_in_lift (hK : UnramifiedMoyPrasadAgreementStatement.{u})
    {x : P.Apartment} {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (hRange : MoyPrasadCongruenceRange r s)
    {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)
    {φ₁ φ₂ : P.BaseMoyPrasadHom hG hP h x r s}
    (hlatr : L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) r =
      (P.moyPrasadModel hG hP h x r).baseChangeUnramified.lieLattice)
    (hlat : L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) s =
      (P.moyPrasadModel hG hP h x s).baseChangeUnramified.lieLattice)
    (hφ₁ : P.IsMoyPrasadProductHomInLift hG hP h x L hr hrs hs φ₁)
    (hφ₂ : P.IsMoyPrasadCongruenceHomInLift hG hP h x L φ₂) : φ₁ = φ₂ := by
  have hProd :
      ∃ hWeak : IsWeaklyInducedTorus F (L.buildingData.centralizerTorus L.centralizer_isTorus),
        ∃ ψ : L.buildingData.UnramifiedMoyPrasadHom L.centralizer_isTorus (L.e x) r s,
          L.buildingData.IsMoyPrasadProductHom L.centralizer_isTorus (L.e x) hr hrs hs hWeak ψ ∧
          P.IsUnramifiedMoyPrasadCompatible hG hP h x L φ₁ ψ := by
    unfold ParahoricBuildingData.IsMoyPrasadProductHomInLift at hφ₁
    convert (closePre := false) hφ₁ using 1
  have hCong :
      ∃ ψ : L.buildingData.UnramifiedMoyPrasadHom L.centralizer_isTorus (L.e x) r s,
        L.buildingData.IsMoyPrasadCongruenceHom L.centralizer_isTorus (L.e x) ψ ∧
        P.IsUnramifiedMoyPrasadCompatible hG hP h x L φ₂ ψ := by
    unfold ParahoricBuildingData.IsMoyPrasadCongruenceHomInLift at hφ₂
    convert (closePre := false) hφ₂ using 1
  obtain ⟨hWeak, ψ₁, hψ₁, hc₁⟩ := hProd
  obtain ⟨ψ₂, hψ₂, hc₂⟩ := hCong
  have he := hK F _ L.buildingData L.centralizer_isTorus (L.e x) r s hr hrs hs hWeak
    hRange ψ₁ ψ₂ hψ₁ hψ₂
  exact hom_eq_of_compatible P hG hP h L hc₁ (he.symm ▸ hc₂)
    (lift_lie_mem P hG hP h L hlatr) (reflects_lieLattice P hG hP h L hlat)

end Lift

/-- Agreement over the maximal unramified field descends through the common scalar extension
square. The lattice at depth `s` is reflected under scalar extension. -/
theorem baseMoyPrasadAgreement_of_unramified
    (hK : UnramifiedMoyPrasadAgreementStatement.{u}) : BaseMoyPrasadAgreementStatement.{u} := by
  intro F _ _ _ _ G _ P hG hP h x r s hr hrs hs _ hRange φ₁ φ₂ hφ₁ hφ₂
  exact agreement_in_lift P hG hP h hK hr hrs hs hRange P.unramifiedApartmentLift.2
    (chosenLift_lieLattice_eq P hG hP h x r) (chosenLift_lieLattice_eq P hG hP h x s) hφ₁ hφ₂

/-- The two Moy–Prasad comparisons agree in the common depth range. -/
theorem moyPrasadAgreement : MoyPrasadAgreementStatement.{u} := by
  intro hAgreement
  have hK := unramifiedMoyPrasadAgreement hAgreement
  exact ⟨hK, baseMoyPrasadAgreement_of_unramified hK⟩

end Langlands.Geometry.Building
