import Langlands.BruhatTits.IntegralModels.RootFiltrationCongruence
import Langlands.Geometry.Building.KPMoyPrasadRootComparison
import Langlands.Geometry.Building.KPMoyPrasadLieLattices
import Langlands.GroupScheme.Dilatation.StructureProof
import Langlands.GroupScheme.IntegralModel.CongruenceModelLieLatticeProof
import Langlands.GroupScheme.IntegralModel.FixedFieldExtension
import Langlands.GroupScheme.IntegralModel.SmoothHomExtensionProof

/-! # Admissible congruence data for a nonmultipliable root -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal Pointwise
open Langlands.GroupScheme Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace Langlands.Geometry.Building.MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom G.X.hom]
  (B : BuildingData F G) (x : B.Apartment) (a : B.IndivisibleRoot)

local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F

/-- Every positive level `n` with `s ≤ r + n` gives admissible root congruence
data at level `n` when the indivisible root is nonmultipliable. The model
starting depths `r - n` and `s - n` are real and may be negative. -/
theorem exists_rootCongruenceData_of_not_mem_double
    (h₂ : 2 • (a.1 : characterLattice B.S) ∉ relativeRoots B.i)
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom]
    (j : U ⟶ G) (hj : (RelativeRoot.subgroup B.i a.1).IsRepresentedBy j)
    (r s : ℝ≥0) (n : ℕ+) (hrs : (s : ℝ) ≤ (r : ℝ) + (n : ℕ)) :
    ∃ D : B.MoyPrasadRootCongruenceData x a r s j, D.n = n := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  have hhigh : RelativeRoot.HasNoHigherRoots B.i a.1 :=
    B.hasOppositeFactorPairs.hasNoHigherRoots_of_two_not_mem B.i B.isMaximalSplitTorus.1.1
      (by rwa [two_zsmul, ← two_nsmul])
  have hblock (t : ℝ) : B.apartment.filtrationBlock x (fun _ => t) a.1 =
      (B.apartment.filtration x a.1 t : Set (rationalPoints G)) := by
    rw [KPApartmentData.filtrationBlock, B.apartment.doubleFiltration_of_not_mem x a.1 t h₂,
      Subgroup.coe_bot, Set.mul_singleton]
    simp
  have hgroup (t : ℝ≥0) : B.rootBlockSubgroup x t a.1 = B.apartment.filtration x a.1 t := by
    change Subgroup.closure (B.apartment.filtrationBlock x (fun _ => (t : ℝ)) a.1) = _
    rw [hblock, Subgroup.closure_eq]
  obtain ⟨M, hM, _, hMpts, hMcong⟩ :=
    exists_unramifiedRootModel_congruence_of_noHigherRoots B x a.1 hhigh j hj ((r : ℝ) - (n : ℕ))
  obtain ⟨N, hN, _, hNpts, hNcong⟩ :=
    exists_unramifiedRootModel_congruence_of_noHigherRoots B x a.1 hhigh j hj ((s : ℝ) - (n : ℕ))
  have hMcong' : (M.congruenceSubgroupAt n).map (rationalPoints.map j) =
      B.rootBlockSubgroup x r a.1 := by rw [hMcong, hgroup, sub_add_cancel]
  have hNcong' : (N.congruenceSubgroupAt n).map (rationalPoints.map j) =
      B.rootBlockSubgroup x s a.1 := by rw [hNcong, hgroup, sub_add_cancel]
  refine ⟨⟨n, hrs, M, N, hM, hN, ?_, ?_, hMcong', hNcong', ?_⟩, rfl⟩
  · rw [hMpts, hblock]
  · rw [hNpts, hblock]
  let : Mono j.hom.hom := hj.1
  have hinj : Function.Injective (rationalPoints.map j) :=
    fun _ _ he => (cancel_mono j.hom.hom).mp he
  have hpts : M.congruenceSubgroupAt (n + n) ≤ N.congruenceSubgroupAt n := by
    apply (Subgroup.map_le_map_iff_of_injective hinj).mp
    rw [hMcong, hNcong', hgroup, PNat.add_coe]
    apply B.apartment.filtration_antitone x a.1
    push_cast
    linarith
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let P := M.congruenceModel hπ ((n + n : ℕ+) : ℕ)
  let Q := N.congruenceModel hπ (n : ℕ)
  have hP : P.IsSmooth := (IntegralModel.dilatationStructure.2 O K U M π hπ hM (n + n)).1
  have hPpts : P.integralPoints = M.congruenceSubgroupAt (n + n) :=
    M.integralPoints_congruenceModel hπ (n + n)
  have hQpts : Q.integralPoints = N.congruenceSubgroupAt n := N.integralPoints_congruenceModel hπ n
  have hid (z : rationalPoints U) : rationalPoints.map (𝟙 U) z = z := by
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  obtain ⟨f⟩ := IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension
    F U U (𝟙 U) P Q hP (fun z hz => by rw [hid, hQpts]; exact hpts (hPpts ▸ hz))
  have hPₗ : P.lieLattice = M.lieLatticeAt (n + n) :=
    IntegralModel.congruenceModelLieLattice O K U M π hπ _
  have hQₗ : Q.lieLattice = N.lieLatticeAt n :=
    IntegralModel.congruenceModelLieLattice O K U N π hπ _
  rw [← hPₗ, ← hQₗ]
  exact f.lieLattice_le_of_id

/-- For a nonmultipliable indivisible root, admissible root congruence data at level
`n` exist for every pair of nonnegative depths `r, s` and every positive level `n`
with `s ≤ r + n`. -/
def NonmultipliableRootCongruenceStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom G.X.hom]
    (B : BuildingData F G) (x : B.Apartment) (a : B.IndivisibleRoot),
    2 • (a.1 : characterLattice B.S) ∉ relativeRoots B.i →
    ∀ (U : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom U.X.hom]
      (j : U ⟶ G), (RelativeRoot.subgroup B.i a.1).IsRepresentedBy j →
    ∀ (r s : ℝ≥0) (n : ℕ+), (s : ℝ) ≤ (r : ℝ) + (n : ℕ) →
      ∃ D : B.MoyPrasadRootCongruenceData x a r s j, D.n = n

theorem nonmultipliableRootCongruence : NonmultipliableRootCongruenceStatement.{u} := by
  intro F _ _ _ _ G _ B x a h₂ U _ j hj r s n hrs
  exact exists_rootCongruenceData_of_not_mem_double B x a h₂ j hj r s n hrs

end Langlands.Geometry.Building.MaximalUnramified.BuildingData
