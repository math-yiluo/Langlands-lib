import Langlands.Algebra.ParabolicCenterProjectionExistence
import Langlands.Algebra.ParabolicCenterProjectionFiniteProof
import Langlands.Representation.RealReductive.IntegralParabolicChamberPoint
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicOpenChamber
import Langlands.Representation.RealReductive.ParabolicCenterProjection
import Langlands.Representation.RealReductive.ParabolicCompactLevi
import Langlands.Representation.RealReductive.ParabolicEvaluation
import Langlands.Representation.RealReductive.ParabolicInductionParameters

/-! # Finiteness of the center projection for a real parabolic -/

open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Algebra.ParabolicCenterProjection
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "g" => R.lieAlgebra
local notation "gC" => R.complexLieAlgebra
local notation "Ug" => UniversalEnvelopingAlgebra ℂ gC
local notation "ZG" => Subalgebra.center ℂ Ug

private noncomputable abbrev leviComplex := ℂ ⊗[ℝ] P.leviLieSubalgebra

local notation "ZL" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (leviComplex P))

private noncomputable abbrev rootInLie (α : Module.Dual ℝ P.splitPart) : Submodule ℝ g :=
  (P.rootSpace α).comap (g).toSubmodule.subtype

private theorem iSup_rootInLie_eq {ι : Sort*} (root : ι → Module.Dual ℝ P.splitPart) :
    (⨆ i, P.rootInLie (root i)) = (⨆ i, P.rootSpace (root i)).comap (g).toSubmodule.subtype := by
  have hle (α : Module.Dual ℝ P.splitPart) : P.rootSpace α ≤ (g).toSubmodule :=
    fun _ h => (P.mem_rootSpace.mp h).1
  have hmap (S : Submodule ℝ 𝔸) (hS : S ≤ (g).toSubmodule) :
      (S.comap (g).toSubmodule.subtype).map (g).toSubmodule.subtype = S :=
    Submodule.map_comap_eq_of_le (by simpa only [Submodule.range_subtype] using hS)
  apply Submodule.map_injective_of_injective (g).toSubmodule.injective_subtype
  rw [hmap _ (iSup_le fun i => hle (root i)), Submodule.map_iSup]
  simp_rw [rootInLie, hmap _ (hle _)]

private theorem adjoint_tmul_of_rootSpace (H : P.splitPart) (α : Module.Dual ℝ P.splitPart)
    {Y : g} (hY : Y ∈ P.rootInLie α) (c : ℂ) :
    ⁅(1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H, c ⊗ₜ[ℝ] Y⁆ = (α H : ℂ) • (c ⊗ₜ[ℝ] Y) := by
  have h : LieAlgebra.ad ℝ g (P.splitLieMap H) Y = α H • Y :=
    Subtype.ext ((P.mem_rootSpace.mp hY).2 H)
  change LieAlgebra.ad ℂ gC ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H) (c ⊗ₜ[ℝ] Y) = _
  rw [ad_one_tmul_apply]
  exact BaseChangeEigenvectors.baseChange_tmul_eigen (K := ℂ) _ _ c h

private theorem span_integral_adjoint_eigenvectors (H : P.splitPart)
    (hInt : ∀ α : Module.Dual ℝ P.splitPart, P.rootSpace α ≠ ⊥ → ∃ k : ℤ, α H = (k : ℝ)) :
    Submodule.span ℂ {Y : gC |
      ∃ k : ℤ, ⁅(1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H, Y⁆ = (k : ℂ) • Y} = ⊤ := by
  let V := Submodule.span ℂ {Y : gC |
    ∃ k : ℤ, ⁅(1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H, Y⁆ = (k : ℂ) • Y}
  have hspan : (⨆ α : Module.Dual ℝ P.splitPart, P.rootInLie α) = ⊤ := by
    have he := P.iSup_rootInLie_eq (id : Module.Dual ℝ P.splitPart → Module.Dual ℝ P.splitPart)
    rw [show (⨆ α : Module.Dual ℝ P.splitPart, P.rootInLie α) =
        (⨆ α : Module.Dual ℝ P.splitPart, P.rootSpace α).comap (g).toSubmodule.subtype from he,
      parabolicRootSpaceSpan P]
    exact Submodule.comap_subtype_self _
  refine eq_top_iff.mpr fun Y hY => ?_
  clear hY
  change Y ∈ V
  induction Y using TensorProduct.inductionOn with
  | tmul c y =>
    have hy : y ∈ ⨆ α : Module.Dual ℝ P.splitPart, P.rootInLie α :=
      hspan.symm ▸ Submodule.mem_top
    refine Submodule.iSup_induction (motive := fun z => c ⊗ₜ[ℝ] z ∈ V) _ hy ?_ ?_ ?_
    · intro α z hz
      by_cases hne : P.rootSpace α = ⊥
      · have hz' : z = 0 := Subtype.ext ((Submodule.mem_bot ℝ).mp (hne ▸ hz))
        rw [hz', TensorProduct.tmul_zero]
        exact V.zero_mem
      obtain ⟨k, hk⟩ := hInt α hne
      exact Submodule.subset_span ⟨k, by rw [P.adjoint_tmul_of_rootSpace H α hz c, hk,
        Complex.ofReal_intCast]⟩
    · rw [TensorProduct.tmul_zero]
      exact V.zero_mem
    · intro y z hy hz
      rw [TensorProduct.tmul_add]
      exact V.add_mem hy hz
  | add y z hy hz => exact V.add_mem hy hz

private theorem range_complexLeviInclusion_of_openChamber (H : P.splitPart)
    (hH : H ∈ P.openPositiveChamber) :
    LinearMap.range P.complexLeviInclusion.toLinearMap =
      LinearMap.ker (LieAlgebra.ad ℂ gC ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H)) := by
  have hker : LinearMap.range P.leviInclusion.toLinearMap =
      LinearMap.ker (LieAlgebra.ad ℝ g (P.splitLieMap H)) := by
    ext Y
    rw [LinearMap.mem_ker]
    have hzero : LieAlgebra.ad ℝ g (P.splitLieMap H) Y = 0 ↔
        (Y : 𝔸) ∈ (g).toSubmodule ⊓ (adOp (H : 𝔸)).eigenspace 0 := by
      have hY : (Y : 𝔸) ∈ (g).toSubmodule := Y.property
      rw [Submodule.mem_inf, Module.End.mem_eigenspace_iff, zero_smul, and_iff_right hY]
      exact Subtype.ext_iff
    rw [hzero, ← P.zeroRootSpace_eq_lieAdEigenspace_of_openChamber hH, P.rootSpace_zero_eq_leviLie]
    exact ⟨fun ⟨z, hz⟩ => hz ▸ z.property, fun hz => ⟨⟨Y, hz⟩, rfl⟩⟩
  change LinearMap.range (P.leviInclusion.toLinearMap.baseChange ℂ) = _
  rw [LinearMap.ext (ad_one_tmul_apply (P.splitLieMap H)), BaseChangeEigenvectors.ker_baseChange,
    BaseChangeEigenvectors.range_baseChange_eq hker]

private theorem positiveRightIdeal_le_generatorRightIdeal (H : P.splitPart)
    (hH : H ∈ P.openPositiveChamber) :
    positiveRightIdeal ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H) ≤
      generatorRightIdeal P.complexNilradical.toSubmodule := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, Y, hY, a, rfl⟩
  refine Submodule.subset_span ⟨Y, ?_, a, rfl⟩
  rw [P.complexNilradical_toSubmodule]
  let ad := LieAlgebra.ad ℝ g (P.splitLieMap H)
  let m := ((k + 1 : ℕ) : ℝ)
  have heig : ad.baseChange ℂ Y = algebraMap ℝ ℂ m • Y := by
    rw [← LinearMap.ext (ad_one_tmul_apply (P.splitLieMap H))]
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H, Y⁆ = (m : ℂ) • Y
    simpa only [m, Complex.ofReal_natCast] using hY
  have hbase := BaseChangeEigenvectors.mem_range_of_baseChange_eigen ad m heig
  change Y ∈ (LinearMap.ker (ad - m • (1 : Module.End ℝ g))).baseChange ℂ at hbase
  rw [← Module.End.eigenspace_def] at hbase
  refine Submodule.baseChange_mono ℂ ?_ hbase
  intro y hy
  change (y : 𝔸) ∈ P.nilradical
  rw [P.nilradical_eq_positiveLieAdEigenspaces_of_openChamber hH]
  have hm : 0 < m := by dsimp [m]; positivity
  refine Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm ⟨y.property, ?_⟩)
  apply Module.End.mem_eigenspace_iff.mpr
  exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hy)

/-- There is a module-finite projection from the ambient center to the
full Levi center satisfying the parabolic right-ideal congruence. -/
def RealParabolicCenterProjectionFiniteStatement : Prop :=
  ∃ (p : ZG →ₐ[ℂ] ZL), p.Finite ∧
    ∀ z : ZG,
      z.val - LieEnvelopingEquiv.map P.complexLeviInclusion (p z).val ∈
        generatorRightIdeal P.complexNilradical.toSubmodule

set_option maxHeartbeats 800000 in
theorem realParabolicCenterProjectionFinite : RealParabolicCenterProjectionFiniteStatement P := by
  obtain ⟨H, hH, hInt⟩ := P.exists_integralParabolicChamberPoint
  let X : gC := (1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H
  let _ := R.hasCentralRadical_complexLieAlgebra
  have hrange (Y : gC) : Y ∈ Set.range P.complexLeviInclusion ↔ ⁅X, Y⁆ = 0 := by
    change Y ∈ LinearMap.range P.complexLeviInclusion.toLinearMap ↔ _
    rw [P.range_complexLeviInclusion_of_openChamber H hH, LinearMap.mem_ker]
    rfl
  have hspan := P.span_integral_adjoint_eigenvectors H hInt
  obtain ⟨p, hp⟩ := Langlands.Algebra.ParabolicCenterProjection.exists_centerProjection
    P.complexLeviInclusion X hspan P.complexLeviInclusion_injective hrange
  refine ⟨p, ?_, fun z => P.positiveRightIdeal_le_generatorRightIdeal H hH (hp z)⟩
  exact parabolicCenterProjectionFinite gC (leviComplex P) P.complexLeviInclusion X
    LieAlgebra.HasCentralRadical.radical_eq_center hspan
    P.complexLeviInclusion_injective hrange p hp

end Langlands.RealReductive.ParabolicPair
