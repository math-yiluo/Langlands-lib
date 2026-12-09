import Langlands.Representation.Aubert.General.RationalLeviUnimodularityReduction
import Langlands.Geometry.Manifold.LinearLieGroup.AdjointModularCharacter
import Langlands.Analysis.Local.ModularCharacterContinuity
import Langlands.Representation.Archimedean.CoverOppositeCoordinates
import Langlands.Representation.RealReductive.IwasawaANSubgroup

/-! # The modular character of the Iwasawa subgroup -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Topology
open Langlands.LinearLieGroup

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (d : R.IwasawaCoordinates)

local notation "𝔞" => d.split.toSubmodule
local notation "𝔫" => R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)
local notation "S" => R.iwasawaAN d.isMaximalAbelian d.direction
local notation "hS" => R.isClosed_iwasawaAN d.isMaximalAbelian d.direction
local notation "𝔰" => lieSubmodule S hS
local notation "j" => R.lieAlgebra.toSubmodule.subtype

private theorem eq_zero_of_expUnit_smul_eq_one {X : 𝔸}
    (hX : ∀ t : ℝ, expUnit 𝔸 (t • X) = 1) : X = 0 := by
  have hD : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const X (0 : ℝ)
  have heq : (fun t : ℝ => NormedSpace.exp (t • X)) = fun _ => (1 : 𝔸) :=
    funext fun t => congrArg (fun z : 𝔸ˣ => (z : 𝔸)) (hX t)
  rw [heq] at hD
  exact hD.unique (hasDerivAt_const _ _)

private theorem disjoint_split_nilpotent :
    Disjoint 𝔞 𝔫 := by
  rw [Submodule.disjoint_def]
  intro X hA hN
  apply Subtype.ext
  apply eq_zero_of_expUnit_smul_eq_one
  intro t
  exact Subgroup.disjoint_def.mp (R.disjoint_iwasawaA_iwasawaN d.isMaximalAbelian d.direction)
    (R.expUnit_mem_iwasawaA d.isMaximalAbelian (t • (⟨X, hA⟩ : d.split)))
    (R.expUnit_mem_iwasawaN d.isMaximalAbelian d.direction (t • (⟨X, hN⟩ : 𝔫)))

theorem lieSubmodule_iwasawaAN :
    𝔰 = (𝔞 ⊔ 𝔫).map j := by
  let V := (𝔞 ⊔ 𝔫).map j
  have hVS : V ≤ 𝔰 := by
    change (𝔞 ⊔ 𝔫).map j ≤ _
    rw [Submodule.map_sup]
    refine sup_le ?_ ?_
    · rintro _ ⟨X, hX, rfl⟩
      apply (mem_lieSubmodule hS).mpr
      intro t
      exact (show R.iwasawaA d.isMaximalAbelian ≤ S from le_sup_left)
        (R.expUnit_mem_iwasawaA d.isMaximalAbelian (t • (⟨X, hX⟩ : d.split)))
    · rintro _ ⟨X, hX, rfl⟩
      apply (mem_lieSubmodule hS).mpr
      intro t
      exact (show R.iwasawaN d.direction ≤ S from le_sup_right)
        (R.expUnit_mem_iwasawaN d.isMaximalAbelian d.direction (t • (⟨X, hX⟩ : 𝔫)))
  have hsup : V ⊔ R.compactLieAlgebra = R.lieAlgebra.toSubmodule := by
    change (𝔞 ⊔ 𝔫).map j ⊔ R.compactLieAlgebra = _
    rw [R.compactLieAlgebra_eq_map_realKAlgebra, ← Submodule.map_sup,
      (R.isCompl_iwasawaSpace_realKAlgebra d.isMaximalAbelian d.direction d.isRegular).sup_eq_top,
      Submodule.map_subtype_top]
  have hle : 𝔰 ≤ R.lieAlgebra.toSubmodule :=
    lieSubmodule_mono R.isClosed_range hS (R.iwasawaAN_le_range d.isMaximalAbelian d.direction)
  refine le_antisymm (fun X hX => ?_) hVS
  obtain ⟨Y, hY, Z, hZ, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ hle hX : X ∈ V ⊔ R.compactLieAlgebra)
  have hZ' : Z ∈ 𝔰 := by
    simpa using (𝔰).sub_mem hX (hVS hY)
  have hz : Z = 0 := eq_zero_of_expUnit_smul_eq_one fun t =>
    Subgroup.disjoint_def.mp (R.disjoint_iwasawaAN_compact d.isMaximalAbelian d.direction)
      ((mem_lieSubmodule hS).mp hZ' t)
      ((mem_lieSubmodule R.isClosed_compactToUnits_range).mp hZ t)
  simpa only [hz, add_zero] using hY

private def splitNilpotentEquiv : (d.split × 𝔫) ≃ₗ[ℝ] 𝔰 := by
  let fA : d.split →ₗ[ℝ] 𝔸 := (j).comp (𝔞).subtype
  let fN : 𝔫 →ₗ[ℝ] 𝔸 := (j).comp (𝔫).subtype
  let f := fA.coprod fN
  have hA : LinearMap.range fA = (𝔞).map j := by
    change LinearMap.range ((j).comp (𝔞).subtype) = _
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hN : LinearMap.range fN = (𝔫).map j := by
    simp [fN, LinearMap.range_comp]
  have hRange : LinearMap.range f = 𝔰 := by
    rw [LinearMap.range_coprod, hA, hN, ← Submodule.map_sup, d.lieSubmodule_iwasawaAN]
  let f' := f.codRestrict 𝔰 fun x => hRange ▸ LinearMap.mem_range_self f x
  refine LinearEquiv.ofBijective f' ⟨?_, ?_⟩
  · have hd : Disjoint (LinearMap.range fA) (LinearMap.range fN) := by
      rw [hA, hN]
      exact Submodule.disjoint_map Subtype.val_injective d.disjoint_split_nilpotent
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range _ _ hd,
        LinearMap.ker_eq_bot.mpr (Subtype.val_injective.comp Subtype.val_injective),
        LinearMap.ker_eq_bot.mpr (Subtype.val_injective.comp Subtype.val_injective),
        Submodule.prod_bot]
    exact fun _ _ he => hf (congrArg Subtype.val he)
  · intro Y
    obtain ⟨x, hx⟩ := (show (Y : 𝔸) ∈ LinearMap.range f from hRange.symm ▸ Y.property)
    exact ⟨x, Subtype.ext hx⟩

private theorem splitNilpotentEquiv_val (z : d.split × 𝔫) :
    (d.splitNilpotentEquiv z : 𝔸) =
      ((z.1 : R.lieAlgebra) : 𝔸) + ((z.2 : R.lieAlgebra) : 𝔸) :=
  rfl

private theorem ad_split_mem_nilpotent (X : d.split) {Y : R.lieAlgebra} (hY : Y ∈ 𝔫) :
    ⁅(X : R.lieAlgebra), Y⁆ ∈ 𝔫 := by
  have hcomm : ⁅(d.direction : R.lieAlgebra), (X : R.lieAlgebra)⁆ = 0 :=
    congrArg Subtype.val (d.isMaximalAbelian.prop.2.trivial d.direction X)
  let A := LieAlgebra.ad ℝ R.lieAlgebra (X : R.lieAlgebra)
  have hinv : 𝔫 ≤ (𝔫).comap A := by
    change (⨆ μ : {μ : ℝ // 0 < μ},
        (LieAlgebra.ad ℝ R.lieAlgebra (d.direction : R.lieAlgebra)).eigenspace μ.val) ≤
      (𝔫).comap A
    refine iSup_le fun μ Z hZ => le_iSup (fun ν : {t : ℝ // 0 < t} =>
      (LieAlgebra.ad ℝ R.lieAlgebra (d.direction : R.lieAlgebra)).eigenspace ν.val) μ ?_
    change ⁅(X : R.lieAlgebra), Z⁆ ∈
      (LieAlgebra.ad ℝ R.lieAlgebra (d.direction : R.lieAlgebra)).eigenspace μ.val
    rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply] at hZ ⊢
    rw [leibniz_lie, hcomm, zero_lie, zero_add, hZ, lie_smul]
  exact hinv hY

private def adNilpotent (X : d.split) : Module.End ℝ 𝔫 :=
  (LieAlgebra.ad ℝ R.lieAlgebra (X : R.lieAlgebra)).restrict
    (fun _ hY => d.ad_split_mem_nilpotent X hY)

private theorem two_mul_rho_eq_trace (X : d.split) :
    2 * d.rho X = LinearMap.trace ℝ 𝔫 (d.adNilpotent X) := by
  change 2 * ((2 : ℝ)⁻¹ * LinearMap.trace ℝ 𝔫 (d.adNilpotent X)) = _
  ring

private theorem exists_eigenbasis_of_symmetric_core
    {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (core : InnerProductSpace.Core ℝ V) (T : V →ₗ[ℝ] V)
    (hT : ∀ y z, core.inner (T y) z = core.inner y (T z)) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
      (eig : Fin (Module.finrank ℝ V) → ℝ), ∀ i, T (b i) = eig i • b i := by
  let := core.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (show PreInnerProductSpace.Core ℝ V from inferInstance)
  have hSymm : T.IsSymmetric := hT
  exact ⟨(hSymm.eigenvectorBasis rfl).toBasis, hSymm.eigenvalues rfl,
    hSymm.apply_eigenvectorBasis rfl⟩

private theorem exists_adNilpotent_eigenbasis (X : d.split) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ 𝔫)) ℝ 𝔫)
      (eig : Fin (Module.finrank ℝ 𝔫) → ℝ),
      ∀ i, d.adNilpotent X (b i) = eig i • b i := by
  let B := involutionTraceForm R.dagger
  have hpos (Y : 𝔫) (hY : Y ≠ 0) : 0 < B ((Y : R.lieAlgebra) : 𝔸) (Y : R.lieAlgebra) :=
    involutionTraceForm_self_pos R.dagger_isPositive (by
      intro h
      exact hY (Subtype.ext (Subtype.ext h)))
  let core : InnerProductSpace.Core ℝ 𝔫 :=
    { inner := fun Y Z => B ((Y : R.lieAlgebra) : 𝔸) (Z : R.lieAlgebra)
      conj_inner_symm := fun Y Z => involutionTraceForm_comm R.dagger _ _
      re_inner_nonneg := fun Y => by
        by_cases hY : Y = 0
        · subst Y
          change 0 ≤ B 0 0
          simp
        · exact (hpos Y hY).le
      add_left := fun Y Z W => by
        change B (((Y : R.lieAlgebra) : 𝔸) + ((Z : R.lieAlgebra) : 𝔸)) (W : R.lieAlgebra) = _
        rw [map_add, LinearMap.add_apply]
      smul_left := fun Y Z r => by
        change B (r • ((Y : R.lieAlgebra) : 𝔸)) (Z : R.lieAlgebra) = _
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rfl
      definite := fun Y hY => by
        by_contra h
        exact (hpos Y h).ne' hY }
  apply exists_eigenbasis_of_symmetric_core core (d.adNilpotent X)
  intro Y Z
  let x := ((X : R.lieAlgebra) : 𝔸)
  let y := ((Y : R.lieAlgebra) : 𝔸)
  let z := ((Z : R.lieAlgebra) : 𝔸)
  change B (x * y - y * x) z = B y (x * z - z * x)
  have hx : R.dagger x = x := R.mem_pSpace.mp (d.isMaximalAbelian.1.1 X.property)
  simp only [map_sub, LinearMap.sub_apply, B]
  rw [involutionTraceForm_mul_left R.dagger x y z,
    involutionTraceForm_mul_right R.dagger x y z, hx]

private theorem absDetAdjoint_iwasawaAN_exp_split (X : d.split) (a : S)
    (ha : (a : 𝔸ˣ) = expUnit 𝔸 ((X : R.lieAlgebra) : 𝔸)) :
    (isExpLieAlgebra_of_isClosed S hS).absDetAdjoint a = Real.exp (2 * d.rho X) := by
  classical
  obtain ⟨b, eig, hB⟩ := d.exists_adNilpotent_eigenbasis X
  have htrace : LinearMap.trace ℝ 𝔫 (d.adNilpotent X) = ∑ i, eig i := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b]
    simp [Matrix.trace, LinearMap.toMatrix_apply, hB]
  let bA := Module.finBasis ℝ d.split
  let c := (bA.prod b).map d.splitNilpotentEquiv
  let op := ((isExpLieAlgebra_of_isClosed S hS).adjoint a).toLinearMap
  let χ : Fin (Module.finrank ℝ d.split) ⊕ Fin (Module.finrank ℝ 𝔫) → ℝ :=
    Sum.elim (fun _ => 1) (fun i => Real.exp (eig i))
  have hcA (i : Fin (Module.finrank ℝ d.split)) :
      (c (.inl i) : 𝔸) = ((bA i : R.lieAlgebra) : 𝔸) := by
    simp [c, d.splitNilpotentEquiv_val]
  have hcN (i : Fin (Module.finrank ℝ 𝔫)) :
      (c (.inr i) : 𝔸) = ((b i : R.lieAlgebra) : 𝔸) := by
    simp [c, d.splitNilpotentEquiv_val]
  have hconj {Y : 𝔸} {r : ℝ}
      (hY : ((X : R.lieAlgebra) : 𝔸) * Y - Y * ((X : R.lieAlgebra) : 𝔸) = r • Y) :
      unitConjugation (a : 𝔸ˣ) Y = Real.exp r • Y := by
    rw [ha]
    simpa only [one_smul, one_mul] using ParabolicPair.unitConjugation_expUnit_of_commutator hY 1
  have hact (i) : op (c i) = χ i • c i := by
    apply Subtype.ext
    change unitConjugation (a : 𝔸ˣ) (c i : 𝔸) = χ i • (c i : 𝔸)
    cases i with
    | inl i =>
      rw [hcA]
      have h := congrArg (fun Z : d.split => ((Z : R.lieAlgebra) : 𝔸))
        (d.isMaximalAbelian.prop.2.trivial X (bA i))
      change ((X : R.lieAlgebra) : 𝔸) * ((bA i : R.lieAlgebra) : 𝔸) -
        ((bA i : R.lieAlgebra) : 𝔸) * ((X : R.lieAlgebra) : 𝔸) = 0 at h
      simpa [χ] using hconj (r := 0) (by simpa only [zero_smul] using h)
    | inr i =>
      rw [hcN]
      exact hconj (congrArg (fun Z : 𝔫 => ((Z : R.lieAlgebra) : 𝔸)) (hB i))
  have hdiag : LinearMap.toMatrix c c op = Matrix.diagonal χ := by
    ext i k
    by_cases h : i = k
    · subst k
      simp [LinearMap.toMatrix_apply, hact]
    · simp [LinearMap.toMatrix_apply, hact, h]
  change |op.det| = _
  rw [← LinearMap.det_toMatrix c, hdiag, Matrix.det_diagonal, Fintype.prod_sum_type]
  simp only [χ, Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, one_mul]
  rw [← Real.exp_sum, abs_of_pos (Real.exp_pos _), d.two_mul_rho_eq_trace, htrace]

private theorem modularCharacter_iwasawaAN_nilpotent (n : S)
    (hn : (n : 𝔸ˣ) ∈ R.iwasawaN d.direction) :
    letI := (isExpLieAlgebra_of_isClosed S hS).locallyCompactSpace
    modularCharacter n = 1 := by
  let := (isExpLieAlgebra_of_isClosed S hS).locallyCompactSpace
  let q := expUnit 𝔸 ((d.direction : R.lieAlgebra) : 𝔸)
  let a : S := ⟨q, (show R.iwasawaA d.isMaximalAbelian ≤ S from le_sup_left)
    (R.expUnit_mem_iwasawaA d.isMaximalAbelian d.direction)⟩
  have hlim : Tendsto (fun m : ℕ => MulAut.conj (a ^ m)⁻¹ n) atTop (𝓝 1) := by
    apply IsInducing.subtypeVal.tendsto_nhds_iff.mpr
    exact (mem_contractionSubgroup.mp hn).2
  have h := Langlands.Haar.continuous_modularCharacter_of_locallyCompact.continuousAt.tendsto.comp
    hlim
  have heq : (fun m : ℕ => modularCharacter (MulAut.conj (a ^ m)⁻¹ n)) =
      fun _ => modularCharacter n := by
    funext m
    rw [MulAut.conj_apply, inv_inv]
    calc
      _ = modularCharacter n * modularCharacter ((a ^ m)⁻¹ * a ^ m) := by
        simp only [map_mul]
        ac_rfl
      _ = _ := by simp
  rw [Function.comp_def, heq, map_one] at h
  exact tendsto_nhds_unique h tendsto_const_nhds |>.symm

/-- In the `ANK` convention the modular character of `AN` is the square of the Iwasawa weight. -/
theorem modularCharacter_iwasawaANSubgroup (p : d.iwasawaANSubgroup) :
    letI := R.locallyCompactSpace
    letI := d.isClosed_iwasawaANSubgroup.locallyCompactSpace
    (modularCharacter p : ℝ) = d.iwasawaWeight (p : G) ^ 2 := by
  let := R.locallyCompactSpace
  let := d.isClosed_iwasawaANSubgroup.locallyCompactSpace
  let := (isExpLieAlgebra_of_isClosed S hS).locallyCompactSpace
  let := secondCountableTopology_subgroup S
  let e := d.iwasawaANSubgroupToUnits
  obtain ⟨X, Y, hp⟩ := d.exists_exp_factors_iwasawaANSubgroup p
  let a : S := ⟨expUnit 𝔸 ((X : R.lieAlgebra) : 𝔸),
    (show R.iwasawaA d.isMaximalAbelian ≤ S from le_sup_left)
      (R.expUnit_mem_iwasawaA d.isMaximalAbelian X)⟩
  let n : S := ⟨expUnit 𝔸 ((Y : R.lieAlgebra) : 𝔸),
    (show R.iwasawaN d.direction ≤ S from le_sup_right)
      (R.expUnit_mem_iwasawaN d.isMaximalAbelian d.direction Y)⟩
  have hs : e p = a * n := by
    apply Subtype.ext
    change R.toUnits (p : G) = _
    rw [hp, map_mul, R.toUnits_exp, R.toUnits_exp]
    rfl
  have he : modularCharacter p = modularCharacter (e p) := by
    simpa only [e.symm_apply_apply] using Langlands.Aubert.General.modularCharacter_continuousMulEquiv e.symm (e p)
  have hproj : d.projection (p : G) = X := by
    rw [hp]
    simpa only [Subgroup.coe_one, mul_one] using d.projection_factors X Y (1 : R.maximalCompact)
  rw [he, hs, map_mul,
    d.modularCharacter_iwasawaAN_nilpotent n (R.expUnit_mem_iwasawaN d.isMaximalAbelian d.direction Y),
    mul_one, (isExpLieAlgebra_of_isClosed S hS).modularCharacter_eq_absDetAdjoint,
    d.absDetAdjoint_iwasawaAN_exp_split X a rfl, iwasawaWeight, hproj, two_mul, Real.exp_add, pow_two]

/-- On the Iwasawa subgroup, right translation scales left Haar measure by the
square of the Iwasawa weight. -/
def IwasawaANModularCharacterStatement : Prop :=
  letI := R.locallyCompactSpace
  letI := d.isClosed_iwasawaANSubgroup.locallyCompactSpace
  ∀ p : d.iwasawaANSubgroup, (modularCharacter p : ℝ) = d.iwasawaWeight (p : G) ^ 2

theorem iwasawaANModularCharacter : d.IwasawaANModularCharacterStatement :=
  d.modularCharacter_iwasawaANSubgroup

end Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates
