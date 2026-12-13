import Langlands.Representation.RealReductive.CompactCartanKRootBasis
import Langlands.Representation.RealReductive.CompactCartanExponentialProof
import Langlands.Representation.RealReductive.CompactCartanCharacterDataProof

/-! # The centralizer of a compact-regular Lie algebra element -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct
open Langlands.LinearLieGroup

universe u v

namespace Langlands.LinearLieGroup

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A] {K : Subgroup Aˣ} {B : LinearMap.BilinForm ℝ A}

/-- An element fixing a Lie algebra element with commutative Lie centralizer
has a logarithm commuting with that Lie algebra element. -/
theorem exists_commuting_log_of_regular (hB : IsInvariantPositiveForm K B)
    (hc : IsCompact (K : Set Aˣ)) (hconn : IsConnected (K : Set Aˣ))
    {X : A} (hX : X ∈ lieSubmodule K hc.isClosed)
    (hreg : ∀ Y ∈ lieSubmodule K hc.isClosed, Commute X Y →
      ∀ Z ∈ lieSubmodule K hc.isClosed, Commute X Z → Commute Y Z)
    {g : Aˣ} (hg : g ∈ K) (hfix : Commute (g : A) X) :
    ∃ Y ∈ lieSubmodule K hc.isClosed, Commute X Y ∧ expUnit A Y = g := by
  let Z := K ⊓ Subgroup.centralizer {g}
  let H := identityComponent Z
  have hHK : H ≤ K := (identityComponent_le Z).trans inf_le_left
  have hHc : IsCompact (H : Set Aˣ) := hc.of_isClosed_subset
    (isClosed_identityComponent (isClosed_inf_centralizer hc.isClosed g)) hHK
  let L := lieSubmodule H hHc.isClosed
  have hle : L ≤ lieSubmodule K hc.isClosed := fun _ hY s => hHK (hY s)
  have hmem {Y : A} (hY : Y ∈ lieSubmodule K hc.isClosed) (hy : Commute (g : A) Y) :
      Y ∈ L := by
    apply expUnit_smul_mem_identityComponent
    intro s
    refine Subgroup.mem_inf.mpr ⟨hY s, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    ext
    simp only [Units.val_mul, coe_expUnit]
    exact (hy.smul_right s).exp_right.symm.eq
  have hgH : g ∈ H := by
    obtain ⟨Y, hY, he⟩ := subset_expUnit_image_of_isCompact hB le_rfl hc hconn hg
    have hy := hmem hY (by rw [← he, coe_expUnit]; exact (Commute.refl Y).exp_left) 1
    rwa [one_smul, he] at hy
  let T := L ⊓ (commutatorMap X).ker
  have hcomm {Y : A} (hY : Y ∈ T) : Commute X Y :=
    commutatorMap_eq_zero_iff.mp (LinearMap.mem_ker.mp hY.2)
  have hXT : X ∈ T := ⟨hmem hX hfix, LinearMap.mem_ker.mpr
    (commutatorMap_eq_zero_iff.mpr (Commute.refl X))⟩
  have hT : IsMaximalCommutative L T :=
    ⟨inf_le_left, fun _ hy _ hz => hreg _ (hle hy.1) (hcomm hy) _ (hle hz.1) (hcomm hz),
      fun _ hy h => ⟨hy, LinearMap.mem_ker.mpr (commutatorMap_eq_zero_iff.mpr (h X hXT).symm)⟩⟩
  have hgt (Y : A) (hy : Y ∈ T) : Commute (g : A) Y := by
    apply commute_of_forall_commute_exp
    intro s
    have e := Subgroup.mem_centralizer_singleton_iff.mp
      (Subgroup.mem_inf.mp (identityComponent_le Z (hy.1 s))).2
    exact congrArg Units.val e.symm
  obtain ⟨Y, hY, he⟩ := exists_mem_expUnit_eq_of_commute hB hHK hHc
    (isConnected_identityComponent Z) hT hgH hgt
  exact ⟨Y, hle hY.1, hcomm hY, he⟩

end Langlands.LinearLieGroup

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

/-- For an element regular for the compact roots, its centralizer in the compact
Lie algebra is contained in the Cartan. -/
theorem mem_cartan_of_commute_of_compactRegular (h𝔱 : R.IsCompactCartan 𝔱)
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {X : 𝔱} (hX : ∀ α, R.IsCompactRoot 𝔱 α → α X ≠ 0)
    {Y : R.lieAlgebra} (hY : Y ∈ R.realKAlgebra) (hc : ⁅(X : R.lieAlgebra), Y⁆ = 0) :
    Y ∈ 𝔱 := by
  classical
  obtain ⟨D, hD, hΔD⟩ := hΔ
  obtain ⟨S, α, -, hb, -⟩ := R.exists_sortedWeightBasis_kAlgebra h𝔱 D hD hΔD
  let y : R.kAlgebra := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y, R.mem_kAlgebra_iff_complexLieCartan.mpr
    (by rw [R.complexLieCartan_tmul, R.mem_realKAlgebra_iff_lieCartan.mp hY])⟩
  let x : R.kAlgebra := R.complexCartanInKEquiv h𝔱 (R.complexCartanOne X)
  have he (i : Fin S.n) : ⁅x, S.b i⁆ = α i X • S.b i := by
    apply Subtype.ext
    exact (R.mem_rootSpace 𝔱).mp (hb i) X
  have hy : ⁅x, y⁆ = 0 := by
    apply Subtype.ext
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra), (1 : ℂ) ⊗ₜ[ℝ] Y⁆ = 0
    rw [LieAlgebra.ExtendScalars.bracket_tmul, hc, TensorProduct.tmul_zero]
  have hz : (y : R.complexLieAlgebra) ∈ R.rootSpace 𝔱 0 := by
    let T := (R.rootSpace 𝔱 0).comap R.kAlgebra.incl.toLinearMap
    change y ∈ T
    have hz' := congrArg (LieAlgebra.ad ℂ R.kAlgebra x) (S.b.sum_repr y)
    simp only [map_sum, map_smul, LieAlgebra.ad_apply, he, hy, smul_smul] at hz'
    have hcoeff := Fintype.linearIndependent_iff.mp S.b.linearIndependent _ hz'
    rw [← S.b.sum_repr y]
    refine T.sum_mem fun i _ => ?_
    by_cases h : α i = 0
    · exact T.smul_mem _ (show (S.b i : R.complexLieAlgebra) ∈ R.rootSpace 𝔱 0 from h ▸ hb i)
    have hr := (R.isCompactRoot_iff_mem_kAlgebra_of_rootVector h𝔱 h (hb i)
      (fun heq => S.b.ne_zero i (Subtype.ext heq))).mpr (S.b i).property
    rw [(mul_eq_zero.mp (hcoeff i)).resolve_right (hX _ hr), zero_smul]
    exact T.zero_mem
  obtain ⟨V, W, h⟩ := R.exists_cartan_parts_of_mem_zeroRootSpace h𝔱.1 hz
  have h' : Y = V := by
    simpa [y] using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) h
  exact h'.symm ▸ V.property

/-- In a connected group every compact element fixing a compact-regular
Cartan element is an exponential from the Cartan. -/
theorem exists_cartan_exp_eq_of_compactRegular [ConnectedSpace G]
    (h𝔱 : R.IsCompactCartan 𝔱) {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {X : 𝔱} (hX : ∀ α, R.IsCompactRoot 𝔱 α → α X ≠ 0)
    {k : G} (hk : k ∈ R.maximalCompact) (hfix : R.adjoint k X = X) :
    ∃ Y : 𝔱, R.exp (Y : R.lieAlgebra) = k := by
  let e := R.fullSliceEquiv (R.zeroGroup_eq_top_of_isCompactCartan h𝔱)
  have : ConnectedSpace R.zeroGroup := e.symm.surjective.connectedSpace e.symm.continuous
  let x := ((X : R.lieAlgebra) : A)
  have hx : x ∈ R.compactLieAlgebra := by
    rw [R.compactLieAlgebra_eq_map_realKAlgebra]
    exact ⟨X, h𝔱.2 X.property, rfl⟩
  have aux {y : A} (hy : y ∈ R.compactLieAlgebra) (hc : Commute x y) :
      ∃ Y : 𝔱, ((Y : R.lieAlgebra) : A) = y := by
    rw [R.compactLieAlgebra_eq_map_realKAlgebra] at hy
    obtain ⟨Y, hY, rfl⟩ := hy
    exact ⟨⟨Y, R.mem_cartan_of_commute_of_compactRegular h𝔱 hΔ hX hY
      (Subtype.ext (sub_eq_zero.mpr hc.eq))⟩, rfl⟩
  have hreg (y : A) (hy : y ∈ R.compactLieAlgebra) (hc : Commute x y)
      (z : A) (hz : z ∈ R.compactLieAlgebra) (hd : Commute x z) : Commute y z := by
    obtain ⟨Y, rfl⟩ := aux hy hc
    obtain ⟨Z, rfl⟩ := aux hz hd
    exact R.commute_of_mem_thetaStableCartan h𝔱.isThetaStableCartan Y.property Z.property
  obtain ⟨y, hy, hc, he⟩ := exists_commuting_log_of_regular
    R.isInvariantPositiveForm_compactToUnits_range R.isCompact_compactToUnits_range
    R.isConnected_compactToUnits_range hx hreg (g := R.toUnits k) ⟨⟨k, hk⟩, rfl⟩
    ((R.adjoint_eq_self_iff_commute k X).mp hfix)
  obtain ⟨Y, rfl⟩ := aux hy hc
  exact ⟨Y, R.isEmbedding.injective ((R.toUnits_exp _).trans he)⟩

local notation "N" => weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱)

/-- The normalizer of the compact Cartan in the identity component is compactly realized. -/
theorem mem_maximalCompact_of_compactCartan_normalizer (h𝔱 : R.IsCompactCartan 𝔱)
    {n : G} (hn : n ∈ N) : n ∈ R.maximalCompact := by
  let Z : R.lieAlgebra := ⟨R.logGram n, R.logGram_mem_lieAlgebra n⟩
  have hZ : Z ∈ 𝔱 := by
    rw [← h𝔱.1.self_normalizing]
    apply (𝔱.mem_normalizer_iff Z).mpr
    intro X hX
    let Y := R.adjoint n X
    have hY : Y ∈ 𝔱 := (compactCartanCharacterData R 𝔱 h𝔱).2.1 n hn X hX
    let a := (R.toUnits n : A)
    have he : (Y : A) * a = a * (X : A) := by
      dsimp only [Y, a]
      rw [R.coe_adjoint_apply, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    have hd : R.dagger a * (Y : A) = (X : A) * R.dagger a := by
      have hd' := congrArg R.dagger he
      simpa only [R.dagger.apply_mul, R.mem_realKAlgebra.mp (h𝔱.2 hX),
        R.mem_realKAlgebra.mp (h𝔱.2 hY), mul_neg, neg_mul, neg_inj] using hd'
    have hc : Commute (X : A) (R.dagger a * a) := by
      change (X : A) * (R.dagger a * a) = R.dagger a * a * (X : A)
      rw [← mul_assoc, ← hd, mul_assoc, he, mul_assoc]
    have hz : ⁅Z, X⁆ = 0 := Subtype.ext (sub_eq_zero.mpr
      (ParabolicPair.commute_logGram (g := n) hc).symm.eq)
    rw [hz]
    exact 𝔱.zero_mem
  have hz : Z = 0 := (Submodule.disjoint_def.mp R.isCompl_realKAlgebra_pSpace.disjoint) _
    (h𝔱.2 hZ) (R.mem_pSpace.mpr (R.dagger_logGram n))
  have he : R.logGram n = 0 := congrArg Subtype.val hz
  rw [R.mem_maximalCompact_iff_dagger_mul_self, ← R.exp_logGram, he, NormedSpace.exp_zero]

/-- Compact regularity suffices for triviality of a compact Weyl stabilizer. -/
theorem compactWeylGroup_mk_eq_one_of_compactRegular [ConnectedSpace G]
    (h𝔱 : R.IsCompactCartan 𝔱) {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {X : 𝔱} (hX : ∀ α, R.IsCompactRoot 𝔱 α → α X ≠ 0)
    (n : N) (hn : R.adjoint (n : G) X = X) :
    (QuotientGroup.mk n : R.compactWeylGroup 𝔱) = 1 := by
  obtain ⟨Y, he⟩ := R.exists_cartan_exp_eq_of_compactRegular h𝔱 hΔ hX
    (R.mem_maximalCompact_of_compactCartan_normalizer h𝔱 n.property) hn
  rw [QuotientGroup.eq_one_iff, weylConjugation_ker]
  refine ⟨n.property.1, Subgroup.mem_centralizer_iff.mpr ?_⟩
  intro b hb
  have h := congrArg R.exp ((R.mem_compactCartanSubgroup.mp hb).2 _ Y.property)
  rw [R.exp_adjoint_eq, he] at h
  exact mul_inv_eq_iff_eq_mul.mp h

end Langlands.RealReductive.RealReductiveGroup
