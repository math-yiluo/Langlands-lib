import Langlands.Representation.RealReductive.CartanAdaptedPositiveSystem
import Langlands.Representation.RealReductive.CartanCorootZeroLieAlgebra
import Langlands.Representation.RealReductive.CartanRootDecomposition
import Langlands.Representation.RealReductive.Levi
import Langlands.Representation.RealReductive.SplitTracePositivity

/-! # The cuspidal parabolic attached to a theta-stable Cartan -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open scoped TensorProduct DirectSum

open private regularTrace_dagger from
  Langlands.Representation.RealReductive.CartanCorootZeroLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

private theorem cartanBracket_eq_zero_iff (X Y : R.lieAlgebra) :
    ⁅X, Y⁆ = 0 ↔ (X : 𝔸) * Y = (Y : 𝔸) * X := by
  rw [← Subtype.coe_inj, LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket]
  exact sub_eq_zero

private theorem cartan_ad_eq_zero_of_splitRegular (h𝔥 : R.IsThetaStableCartan 𝔥) {A : 𝔥}
    (hReg : ∀ α, R.IsCartanRoot 𝔥 α → ¬ R.IsImaginaryCartanRoot 𝔥 α → (α A).re ≠ 0)
    {H : 𝔥} (hH : (H : R.lieAlgebra) ∈ R.pSpace) {Y : R.lieAlgebra}
    (hY : ⁅(A : R.lieAlgebra), Y⁆ = 0) : ⁅(H : R.lieAlgebra), Y⁆ = 0 := by
  classical
  let W := R.cartanRootSpace 𝔥
  have hTop : ⨆ α, W α = ⊤ := R.iSup_cartanRootSpace_eq_top h𝔥.1
  let e : (⨁ α, W α) ≃ₗ[ℂ] R.complexLieAlgebra :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap W)
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (R.iSupIndep_cartanRootSpace h𝔥.1)
        hTop)
  let D : Module.End ℂ R.complexLieAlgebra :=
    (DirectSum.toModule ℂ (𝔥 →ₗ[ℝ] ℂ) R.complexLieAlgebra
      (fun α => (α H / α A) • (W α).subtype)).comp e.symm.toLinearMap
  have hD (α : 𝔥 →ₗ[ℝ] ℂ) (Z : W α) :
      D (Z : R.complexLieAlgebra) = (α H / α A) • (Z : R.complexLieAlgebra) := by
    have he : e.symm (Z : R.complexLieAlgebra) =
        DirectSum.lof ℂ (𝔥 →ₗ[ℝ] ℂ) (fun β => ↥(W β)) α Z := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact (DirectSum.coeLinearMap_lof W α Z).symm
    change (DirectSum.toModule ℂ (𝔥 →ₗ[ℝ] ℂ) R.complexLieAlgebra
      (fun α => (α H / α A) • (W α).subtype)) (e.symm Z) = _
    rw [he, DirectSum.toModule_lof]
    rfl
  have hFactor : ⊤ ≤ LinearMap.ker
      (R.cartanAdjointEndomorphism H - D.comp (R.cartanAdjointEndomorphism A)) := by
    rw [← hTop]
    refine iSup_le fun α Z hZ => ?_
    have hWeight := (R.mem_cartanRootSpace 𝔥).mp hZ
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero]
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] (H : R.lieAlgebra), Z⁆ = D ⁅(1 : ℂ) ⊗ₜ[ℝ] (A : R.lieAlgebra), Z⁆
    rw [hWeight H, hWeight A, map_smul, hD α ⟨Z, hZ⟩, smul_smul, mul_comm (α A)]
    by_cases hA : α A = 0
    · rw [hA, mul_zero, zero_smul]
      by_cases hα : α = 0
      · simp [hα]
      by_cases hZ0 : Z = 0
      · simp [hZ0]
      have hRoot : R.IsCartanRoot 𝔥 α := ⟨hα, fun he => hZ0 (by simpa [W, he] using hZ)⟩
      have hImag : R.IsImaginaryCartanRoot 𝔥 α := by
        by_contra hn
        exact hReg α hRoot hn (by simp [hA])
      have hz : α H = 0 := Complex.ext (hImag.2 H)
        (cartanRoot_im_eq_zero_of_mem_pSpace h𝔥 hRoot H hH)
      rw [hz, zero_smul]
    · rw [div_mul_cancel₀ _ hA]
  have hZ := LinearMap.mem_ker.mp (hFactor (Submodule.mem_top (x := (1 : ℂ) ⊗ₜ[ℝ] Y)))
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero, RealReductiveGroup.cartanAdjointEndomorphism,
    LieAlgebra.ad_apply, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, hY,
    TensorProduct.tmul_zero, map_zero] at hZ
  simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hZ

private theorem traceForm_eq_zero_of_mem_realKAlgebra {K H : R.lieAlgebra}
    (hK : K ∈ R.realKAlgebra) (hH : H ∈ R.pSpace) :
    traceForm (K : 𝔸) (H : 𝔸) = 0 := by
  have ht := regularTrace_dagger R ((K : 𝔸) * H)
  rw [R.dagger.apply_mul, R.mem_realKAlgebra.mp hK, R.mem_pSpace.mp hH, mul_neg, map_neg] at ht
  change -traceForm (H : 𝔸) (K : 𝔸) = traceForm (K : 𝔸) (H : 𝔸) at ht
  rw [traceForm_comm (H : 𝔸) (K : 𝔸)] at ht
  linarith

/-- The compact part of a θ-stable Cartan lies in the zero Levi Lie algebra
of the parabolic attached to its split part. -/
theorem mem_zeroLeviLieAlgebra_of_cartan_compact (h𝔥 : R.IsThetaStableCartan 𝔥)
    {P : ParabolicPair R}
    (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    (K : 𝔥) (hK : (K : R.lieAlgebra) ∈ R.realKAlgebra) :
    (K : R.lieAlgebra) ∈ P.zeroLeviLieAlgebra := by
  intro H hH
  rw [hSplit] at hH
  obtain ⟨H', hH', he⟩ := Submodule.mem_map.mp hH
  change (H' : 𝔸) = H at he
  rw [← he]
  exact ⟨(R.commute_of_mem_cartan h𝔥.1 K.2 hH'.1).eq,
    traceForm_eq_zero_of_mem_realKAlgebra hK hH'.2⟩

/-- In the zero Levi Lie algebra, the Cartan is the restriction of the compact
part of the original Cartan. -/
theorem isCartanSubalgebra_zeroLevi_compactPart (h𝔥 : R.IsThetaStableCartan 𝔥)
    (P : ParabolicPair R)
    (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype) :
    ((𝔥 ⊓ R.realKAlgebra).comap P.zeroLeviLieAlgebra.incl).IsCartanSubalgebra := by
  let M := P.zeroLeviLieAlgebra
  let T := (𝔥 ⊓ R.realKAlgebra).comap M.incl
  have hT (X : M) : X ∈ T ↔ (X : R.lieAlgebra) ∈ 𝔥 ∧ (X : R.lieAlgebra) ∈ R.realKAlgebra :=
    (𝔥.mem_inf R.realKAlgebra (X : R.lieAlgebra))
  have hSplitMem (H : 𝔥) (hH : (H : R.lieAlgebra) ∈ R.pSpace) : ((H : R.lieAlgebra) : 𝔸) ∈ P.splitPart := by
    rw [hSplit]
    exact Submodule.mem_map_of_mem ⟨H.2, hH⟩
  let : IsLieAbelian T := ⟨fun X Y => by
    apply Subtype.ext
    apply Subtype.ext
    exact (cartanBracket_eq_zero_iff _ _).mpr
      (R.commute_of_mem_cartan h𝔥.1 ((hT X).mp X.2).1 ((hT Y).mp Y.2).1).eq⟩
  refine ⟨inferInstance, le_antisymm ?_ (LieSubalgebra.le_normalizer T)⟩
  intro X hX
  have hXCartan : (X : R.lieAlgebra) ∈ 𝔥 := by
    rw [← h𝔥.1.self_normalizing]
    apply (𝔥.mem_normalizer_iff (X : R.lieAlgebra)).mpr
    intro Y hY
    obtain ⟨K, H, hK, hH, hKH⟩ := exists_cartan_compact_add_split h𝔥 ⟨Y, hY⟩
    let K' : M := ⟨K, mem_zeroLeviLieAlgebra_of_cartan_compact h𝔥 hSplit K hK⟩
    have hK' : K' ∈ T := (hT K').mpr ⟨K.2, hK⟩
    have hbK : ⁅(X : R.lieAlgebra), (K : R.lieAlgebra)⁆ ∈ 𝔥 :=
      ((hT ⁅X, K'⁆).mp ((T.mem_normalizer_iff X).mp hX _ hK')).1
    have hbH : ⁅(X : R.lieAlgebra), (H : R.lieAlgebra)⁆ = 0 :=
      (cartanBracket_eq_zero_iff _ _).mpr (X.2 _ (hSplitMem H hH)).1
    rw [← show (K : R.lieAlgebra) + (H : R.lieAlgebra) = Y from congrArg Subtype.val hKH,
      lie_add, hbH, add_zero]
    exact hbK
  obtain ⟨K, H, hK, hH, hKH⟩ := exists_cartan_compact_add_split h𝔥 ⟨X, hXCartan⟩
  have hKH' : (K : R.lieAlgebra) + (H : R.lieAlgebra) = (X : R.lieAlgebra) :=
    congrArg Subtype.val hKH
  have ht := (X.2 _ (hSplitMem H hH)).2
  change traceForm (X : R.lieAlgebra).val (H : R.lieAlgebra).val = 0 at ht
  rw [← hKH', Submodule.coe_add, traceForm_add_left, traceForm_eq_zero_of_mem_realKAlgebra hK hH,
    zero_add] at ht
  have hH0 : (H : R.lieAlgebra) = 0 := by
    apply Subtype.ext
    by_contra hne
    exact (P.traceForm_self_pos_of_mem (hSplitMem H hH) hne).ne' ht
  rw [hH0, add_zero] at hKH'
  exact (hT X).mpr ⟨hXCartan, hKH' ▸ hK⟩

/-- The split part of a θ-stable Cartan defines a cuspidal parabolic pair, with any
split-regular vector as its regular element. -/
theorem exists_cuspidalParabolic_of_cartan_splitRegular (h𝔥 : R.IsThetaStableCartan 𝔥)
    {A : 𝔥} (hA : (A : R.lieAlgebra) ∈ R.pSpace)
    (hReg : ∀ α, R.IsCartanRoot 𝔥 α → ¬ R.IsImaginaryCartanRoot 𝔥 α → (α A).re ≠ 0) :
    ∃ P : ParabolicPair R, P.IsCuspidal ∧ P.regular = ((A : R.lieAlgebra) : 𝔸) ∧
      P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype := by
  let P : ParabolicPair R :=
    { splitPart := (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype
      splitPart_le := by
        rintro _ ⟨X, _, rfl⟩
        exact X.2
      dagger_eq := by
        rintro _ ⟨X, hX, rfl⟩
        exact R.mem_pSpace.mp hX.2
      commute := by
        rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
        exact (R.commute_of_mem_cartan h𝔥.1 hX.1 hY.1).eq
      mem_splitPart := by
        intro X hX hXd hXc
        let X' : R.lieAlgebra := ⟨X, hX⟩
        have hX' : X' ∈ 𝔥 := by
          rw [← h𝔥.1.self_normalizing]
          apply (𝔥.mem_normalizer_iff X').mpr
          intro Y hY
          have hXY : ⁅X', Y⁆ = 0 := (cartanBracket_eq_zero_iff _ _).mpr
            (hXc Y Y.2 (by
              rintro _ ⟨H, hH, rfl⟩
              exact (R.commute_of_mem_cartan h𝔥.1 hH.1 hY).eq))
          rw [hXY]
          exact 𝔥.zero_mem
        exact ⟨X', ⟨hX', R.mem_pSpace.mpr hXd⟩, rfl⟩
      regular := (A : R.lieAlgebra).val
      regular_mem := ⟨(A : R.lieAlgebra), ⟨A.2, hA⟩, rfl⟩
      regular_spec := by
        rintro Y hY hAY _ ⟨H, hH, rfl⟩
        exact (cartanBracket_eq_zero_iff H ⟨Y, hY⟩).mp
          (cartan_ad_eq_zero_of_splitRegular h𝔥 hReg (H := ⟨H, hH.1⟩) hH.2
            ((cartanBracket_eq_zero_iff (A : R.lieAlgebra) ⟨Y, hY⟩).mpr hAY)) }
  have hP : P.IsCuspidal :=
    ⟨(𝔥 ⊓ R.realKAlgebra).comap P.zeroLeviLieAlgebra.incl,
      isCartanSubalgebra_zeroLevi_compactPart h𝔥 P rfl, fun _ hX => hX.2⟩
  exact ⟨P, hP, rfl, rfl⟩

end Langlands.RealReductive.RealReductiveGroup
