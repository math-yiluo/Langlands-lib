import Langlands.Representation.RealReductive.CartanLevi
import Langlands.Representation.RealReductive.CartanFrameCompact
import Langlands.Representation.RealReductive.CompactCartanConjugacy
import Langlands.Representation.RealReductive.EllipticCartanZeroGroup
import Langlands.Representation.RealReductive.GlobalizationGroupLaw
import Langlands.Representation.RealReductive.CartanWeylFibres
import Langlands.Representation.RealReductive.RhoCoverWeylTranslate
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof

/-! # Cartan classes that meet a cuspidal Levi subgroup -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.LinearLieGroup Langlands.RealReductive.GlobalizationGroupLaw

open private conjSubalgebra_fixedSubalgebra from
  Langlands.Representation.RealReductive.CartanWeylFibres

open private conjSubalgebra_mul from
  Langlands.Representation.RealReductive.CartanFrameCompact

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 𝔟 : LieSubalgebra ℝ R.lieAlgebra}

private theorem adjoint_mul_toUnits (g : G) (X : R.lieAlgebra) :
    ((R.adjoint g X : R.lieAlgebra) : 𝔸) * (R.toUnits g : 𝔸) =
      (R.toUnits g : 𝔸) * (X : 𝔸) := by
  rw [R.coe_adjoint_apply, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

/-- A conjugate of a self-adjoint vector belonging to a θ-stable Cartan remains self-adjoint. -/
theorem adjoint_mem_pSpace_of_mem_thetaStableCartan (h𝔟 : R.IsThetaStableCartan 𝔟)
    {g : G} {X : R.lieAlgebra} (hX : X ∈ R.pSpace) (hY : R.adjoint g X ∈ 𝔟) :
    R.adjoint g X ∈ R.pSpace := by
  let Y := R.adjoint g X
  let u := R.toUnits g
  let L := (LinearMap.mulLeft ℝ (R.dagger Y - (Y : 𝔸))).comp (LinearMap.mulLeft ℝ (u : 𝔸))
  have hYcomm : Commute (Y : 𝔸) (R.dagger Y) :=
    R.commute_of_mem_thetaStableCartan h𝔟 hY (daggerLie_mem_of_isThetaStableCartan h𝔟 _ hY)
  have he : (⊤ : Submodule ℝ 𝔸) ≤ LinearMap.ker L := by
    rw [← iSup_eigenspace_mulLeft_eq_top R (R.mem_pSpace.mp hX)]
    refine iSup_le (fun s v hv => ?_)
    have hv' : (X : 𝔸) * v = s • v := Module.End.mem_eigenspace_iff.mp hv
    let c := (u : 𝔸) * v
    have hYc : (Y : 𝔸) * c = s • c := by
      dsimp only [c]
      rw [← mul_assoc, adjoint_mul_toUnits, mul_assoc, hv', mul_smul_comm]
    let a := algebraMap ℝ 𝔸 s
    let D := (Y : 𝔸) - a
    have hDa : R.dagger D = R.dagger Y - a := by
      rw [show D = (Y : 𝔸) - a from rfl, map_sub, R.dagger.apply_algebraMap]
    have hDcomm : Commute D (R.dagger D) := by
      rw [hDa]
      exact (hYcomm.sub_right (Algebra.commute_algebraMap_right _ _)).sub_left
        ((Algebra.commute_algebraMap_left _ _).sub_right (Algebra.commute_algebraMap_left _ _))
    have ha : a * c = s • c := by
      dsimp only [a]
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    have hDz : D * c = 0 := by
      change ((Y : 𝔸) - a) * c = 0
      rw [sub_mul, hYc, ha, sub_self]
    have hz : R.dagger D * c = 0 := by
      by_contra hn
      have hpos := involutionTraceForm_self_pos R.dagger_isPositive hn
      rw [involutionTraceForm_mul_left, R.dagger.apply_apply, ← mul_assoc, hDcomm.eq,
        mul_assoc, hDz, mul_zero, map_zero] at hpos
      exact (lt_irrefl 0) hpos
    rw [hDa, sub_mul, sub_eq_zero] at hz
    change (R.dagger (Y : 𝔸) - (Y : 𝔸)) * c = 0
    rw [sub_mul, hz, hYc, ha, sub_self]
  have hzero := LinearMap.mem_ker.mp (he (Submodule.mem_top : (↑u⁻¹ : 𝔸) ∈ ⊤))
  change (R.dagger (Y : 𝔸) - (Y : 𝔸)) * ((u : 𝔸) * (↑u⁻¹ : 𝔸)) = 0 at hzero
  rw [Units.mul_inv, mul_one] at hzero
  exact R.mem_pSpace.mpr (sub_eq_zero.mp hzero)

private theorem adjoint_eq_of_cartanMap_of_mem_pSpace
    (k : R.maximalCompact) (W : R.pSpace) {g : G} (hg : (k : G) * R.exp W = g)
    {X : R.lieAlgebra} (hX : X ∈ R.pSpace) (hY : R.adjoint g X ∈ R.pSpace) :
    R.adjoint g X = R.adjoint (k : G) X := by
  let u := (R.toUnits g : 𝔸)
  let Y := R.adjoint g X
  have hu : (Y : 𝔸) * u = u * (X : 𝔸) := adjoint_mul_toUnits g X
  have hXd : R.dagger (X : 𝔸) = X := R.mem_pSpace.mp hX
  have hYd : R.dagger (Y : 𝔸) = Y := R.mem_pSpace.mp hY
  have hd : R.dagger u * (Y : 𝔸) = (X : 𝔸) * R.dagger u := by
    simpa only [R.dagger.apply_mul, hXd, hYd] using
      congrArg (fun z : 𝔸 => R.dagger z) hu
  have hGram : Commute (X : 𝔸) (R.dagger u * u) := by
    change (X : 𝔸) * (R.dagger u * u) = (R.dagger u * u) * (X : 𝔸)
    rw [← mul_assoc, ← hd, mul_assoc, hu, ← mul_assoc]
  have hw := (ParabolicPair.commute_logGram hGram).smul_right ((2 : ℝ)⁻¹)
  rw [← hg, logGram_mul_exp, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    one_smul] at hw
  have he := (R.adjoint_eq_self_iff_commute (R.exp W) X).mpr (by
    rw [R.coe_toUnits_exp]
    exact hw.symm.exp_left)
  rw [← hg, map_mul, LinearEquiv.mul_apply, he]

/-- When a regular element of a θ-stable Cartan is conjugate into a Levi,
the inverse conjugator can be replaced modulo the Levi by a compact element,
which carries the split Lie algebra of the Levi into the split part of the Cartan. -/
private theorem exists_compact_of_conj_mem_levi (hR : R.IsConnectedRealPoints)
    (h𝔟 : R.IsThetaStableCartan 𝔟) (P : ParabolicPair R)
    {h : R.cartanSubgroup 𝔟} (hh : R.IsRegular (h : G)) (g : G)
    (hg : g * (h : G) * g⁻¹ ∈ P.leviSubgroup) :
    ∃ k : R.maximalCompact, g * (k : G) ∈ P.leviSubgroup ∧
      (P.splitPart.comap R.lieAlgebra.toSubmodule.subtype).map (R.adjoint (k : G)).toLinearMap ≤
        𝔟.toSubmodule ⊓ R.pSpace := by
  obtain ⟨⟨k, W⟩, hkw⟩ := (cartanHomeomorph R).surjective g⁻¹
  rw [cartanHomeomorph_apply] at hkw
  have hAdj (X : R.lieAlgebra) (hX : (X : 𝔸) ∈ P.splitPart) :
      R.adjoint g⁻¹ X = R.adjoint (k : G) X ∧
      R.adjoint g⁻¹ X ∈ 𝔟 ∧ R.adjoint g⁻¹ X ∈ R.pSpace := by
    have hXp := R.mem_pSpace.mpr (P.dagger_eq X hX)
    have hXf : X ∈ R.fixedSubalgebra (g * (h : G) * g⁻¹) :=
      R.mem_fixedSubalgebra.mpr (Subtype.ext (by
        rw [R.coe_adjoint_apply, ← R.ad_apply]
        exact hg X hX))
    have hY : R.adjoint g⁻¹ X ∈ 𝔟 := by
      rw [R.eq_fixedSubalgebra_of_mem_cartanSubgroup hR hh h𝔟.1 h.2, ←
        show R.conjSubalgebra g⁻¹ (R.fixedSubalgebra (g * (h : G) * g⁻¹)) =
          R.fixedSubalgebra (h : G) by
          rw [conjSubalgebra_fixedSubalgebra]
          congr 1
          group]
      exact ⟨X, hXf, rfl⟩
    have hYp := adjoint_mem_pSpace_of_mem_thetaStableCartan h𝔟 hXp hY
    exact ⟨adjoint_eq_of_cartanMap_of_mem_pSpace k W hkw hXp hYp, hY, hYp⟩
  refine ⟨k, ?_, ?_⟩
  · intro X hX
    let Y : R.lieAlgebra := ⟨X, P.splitPart_le hX⟩
    have he : R.adjoint (g * (k : G)) Y = Y := by
      rw [map_mul, LinearEquiv.mul_apply, ← (hAdj Y hX).1, ← LinearEquiv.mul_apply,
        ← map_mul, mul_inv_cancel, map_one]
      rfl
    simpa only [R.coe_adjoint_apply, ← R.ad_apply] using
      congrArg (fun Z : R.lieAlgebra => (Z : 𝔸)) he
  · rintro _ ⟨X, hX, rfl⟩
    obtain ⟨he, hY, hYp⟩ := hAdj X hX
    exact show R.adjoint (k : G) X ∈ 𝔟 ∧ R.adjoint (k : G) X ∈ R.pSpace by
      rw [← he]
      exact ⟨hY, hYp⟩

private theorem daggerLie_adjoint_compact (k : R.maximalCompact) (X : R.lieAlgebra) :
    R.daggerLie (R.adjoint (k : G) X) = R.adjoint (k : G) (R.daggerLie X) := by
  let u := R.toUnits (k : G)
  have hu : R.dagger (u : 𝔸) = (↑u⁻¹ : 𝔸) := by
    have h := (R.mem_maximalCompact_iff_dagger_mul_self (k : G)).mp k.2
    calc
      R.dagger (u : 𝔸) = R.dagger (u : 𝔸) * ((u : 𝔸) * (↑u⁻¹ : 𝔸)) := by
        rw [Units.mul_inv, mul_one]
      _ = (↑u⁻¹ : 𝔸) := by rw [← mul_assoc, h, one_mul]
  have hu' : R.dagger (↑u⁻¹ : 𝔸) = (u : 𝔸) := by rw [← hu, R.dagger.apply_apply]
  apply Subtype.ext
  simp only [R.coe_daggerLie, R.coe_adjoint_apply]
  change R.dagger ((u : 𝔸) * (X : 𝔸) * (↑u⁻¹ : 𝔸)) =
    (u : 𝔸) * R.dagger X * (↑u⁻¹ : 𝔸)
  rw [R.dagger.apply_mul, R.dagger.apply_mul, hu, hu', mul_assoc]

private theorem isThetaStableCartan_conj_compact (h𝔟 : R.IsThetaStableCartan 𝔟) (k : R.maximalCompact) :
    R.IsThetaStableCartan (R.conjSubalgebra (k : G) 𝔟) := by
  let e := (R.adjoint (k : G)).toLinearMap
  have he : R.lieCartan.comp e = e.comp R.lieCartan := by
    apply LinearMap.ext
    intro X
    change -(R.daggerLie (R.adjoint (k : G) X)) = R.adjoint (k : G) (-(R.daggerLie X))
    rw [daggerLie_adjoint_compact, map_neg]
  refine ⟨R.isCartanSubalgebra_conjSubalgebra (k : G) h𝔟.1, ?_⟩
  change (𝔟.toSubmodule.map e).map R.lieCartan = 𝔟.toSubmodule.map e
  rw [← Submodule.map_comp, he, Submodule.map_comp, h𝔟.2]

private theorem map_cartan_split_compact (𝔟 : LieSubalgebra ℝ R.lieAlgebra) (k : R.maximalCompact) :
    (𝔟.toSubmodule ⊓ R.pSpace).map (R.adjoint (k : G)).toLinearMap =
      (R.conjSubalgebra (k : G) 𝔟).toSubmodule ⊓ R.pSpace := by
  have hp (j : R.maximalCompact) (X : R.lieAlgebra) (hX : X ∈ R.pSpace) :
      R.adjoint (j : G) X ∈ R.pSpace := by
    have he : R.daggerLie X = X := Subtype.ext (R.mem_pSpace.mp hX)
    exact R.mem_pSpace.mpr (congrArg Subtype.val ((daggerLie_adjoint_compact j X).trans
      (congrArg (R.adjoint (j : G)) he)))
  rw [Submodule.map_inf _ (R.adjoint (k : G)).injective]
  congr 1
  apply le_antisymm
  · rintro _ ⟨X, hX, rfl⟩
    exact hp k X hX
  · intro X hX
    refine ⟨R.adjoint ((k⁻¹ : R.maximalCompact) : G) X, hp k⁻¹ X hX, ?_⟩
    change R.adjoint (k : G) (R.adjoint ((k⁻¹ : R.maximalCompact) : G) X) = X
    rw [← LinearEquiv.mul_apply, ← map_mul, Subgroup.coe_inv, mul_inv_cancel, map_one]
    rfl

private theorem exists_conjSubalgebra_eq_of_common_splitPart
    (h𝔟 : R.IsThetaStableCartan 𝔟) (h𝔥 : R.IsThetaStableCartan 𝔥) (P : ParabolicPair R)
    (hSplit𝔟 : P.splitPart = (𝔟.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    (hSplit𝔥 : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype) :
    ∃ k : R.zeroGroup, R.conjSubalgebra (k : G) 𝔟 = 𝔥 ∧ (k : G) ∈ P.leviSubgroup := by
  let hLie := zeroLeviLieAlgebra.{u, v}
  have h𝔟M := P.zeroLeviCartan_isCompactCartan hLie h𝔟 hSplit𝔟
  have h𝔥M := P.zeroLeviCartan_isCompactCartan hLie h𝔥 hSplit𝔥
  obtain ⟨m, hm⟩ := P.zeroLevi.exists_conjSubalgebra_eq_of_isCompactCartan h𝔟M h𝔥M
  have hmK : ((m : P.zeroLeviSubgroup) : G) ∈ R.maximalCompact := by
    exact (SetLike.ext_iff.mp P.zeroLevi_maximalCompact m.val).mp m.2
  let k : R.zeroGroup := ⟨m, R.maximalCompact_le_zeroGroup hmK⟩
  refine ⟨k, LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le ?_ ?_),
    (m : P.zeroLeviSubgroup).2.1⟩
  · rintro _ ⟨X, hX, rfl⟩
    obtain ⟨K, A, hK, hA, hKA⟩ := exists_cartan_compact_add_split h𝔟 ⟨X, hX⟩
    have hKA' : (K : R.lieAlgebra) + (A : R.lieAlgebra) = X := congrArg Subtype.val hKA
    have hAs : ((A : R.lieAlgebra) : 𝔸) ∈ P.splitPart := by
      rw [hSplit𝔟]
      exact ⟨A, ⟨A.2, hA⟩, rfl⟩
    have hAh : (A : R.lieAlgebra) ∈ 𝔥 := by
      rw [hSplit𝔥] at hAs
      obtain ⟨B, hB, he⟩ := hAs
      exact (Subtype.ext he : B = (A : R.lieAlgebra)) ▸ hB.1
    have hAfix : R.adjoint (k : G) (A : R.lieAlgebra) = A := by
      apply Subtype.ext
      rw [R.coe_adjoint_apply, ← R.ad_apply]
      exact (m : P.zeroLeviSubgroup).2.1 _ hAs
    let K₀ := P.zeroLeviLieEquiv hLie
      ⟨K, mem_zeroLeviLieAlgebra_of_cartan_compact h𝔟 hSplit𝔟 K hK⟩
    have hK₀ : K₀ ∈ P.zeroLeviCartan hLie 𝔟 :=
      (P.mem_zeroLeviCartan_iff hLie h𝔟 hSplit𝔟 K₀).mpr ⟨K, hK, rfl⟩
    have hAdK₀ : P.zeroLevi.adjoint (m : P.zeroLeviSubgroup) K₀ ∈ P.zeroLeviCartan hLie 𝔥 := by
      rw [← hm]
      exact ⟨K₀, hK₀, rfl⟩
    obtain ⟨J, _, hJ⟩ := (P.mem_zeroLeviCartan_iff hLie h𝔥 hSplit𝔥 _).mp hAdK₀
    have hAdK : R.adjoint (k : G) (K : R.lieAlgebra) = ↑J := Subtype.ext hJ
    change R.adjoint (k : G) X ∈ 𝔥
    rw [← hKA', map_add, hAdK, hAfix]
    exact 𝔥.add_mem J.2 hAh
  · exact ((R.finrank_cartan_eq_rank h𝔥.1).trans
      (R.finrank_cartan_eq_rank (R.isCartanSubalgebra_conjSubalgebra (k : G) h𝔟.1)).symm).le

/-- If an ambient-regular element of a θ-stable Cartan is conjugate into the Levi
of an attached parabolic, its Cartan has at least the split rank of the attaching
Cartan. At equality a conjugator of the Cartans in the zero group differs from
the given conjugator of the element by left multiplication by a Levi element. -/
theorem splitRank_le_and_conj_of_conj_mem_levi (hR : R.IsConnectedRealPoints)
    (h𝔟 : R.IsThetaStableCartan 𝔟) (h𝔥 : R.IsThetaStableCartan 𝔥) (P : ParabolicPair R)
    (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    {h : R.cartanSubgroup 𝔟} (hh : R.IsRegular (h : G)) (g : G)
    (hg : g * (h : G) * g⁻¹ ∈ P.leviSubgroup) :
    R.splitRank 𝔥 ≤ R.splitRank 𝔟 ∧
      (R.splitRank 𝔥 = R.splitRank 𝔟 → ∃ k : R.zeroGroup,
        R.conjSubalgebra (k : G) 𝔟 = 𝔥 ∧ g * (k : G)⁻¹ ∈ P.leviSubgroup) := by
  obtain ⟨k, hkL, hk⟩ := exists_compact_of_conj_mem_levi hR h𝔟 P hh g hg
  let U := 𝔥.toSubmodule ⊓ R.pSpace
  let V := 𝔟.toSubmodule ⊓ R.pSpace
  let e := R.adjoint (k : G)
  have hle : U.map e.toLinearMap ≤ V := by
    rw [hSplit, Submodule.comap_map_eq_of_injective Subtype.val_injective] at hk
    exact hk
  have hdim := Submodule.finrank_mono hle
  rw [LinearEquiv.finrank_map_eq e U] at hdim
  refine ⟨Nat.sub_le_sub_right hdim _, ?_⟩
  intro hr
  have hc : Module.finrank ℝ R.lieSplitComponent ≤ Module.finrank ℝ U :=
    Submodule.finrank_mono (le_inf (R.lieSplitComponent_le_of_isCartanSubalgebra h𝔥.1) inf_le_left)
  have hd : Module.finrank ℝ U = Module.finrank ℝ V := by
    change Module.finrank ℝ U - Module.finrank ℝ R.lieSplitComponent =
      Module.finrank ℝ V - Module.finrank ℝ R.lieSplitComponent at hr
    omega
  have heq : U.map e.toLinearMap = V :=
    Submodule.eq_of_le_of_finrank_eq hle ((e.finrank_map_eq U).trans hd)
  let b := R.conjSubalgebra ((k⁻¹ : R.maximalCompact) : G) 𝔟
  have hb : R.IsThetaStableCartan b := isThetaStableCartan_conj_compact h𝔟 k⁻¹
  have hb' : b.toSubmodule ⊓ R.pSpace = U := by
    rw [← map_cartan_split_compact 𝔟 k⁻¹]
    change V.map (R.adjoint ((k⁻¹ : R.maximalCompact) : G)).toLinearMap = U
    rw [← heq, ← Submodule.map_comp]
    have hid : (R.adjoint ((k⁻¹ : R.maximalCompact) : G)).toLinearMap.comp e.toLinearMap =
        LinearMap.id := by
      apply LinearMap.ext
      intro X
      change R.adjoint ((k⁻¹ : R.maximalCompact) : G) (R.adjoint (k : G) X) = X
      rw [← LinearEquiv.mul_apply, ← map_mul, Subgroup.coe_inv, inv_mul_cancel, map_one]
      rfl
    rw [hid, Submodule.map_id]
  have hbSplit : P.splitPart = (b.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype :=
    hb' ▸ hSplit
  obtain ⟨m, hm, hmL⟩ := exists_conjSubalgebra_eq_of_common_splitPart hb h𝔥 P hbSplit hSplit
  let k₀ : R.zeroGroup := ⟨k, R.maximalCompact_le_zeroGroup k.2⟩
  refine ⟨m * k₀⁻¹, ?_, ?_⟩
  · change R.conjSubalgebra ((m : G) * ((k⁻¹ : R.maximalCompact) : G)) 𝔟 = 𝔥
    rw [conjSubalgebra_mul]
    exact hm
  · change g * ((m : G) * (k : G)⁻¹)⁻¹ ∈ P.leviSubgroup
    rw [show g * ((m : G) * (k : G)⁻¹)⁻¹ = (g * (k : G)) * (m : G)⁻¹ by group]
    exact P.leviSubgroup.mul_mem hkL (P.leviSubgroup.inv_mem hmL)

end Langlands.RealReductive.RealReductiveGroup
