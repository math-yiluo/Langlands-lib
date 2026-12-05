import Langlands.Representation.NormalizedIntertwining.UnnormalizedConvergence
import Langlands.Representation.Plancherel.CompactIntertwiningUniformNumerator
import Langlands.Representation.Jacquet.DiagonalIwahoriContraction
import Langlands.Representation.Jacquet.IwahoriStablePairingData
import Langlands.Group.GL.InverseTransposeIwahoriProof
import Langlands.Group.GL.BlockIwahoriDefinitions
import Langlands.Group.GL.OppositeBlocks
import Langlands.Representation.RankinSelberg.RankOneMatrixFunctionalEquationComparisonPrincipalFixedDual
import Langlands.Representation.Conductor.PrincipalCongruenceBasisProof

/-!
# Opposite Iwahori contraction bases for the source and target radicals

The block radical of `GL_{m+1}` and its conjugate `w_σ⁻¹ U_{σB} w_σ` have cofinal compact open
subgroups with Iwahori contractions in both orders, the hypotheses of the Library's uniform
numerator theorem for the standard compact operators. See the paired Markdown.
-/

noncomputable section

open Topology

namespace Langlands.Jacquet

universe uG

section Transport

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
/-- Iwahori contractions transport along topological group automorphisms, all subgroups being
pulled back by the inverse. -/
theorem IsIwahoriContraction.transport (φ : G ≃ₜ* G) {K : OpenSubgroup G}
    {N M Nbar : Subgroup G} {g : G} (h : IsIwahoriContraction K N M Nbar g) :
    IsIwahoriContraction (K.comap φ.symm.toMonoidHom φ.symm.continuous)
      (N.comap φ.symm.toMonoidHom) (M.comap φ.symm.toMonoidHom)
      (Nbar.comap φ.symm.toMonoidHom) (φ g) := by
  have hb : ∀ (H : Subgroup G) (x : G),
      x ∈ H.comap φ.symm.toMonoidHom ↔ φ.symm x ∈ H := fun _ _ => Iff.rfl
  have hK : ∀ x : G, x ∈ K.comap φ.symm.toMonoidHom φ.symm.continuous ↔ φ.symm x ∈ K :=
    fun _ => Iff.rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hb, ContinuousMulEquiv.symm_apply_apply]
    exact h.mem_levi
  · intro k hk
    obtain ⟨l, hl, m, hm, u, hu, he⟩ := h.factor (φ.symm k) ((hK k).mp hk)
    refine ⟨φ l, ⟨?_, ?_⟩, φ m, ⟨?_, ?_⟩, φ u, ⟨?_, ?_⟩, ?_⟩
    · change φ.symm (φ l) ∈ K
      rw [ContinuousMulEquiv.symm_apply_apply]
      exact hl.1
    · change φ.symm (φ l) ∈ Nbar
      rw [ContinuousMulEquiv.symm_apply_apply]
      exact hl.2
    · change φ.symm (φ m) ∈ K
      rw [ContinuousMulEquiv.symm_apply_apply]
      exact hm.1
    · change φ.symm (φ m) ∈ M
      rw [ContinuousMulEquiv.symm_apply_apply]
      exact hm.2
    · change φ.symm (φ u) ∈ K
      rw [ContinuousMulEquiv.symm_apply_apply]
      exact hu.1
    · change φ.symm (φ u) ∈ N
      rw [ContinuousMulEquiv.symm_apply_apply]
      exact hu.2
    · rw [← map_mul, ← map_mul, ← he, ContinuousMulEquiv.apply_symm_apply]
  · intro u hu
    have h' := h.upper (φ.symm u) hu
    refine ⟨?_, ?_⟩
    · change φ.symm _ ∈ K
      rw [map_mul, map_mul, map_inv, ContinuousMulEquiv.symm_apply_apply]
      exact h'.1
    · change φ.symm _ ∈ N
      rw [map_mul, map_mul, map_inv, ContinuousMulEquiv.symm_apply_apply]
      exact h'.2
  · intro x hx
    have h' := h.levi (φ.symm x) hx
    refine ⟨?_, ?_⟩
    · change φ.symm _ ∈ K
      rw [map_mul, map_mul, map_inv, ContinuousMulEquiv.symm_apply_apply]
      exact h'.1
    · change φ.symm _ ∈ M
      rw [map_mul, map_mul, map_inv, ContinuousMulEquiv.symm_apply_apply]
      exact h'.2
  · intro l hl
    have h' := h.lower (φ.symm l) hl
    refine ⟨?_, ?_⟩
    · change φ.symm _ ∈ K
      rw [map_mul, map_mul, map_inv, ContinuousMulEquiv.symm_apply_apply]
      exact h'.1
    · change φ.symm _ ∈ Nbar
      rw [map_mul, map_mul, map_inv, ContinuousMulEquiv.symm_apply_apply]
      exact h'.2
  · intro x hx
    obtain ⟨r, hr⟩ := h.exhaust (φ.symm x) hx
    refine ⟨r, ?_⟩
    change φ.symm _ ∈ K
    simpa only [map_mul, map_inv, map_pow, ContinuousMulEquiv.symm_apply_apply] using hr
  · intro L
    obtain ⟨s, hs⟩ := h.contract (L.comap φ.toMonoidHom φ.continuous)
    refine ⟨s, fun l hl => ?_⟩
    have h' := hs (φ.symm l) hl
    change φ _ ∈ L at h'
    simpa only [map_mul, map_inv, map_pow, ContinuousMulEquiv.apply_symm_apply] using h'

omit [IsTopologicalGroup G] in
/-- Opposite Iwahori contraction bases transport along topological group automorphisms. -/
theorem HasOppositeIwahoriContractionBasis.transport (φ : G ≃ₜ* G) {N M Nbar : Subgroup G}
    {g : G} (h : HasOppositeIwahoriContractionBasis N M Nbar g) :
    HasOppositeIwahoriContractionBasis (N.comap φ.symm.toMonoidHom) (M.comap φ.symm.toMonoidHom)
      (Nbar.comap φ.symm.toMonoidHom) (φ g) := by
  intro O hO h1
  obtain ⟨K, hKc, hKO, hc, hc'⟩ := h (φ ⁻¹' O) (hO.preimage φ.continuous)
    (by simpa only [Set.mem_preimage, map_one] using h1)
  refine ⟨K.comap φ.symm.toMonoidHom φ.symm.continuous, ?_, ?_, hc.transport φ, ?_⟩
  · have he : ((K.comap φ.symm.toMonoidHom φ.symm.continuous : OpenSubgroup G) : Set G) =
        φ '' (K : Set G) := by
      ext x
      constructor
      · intro hx
        exact ⟨φ.symm x, hx, ContinuousMulEquiv.apply_symm_apply φ x⟩
      · rintro ⟨y, hy, rfl⟩
        change φ.symm (φ y) ∈ K
        rw [ContinuousMulEquiv.symm_apply_apply]
        exact hy
    rw [he]
    exact hKc.image φ.continuous
  · intro x hx
    have h' := hKO hx
    change φ (φ.symm x) ∈ O at h'
    rwa [ContinuousMulEquiv.apply_symm_apply] at h'
  · rw [← map_inv]
    exact hc'.transport φ

end Transport

section Block

open GeneralLinear Conductor

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {m : ℕ} (B : BlockShape (m + 1))

/-- The opposite contraction for a block scalar, obtained from the forward one through the
inverse-transpose automorphism. -/
theorem isIwahoriContraction_opposite_blockScalar {level : ℕ} (a : Fin B.length → Eˣ)
    (h : IsIwahoriContraction (principalLevelOpenSubgroup E m level)
      (B.unipotentSubgroup E) (B.leviSubgroup E) (B.oppositeUnipotentSubgroup E)
      (B.blockScalar E a)) :
    IsIwahoriContraction (principalLevelOpenSubgroup E m level)
      (B.oppositeUnipotentSubgroup E) (B.leviSubgroup E) (B.unipotentSubgroup E)
      (B.blockScalar E a)⁻¹ := by
  have hff (x : GeneralLinear (m + 1) E) :
      inverseTranspose (m + 1) E (inverseTranspose (m + 1) E x) = x :=
    inverseTranspose_involutive _ _ x
  have hfg : inverseTranspose (m + 1) E (B.blockScalar E a) = (B.blockScalar E a)⁻¹ :=
    B.inverseTranspose_blockScalar E a
  have hJ {x : GeneralLinear (m + 1) E} (hx : x ∈ principalLevelOpenSubgroup E m level) :
      inverseTranspose (m + 1) E x ∈ principalLevelOpenSubgroup E m level :=
    Conductor.inverseTranspose_mem_principalLevelSubgroup E m level hx
  have hN {x : GeneralLinear (m + 1) E}
      (hx : x ∈ (principalLevelOpenSubgroup E m level).toSubgroup ⊓ B.unipotentSubgroup E) :
      inverseTranspose (m + 1) E x ∈
        (principalLevelOpenSubgroup E m level).toSubgroup ⊓ B.oppositeUnipotentSubgroup E :=
    ⟨hJ hx.1, (B.inverseTranspose_mem_oppositeUnipotentSubgroup_iff E x).mpr hx.2⟩
  have hO {x : GeneralLinear (m + 1) E}
      (hx : x ∈ (principalLevelOpenSubgroup E m level).toSubgroup ⊓
        B.oppositeUnipotentSubgroup E) :
      inverseTranspose (m + 1) E x ∈
        (principalLevelOpenSubgroup E m level).toSubgroup ⊓ B.unipotentSubgroup E :=
    ⟨hJ hx.1, (B.inverseTranspose_mem_unipotentSubgroup_iff E x).mpr hx.2⟩
  have hM {x : GeneralLinear (m + 1) E}
      (hx : x ∈ (principalLevelOpenSubgroup E m level).toSubgroup ⊓ B.leviSubgroup E) :
      inverseTranspose (m + 1) E x ∈
        (principalLevelOpenSubgroup E m level).toSubgroup ⊓ B.leviSubgroup E :=
    ⟨hJ hx.1, (B.inverseTranspose_mem_leviSubgroup_iff E x).mpr hx.2⟩
  refine ⟨(B.leviSubgroup E).inv_mem h.mem_levi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨l, hl, b, hb, u, hu, he⟩ := h.factor (inverseTranspose (m + 1) E x) (hJ hx)
    exact ⟨inverseTranspose (m + 1) E l, hO hl, inverseTranspose (m + 1) E b, hM hb,
      inverseTranspose (m + 1) E u, hN hu,
      by simpa only [hff, map_mul] using congrArg (inverseTranspose (m + 1) E) he⟩
  · intro x hx
    simpa only [map_mul, map_inv, hfg, hff, inv_inv] using hN (h.upper _ (hO hx))
  · intro x hx
    simpa only [map_mul, map_inv, hfg, hff, inv_inv] using hM (h.levi _ (hM hx))
  · intro x hx
    simpa only [map_mul, map_inv, hfg, hff, inv_inv] using hO (h.lower _ (hN hx))
  · intro x hx
    obtain ⟨j, hj⟩ := h.exhaust (inverseTranspose (m + 1) E x)
      ((B.inverseTranspose_mem_unipotentSubgroup_iff E x).mpr hx)
    exact ⟨j, by simpa only [map_mul, map_inv, map_pow, hfg, hff, inv_inv] using hJ hj⟩
  · intro L
    let L' := L.comap (inverseTranspose (m + 1) E).toMonoidHom (continuous_inverseTranspose _ _)
    obtain ⟨j, hj⟩ := h.contract L'
    refine ⟨j, fun x hx => ?_⟩
    have hmem : inverseTranspose (m + 1) E ((B.blockScalar E a ^ j)⁻¹ *
        inverseTranspose (m + 1) E x * B.blockScalar E a ^ j) ∈ L :=
      hj (inverseTranspose (m + 1) E x) (hN hx)
    simpa only [map_mul, map_inv, map_pow, hfg, hff, inv_inv] using hmem

/-- **The source basis.** For a block scalar with strictly increasing valuations, the upper
block radical, the block Levi and the opposite radical have an opposite Iwahori contraction
basis of principal congruence subgroups. -/
theorem hasOppositeIwahoriContractionBasis_blockScalar (a : Fin B.length → Eˣ)
    (ha : StrictMono fun i => ValuativeRel.valuation E (a i : E)) :
    HasOppositeIwahoriContractionBasis (B.unipotentSubgroup E) (B.leviSubgroup E)
      (B.oppositeUnipotentSubgroup E) (B.blockScalar E a) := by
  intro O hO h1
  obtain ⟨level, hlevel, hsub⟩ := exists_pos_principalLevelOpenSubgroup_subset E m
    (hO.mem_nhds h1)
  let d : Fin (m + 1) → Eˣ := fun i => a (B.coordinateBlock i)
  have hd : Iwasawa.diagonalUnits d = B.blockScalar E a := by
    apply Units.ext
    rw [B.coe_blockScalar]
    rfl
  have hb (i j : Fin (m + 1)) (hij : B.coordinateBlock i = B.coordinateBlock j) :
      ValuativeRel.valuation E (d i : E) = ValuativeRel.valuation E (d j : E) :=
    congrArg (fun i => ValuativeRel.valuation E (a i : E)) hij
  have hbase := diagonalUnits_isIwahoriContraction B d hb (fun _ _ hij => ha hij) hlevel
  rw [hd] at hbase
  exact ⟨principalLevelOpenSubgroup E m level, isCompact_principalLevelOpenSubgroup E m level,
    hsub, hbase, isIwahoriContraction_opposite_blockScalar B a hbase⟩

end Block

end Langlands.Jacquet

namespace Langlands.NormalizedIntertwining.Unnormalized

open GeneralLinear Geometric Aubert.General Jacquet
open Langlands.GeneralLinear

universe uF

section Bases

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance iwahoriFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance iwahoriFieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance iwahoriFieldLocal : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance iwahoriFieldTopologicalRing : IsTopologicalRing F.Carrier :=
  isTopologicalRing F.canonicalTopologicalData

variable {m : ℕ} (B : BlockShape (m + 1)) (σ : Equiv.Perm (Fin B.length))

/-- The block scalar `diag(ϖ^{L - b(x)})`, with strictly increasing valuations along the
blocks of any block shape `C` of length `L`. -/
def contractingScalar (C : BlockShape (m + 1)) : Fin C.length → F.Carrierˣ :=
  fun i => uniformizerUnit F ^ (C.length - i.val)

theorem strictMono_valuation_contractingScalar (C : BlockShape (m + 1)) :
    StrictMono fun i => ValuativeRel.valuation F.Carrier (contractingScalar F C i : F.Carrier) := by
  intro i j hij
  have hij' : i.val < j.val := hij
  have hj : j.val < C.length := j.isLt
  have hϖ : ValuativeRel.valuation F.Carrier ((uniformizerUnit F : F.Carrierˣ) : F.Carrier) < 1 :=
    (PositiveSpherical.isUniformizingElement_of_ord_eq_one (ord_uniformizerUnit F)).1
  simp only [contractingScalar, Units.val_pow_eq_pow_val, map_pow]
  exact pow_lt_pow_right_of_lt_one₀ ((ValuativeRel.valuation F.Carrier).pos_iff.mpr
    (Units.ne_zero _)) hϖ (by omega)

/-- The source radical has an opposite Iwahori contraction basis. -/
theorem sourceRadical_hasOppositeIwahoriContractionBasis :
    HasOppositeIwahoriContractionBasis (B.unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
      (B.oppositeUnipotentSubgroup F.Carrier) (B.blockScalar F.Carrier (contractingScalar F B)) :=
  hasOppositeIwahoriContractionBasis_blockScalar B _ (strictMono_valuation_contractingScalar F B)

/-- Conjugation `x ↦ w_σ⁻¹ x w_σ` as a topological group automorphism. -/
def weylConj : GeneralLinear (m + 1) F.Carrier ≃ₜ* GeneralLinear (m + 1) F.Carrier where
  toMulEquiv := MulAut.conj (weylRepresentative (F := F) B σ)⁻¹
  continuous_toFun := by
    change Continuous fun x : GeneralLinear (m + 1) F.Carrier =>
      (weylRepresentative (F := F) B σ)⁻¹ * x * (weylRepresentative (F := F) B σ)⁻¹⁻¹
    exact (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := by
    change Continuous fun x : GeneralLinear (m + 1) F.Carrier =>
      (weylRepresentative (F := F) B σ)⁻¹⁻¹ * x * (weylRepresentative (F := F) B σ)⁻¹
    exact (continuous_const.mul continuous_id).mul continuous_const

theorem weylConj_symm_apply (x : GeneralLinear (m + 1) F.Carrier) :
    (weylConj F B σ).symm x =
      weylRepresentative (F := F) B σ * x * (weylRepresentative (F := F) B σ)⁻¹ := by
  change (weylRepresentative (F := F) B σ)⁻¹⁻¹ * x * (weylRepresentative (F := F) B σ)⁻¹ = _
  rw [inv_inv]

theorem targetRadical_eq_comap :
    targetRadical F B σ = ((permutedShape B σ).unipotentSubgroup F.Carrier).comap
      (weylConj F B σ).symm.toMonoidHom := by
  ext x
  rw [targetRadical_eq, mem_conjugateSubgroup, inv_inv, Subgroup.mem_comap]
  change _ ↔ (weylConj F B σ).symm x ∈ _
  rw [weylConj_symm_apply]

theorem leviSubgroup_eq_comap :
    B.leviSubgroup F.Carrier = ((permutedShape B σ).leviSubgroup F.Carrier).comap
      (weylConj F B σ).symm.toMonoidHom := by
  ext x
  rw [mem_leviSubgroup_iff_conj F B σ, Subgroup.mem_comap]
  change _ ↔ (weylConj F B σ).symm x ∈ _
  rw [weylConj_symm_apply]

/-- The target radical `w_σ⁻¹ U_{σB} w_σ` has an opposite Iwahori contraction basis. -/
theorem targetRadical_hasOppositeIwahoriContractionBasis :
    HasOppositeIwahoriContractionBasis (targetRadical F B σ) (B.leviSubgroup F.Carrier)
      (((permutedShape B σ).oppositeUnipotentSubgroup F.Carrier).comap
        (weylConj F B σ).symm.toMonoidHom)
      (weylConj F B σ ((permutedShape B σ).blockScalar F.Carrier
        (contractingScalar F (permutedShape B σ)))) := by
  rw [targetRadical_eq_comap, leviSubgroup_eq_comap F B σ]
  exact (sourceRadical_hasOppositeIwahoriContractionBasis F (permutedShape B σ)).transport
    (weylConj F B σ)

end Bases

end Langlands.NormalizedIntertwining.Unnormalized
