import Langlands.Covering.KazhdanPatterson.ContinuousUnipotentSplittings
import Langlands.Group.GL.ParabolicQuotient
import Langlands.Representation.Induction.ClosedSemidirect

/-! # The covered parabolic and its split radical -/

namespace Langlands.ClosedSemidirect.Triple

universe uG uE

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {E : Type uE} [Group E] [TopologicalSpace E]
  (T : Triple G) (q : E →* G) (s : T.U →* E) (hs : ∀ u, q (s u) = u.val)

/-- The lifted radical projects isomorphically onto the original radical. -/
noncomputable def radicalLiftEquiv : T.U ≃* s.range :=
  s.ofInjective (fun u v h => Subtype.ext ((hs u).symm.trans ((congrArg q h).trans (hs v))))

/-- The radical section and projection identify the subspace topologies. -/
noncomputable def radicalLiftContinuousEquiv (hq : Continuous q) (hscont : Continuous s) :
    T.U ≃ₜ* s.range where
  toMulEquiv := T.radicalLiftEquiv q s hs
  continuous_toFun := hscont.subtype_mk _
  continuous_invFun := by
    let p (x : s.range) : T.U := ⟨q x.val, by
      obtain ⟨u, hu⟩ := x.property
      rw [← hu, hs]
      exact u.property⟩
    have hp : Continuous p := (hq.comp continuous_subtype_val).subtype_mk _
    apply hp.congr
    intro x
    apply Subtype.ext
    exact ((hs ((T.radicalLiftEquiv q s hs).symm x)).symm.trans
      (congrArg q (congrArg Subtype.val ((T.radicalLiftEquiv q s hs).apply_symm_apply x)))).symm

include hs in
/-- The radical section has closed image in a Hausdorff total group. -/
theorem isClosed_radicalLift [T2Space E] (hq : Continuous q) (hscont : Continuous s) :
    IsClosed (s.range : Set E) := by
  let qU : T.U.comap q → T.U := fun x => ⟨q x.val, x.property⟩
  have hqU : Continuous qU := (hq.comp continuous_subtype_val).subtype_mk _
  have hclosed : IsClosed ((T.U.comap q : Subgroup E) : Set E) := T.closed_U.preimage hq
  have himage : (s.range : Set E) =
      Subtype.val '' {x : T.U.comap q | s (qU x) = x.val} := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      have hu : s u ∈ T.U.comap q := by change q (s u) ∈ T.U; rw [hs]; exact u.property
      refine ⟨⟨s u, hu⟩, ?_, rfl⟩
      change s (qU ⟨s u, hu⟩) = s u
      rw [show qU ⟨s u, hu⟩ = u from Subtype.ext (hs u)]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨qU y, hy⟩
  rw [himage]
  exact hclosed.isClosedMap_subtype_val _ (isClosed_eq (hscont.comp hqU) continuous_subtype_val)

variable (e : ℕ) (hpow : Function.Surjective (fun u : T.U => u ^ e))
  (hc : q.ker ≤ Subgroup.center E) (hk : ∀ z ∈ q.ker, z ^ e = 1)

include hs hpow hc hk in
omit [TopologicalSpace E] in
/-- Conjugation by a lifted Levi element is compatible with the radical section. -/
theorem conjugate_radicalLift (m : T.M.comap q) (u : T.U) :
    m.val * s u * m.val⁻¹ = s (T.conjugate ⟨q m.val, m.property⟩ u) := by
  obtain ⟨v, rfl⟩ := hpow u
  let m₀ : T.M := ⟨q m.val, m.property⟩
  have hconj : T.conjugate m₀ (v ^ e) = (T.conjugate m₀ v) ^ e := by
    apply Subtype.ext
    exact conj_pow.symm
  rw [map_pow, hconj, map_pow, ← conj_pow]
  apply pow_eq_of_map_eq_of_central_kernel e q hc hk
  rw [map_mul, map_mul, map_inv, hs, hs]
  rfl

/-- The closed Levi decomposition upstairs, with the radical embedded by its section. -/
noncomputable def centralLift [T2Space E] (hq : Continuous q) (hscont : Continuous s) : Triple E where
  M := T.M.comap q
  U := s.range
  P := T.P.comap q
  closed_M := T.closed_M.preimage hq
  closed_U := T.isClosed_radicalLift q s hs hq hscont
  closed_P := T.closed_P.preimage hq
  normalizes := Subgroup.le_normalizer_iff.mpr (by
    rintro m hm _ ⟨u, rfl⟩
    exact ⟨T.conjugate ⟨q m, hm⟩ u, (T.conjugate_radicalLift q s hs e hpow hc hk ⟨m, hm⟩ u).symm⟩)
  intersection := by
    apply le_antisymm _ bot_le
    rintro _ ⟨hm, u, rfl⟩
    have hu : u.val ∈ T.M ⊓ T.U := ⟨(hs u) ▸ hm, u.property⟩
    rw [T.intersection] at hu
    rw [show u = 1 from Subtype.ext hu, map_one]
    exact Subgroup.one_mem _
  product_eq := by
    ext x
    constructor
    · intro hx
      change q x ∈ (T.P : Set G) at hx
      rw [T.product_eq] at hx
      obtain ⟨m, hm, u, hu, hmu⟩ := hx
      let u₀ : T.U := ⟨u, hu⟩
      refine ⟨x * (s u₀)⁻¹, ?_, s u₀, ⟨u₀, rfl⟩, inv_mul_cancel_right _ _⟩
      change q (x * (s u₀)⁻¹) ∈ T.M
      rw [map_mul, map_inv, hs, ← hmu, show u₀.val = u from rfl, mul_inv_cancel_right]
      exact hm
    · rintro ⟨m, hm, _, ⟨u, rfl⟩, rfl⟩
      change q (m * s u) ∈ T.P
      rw [map_mul, hs]
      exact T.P.mul_mem (T.M_le_P hm) (T.U_le_P u.property)

end Langlands.ClosedSemidirect.Triple

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open ClosedSemidirect (Triple)

universe uF uE

variable {F : Type uF} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
  {r : ℕ} (B : BlockShape r)

/-- The actual block subgroups of the linear group form a closed Levi decomposition. -/
def blockParabolicTriple : Triple (GeneralLinear r F) where
  M := B.leviSubgroup F
  U := B.unipotentSubgroup F
  P := B.parabolic F
  closed_M := B.isClosed_leviSubgroup F
  closed_U := B.isClosed_unipotentSubgroup F
  closed_P := B.isClosed_parabolic F
  normalizes := B.leviSubgroup_le_normalizer_unipotentSubgroup F
  intersection := B.leviSubgroup_inf_unipotentSubgroup F
  product_eq := B.parabolic_eq_levi_mul_unipotent F

variable {E : Type uE} [Group E] {q : E →* GeneralLinear r F}
  (D : LocalSplitData q) (e : ℕ) (he : (e : F) ≠ 0) (hq : Function.Surjective q)
  (hc : q.ker ≤ Subgroup.center E) (hk : ∀ z ∈ q.ker, z ^ e = 1)

/-- The actual lifted standard parabolic for the topology defined by an open splitting. -/
noncomputable def blockCoverParabolicTriple : @Triple E _ D.topology := by
  letI : TopologicalSpace E := D.topology
  letI : T2Space E := D.t2Space
  let s := (blockUnipotentSplitting B e he q hq hc hk).default
  exact (blockParabolicTriple B).centralLift q s.val s.property e
    (B.unipotentSubgroupPowerEquiv e he).surjective hc hk D.continuous_projection
      (continuous_blockUnipotentSplitting e he D hq hc hk B)

end Langlands.KazhdanPatterson
