import Langlands.Group.LeftQuotient
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Covering.Quotient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

/-! # Lattice orbits on a homogeneous space with compact stabilizer -/

noncomputable section

open Topology

set_option autoImplicit false

namespace Langlands.QuotientIntegration

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  (Δ H : Subgroup G) [DiscreteTopology Δ] [IsMulTorsionFree Δ]

/-- A torsion-free discrete subgroup acts freely on a homogeneous space with compact stabilizer. -/
theorem isCancelSMul_of_compact_stabilizer [CompactSpace H] : IsCancelSMul Δ (G ⧸ H) := by
  have hfix (δ : Δ) (y : G ⧸ H) (hy : δ • y = y) : δ = 1 := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    have he : x⁻¹ * δ.val * x ∈ H := by
      have h := QuotientGroup.eq.mp hy.symm
      simpa only [Subgroup.smul_def, smul_eq_mul, mul_assoc] using h
    let B := Set.range fun k : H => x * k.val * x⁻¹
    have hB : IsCompact B :=
      isCompact_range ((continuous_const.mul continuous_subtype_val).mul_const _)
    have hEmb : IsClosedEmbedding (Subtype.val : Δ → G) :=
      IsClosedEmbedding.subtypeVal (Subgroup.isClosed_of_discreteTopology (U := Δ))
    have hfin := (hEmb.isCompact_preimage hB).finite_of_discrete
    apply (isOfFinOrder_iff_eq_one δ).mp
    apply finite_powers.mp (hfin.subset ?_)
    intro u hu
    obtain ⟨m, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hu
    let c := MulAut.conj x⁻¹
    have hc : c δ.val ∈ H := by simpa [c, MulAut.conj_apply] using he
    refine ⟨⟨(c δ.val) ^ m, H.pow_mem hc m⟩, ?_⟩
    change x * (c δ.val) ^ m * x⁻¹ = δ.val ^ m
    rw [← map_pow]
    simp [c, mul_assoc]
  refine ⟨fun δ ε y hy => ?_⟩
  have he : (ε⁻¹ * δ) • y = y := by rw [mul_smul, hy, inv_smul_smul]
  exact inv_mul_eq_one.mp (hfix (ε⁻¹ * δ) y he) |>.symm

/-- A covering of the orbit quotient has the actual free transitive action on each fiber. -/
theorem isQuotientCoveringMap_of_compact_stabilizer [CompactSpace H]
    (h : IsCoveringMap (Quotient.mk'' : G ⧸ H → Quotient (MulAction.orbitRel Δ (G ⧸ H)))) :
    IsQuotientCoveringMap (Quotient.mk'' : G ⧸ H → Quotient (MulAction.orbitRel Δ (G ⧸ H))) Δ :=
  (isQuotientCoveringMap_iff_isCoveringMap_and _ _).mpr
    ⟨h, Quotient.mk''_surjective, inferInstance, isCancelSMul_of_compact_stabilizer Δ H,
      fun {_ _} => Quotient.eq''.trans MulAction.orbitRel_apply⟩

omit [IsTopologicalGroup G] [T2Space G] [DiscreteTopology Δ] [IsMulTorsionFree Δ] in
/-- The orbit quotient is compact if the left lattice quotient of the group is compact. -/
theorem compactSpace_homogeneousOrbit [CompactSpace (LeftQuotient Δ)] :
    CompactSpace (Quotient (MulAction.orbitRel Δ (G ⧸ H))) := by
  let π : G → Quotient (MulAction.orbitRel Δ (G ⧸ H)) := Quotient.mk'' ∘ QuotientGroup.mk
  let f := descend Δ π (fun δ x => by
    change Quotient.mk'' (δ • (QuotientGroup.mk x : G ⧸ H)) = Quotient.mk'' (QuotientGroup.mk x)
    exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨δ, rfl⟩))
  have hf : Continuous f := by
    apply Continuous.quotient_lift
    exact continuous_quotient_mk'.comp QuotientGroup.continuous_mk
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨y, rfl⟩ := Quotient.mk''_surjective q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨leftQuotientMap Δ x, rfl⟩
  exact hsurj.compactSpace hf

omit [IsMulTorsionFree Δ] in
/-- The orbit quotient by the discrete subgroup is Hausdorff. The relation in `G × G`
is closed by projecting away the compact right stabilizer. -/
theorem t2Space_homogeneousOrbit [CompactSpace H] :
    T2Space (Quotient (MulAction.orbitRel Δ (G ⧸ H))) := by
  let Q := Quotient (MulAction.orbitRel Δ (G ⧸ H))
  let π : G → Q := Quotient.mk'' ∘ QuotientGroup.mk
  have hπ : IsOpenQuotientMap π :=
    MulAction.isOpenQuotientMap_quotientMk.comp QuotientGroup.isOpenQuotientMap_mk
  rw [t2_iff_isClosed_diagonal, ← (hπ.prodMap hπ).isQuotientMap.isClosed_preimage]
  let r : (G × G) × H → G := fun z => z.1.1 * z.2.val⁻¹ * z.1.2⁻¹
  have hr : Continuous r := by dsimp [r]; fun_prop
  have hclosed : IsClosed (Prod.fst '' (r ⁻¹' (Δ : Set G))) :=
    isClosedMap_fst_of_compactSpace _ (Subgroup.isClosed_of_discreteTopology.preimage hr)
  convert hclosed using 1
  ext ⟨x, y⟩
  change π x = π y ↔ ∃ z : (G × G) × H, r z ∈ Δ ∧ z.1 = (x, y)
  constructor
  · intro h
    obtain ⟨δ, hδ⟩ := MulAction.orbitRel_apply.mp (Quotient.eq''.mp h)
    change (QuotientGroup.mk (δ.val * y) : G ⧸ H) = QuotientGroup.mk x at hδ
    let k : H := ⟨(δ.val * y)⁻¹ * x, QuotientGroup.eq.mp hδ⟩
    refine ⟨((x, y), k), ?_, rfl⟩
    have he : r ((x, y), k) = δ.val := by dsimp [r, k]; group
    rw [he]
    exact δ.property
  · rintro ⟨⟨⟨x', y'⟩, k⟩, hk, hxy⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hxy
    change x' = x at h1
    change y' = y at h2
    subst h1 h2
    let δ : Δ := ⟨r ((x', y'), k), hk⟩
    apply Quotient.sound
    refine MulAction.orbitRel_apply.mpr ⟨δ, QuotientGroup.eq.mpr ?_⟩
    change (δ.val * y')⁻¹ * x' ∈ H
    have he : (δ.val * y')⁻¹ * x' = k.val := by dsimp [δ, r]; group
    rw [he]
    exact k.property

end Langlands.QuotientIntegration
