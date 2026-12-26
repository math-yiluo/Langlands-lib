import Langlands.Stabilization.Descent.TamagawaIntersection
import Langlands.Stabilization.Descent.TamagawaTwistProof
import Mathlib.Topology.LocalAtTarget
import Mathlib.Analysis.Convex.PathConnected

/-! # Computing the intersection by periods -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.Descent

open TwistedElliptic Tamagawa

namespace Tamagawa

section Periods

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [AddCommGroup S] [TopologicalSpace S] [IsTopologicalAddGroup S]

private theorem neutral_exp (p : U →+ S) (δ : U →L[ℝ] U) (H : AddSubgroup S)
    (hp : Continuous p) (ho : IsOpenMap p) [DiscreteTopology p.ker]
    (hzero : ∀ x, δ x = 0 → p x ∈ H) (hper : ∀ x, p x ∈ H → δ x ∈ p.ker) :
    neutralIn H = δ.toLinearMap.toAddMonoidHom.ker.map p := by
  let e : δ.ker →+ H := (p.comp δ.ker.subtype.toAddMonoidHom).codRestrict H
    (fun x => hzero x x.property)
  have he : Continuous e := (hp.comp continuous_subtype_val).subtype_mk _
  let f : (p ⁻¹' (H : Set S)) → p.ker := fun x => ⟨δ x.val, hper _ x.property⟩
  have hf : Continuous f := (δ.continuous.comp continuous_subtype_val).subtype_mk _
  have him : (e.range : Set H) =
      (H : Set S).restrictPreimage p '' (f ⁻¹' {0}) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨x.val, hzero _ x.property⟩, Subtype.ext x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x.val, congrArg Subtype.val (show f x = 0 from hx)⟩, rfl⟩
  have hopen : IsOpen (e.range : Set H) := him.symm ▸
    ho.restrictPreimage _ _ ((isOpen_discrete _).preimage hf)
  have hc : IsClopen (e.range : Set H) := ⟨e.range.isClosed_of_isOpen hopen, hopen⟩
  have hr : e.range = AddSubgroup.connectedComponentOfZero H := by
    apply SetLike.coe_injective
    exact Set.Subset.antisymm ((isPreconnected_range he).subset_connectedComponent ⟨0, map_zero e⟩)
      (hc.connectedComponent_subset (zero_mem _))
  unfold neutralIn
  rw [← hr, AddMonoidHom.map_range]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

omit [NormedSpace ℝ U] in
private theorem component_index (p : U →+ S) (δ : U →+ U) (H : AddSubgroup S)
    (hs : Function.Surjective p) (he : neutralIn H = δ.ker.map p) :
    Nat.card (H ⧸ AddSubgroup.connectedComponentOfZero H) =
      (p.ker.map δ).relIndex ((H.comap p).map δ) := by
  have hle : δ.ker ≤ H.comap p := by
    intro x hx
    have h : p x ∈ neutralIn H := he.symm ▸ AddSubgroup.mem_map_of_mem p hx
    obtain ⟨y, _, hy⟩ := h
    exact (show p x ∈ H from hy ▸ y.property)
  calc
    _ = (neutralIn H).relIndex H := by
      have h := AddSubgroup.relIndex_map_map_of_injective (AddSubgroup.connectedComponentOfZero H)
        ⊤ (f := H.subtype) Subtype.val_injective
      rw [← H.subtype.range_eq_map, H.range_subtype, AddSubgroup.relIndex_top_right] at h
      exact h.symm
    _ = (δ.ker.map p).relIndex ((H.comap p).map p) := by
      rw [he, AddSubgroup.map_comap_eq_self_of_surjective hs]
    _ = _ := by
      rw [AddSubgroup.relIndex_map_map, AddSubgroup.relIndex_map_map,
        sup_eq_left.mpr (p.ker_le_comap H), sup_eq_left.mpr hle, sup_comm δ.ker]

end Periods

namespace TwistExponential

universe u v w

variable {F : Type u} [Field F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} {R : TorusResolution i} {θ : ambientX R ≃+ ambientX R}
  {U V : Type v} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S T : Type w} [AddCommGroup S] [TopologicalSpace S]
  [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
  (D : TwistExponential R θ U V S T)

private theorem mem_neutral (y : V) :
    D.q y ∈ neutralIn D.E.ker ↔ D.ε y ∈ D.q.ker.map D.ε.toLinearMap.toAddMonoidHom := by
  let _ := D.discreteQ
  have he := neutral_exp D.q D.ε D.E.ker D.continuousQ D.openQ
    (fun x hx => by rw [AddMonoidHom.mem_ker, ← D.actQ, hx, map_zero])
    (fun x hx => by rw [AddMonoidHom.mem_ker, D.actQ]; exact hx)
  rw [he]
  constructor
  · rintro ⟨z, hz, hzy⟩
    change D.ε z = 0 at hz
    refine ⟨y - z, by change D.q (y - z) = 0; rw [map_sub, hzy, sub_self], ?_⟩
    change D.ε (y - z) = _
    rw [map_sub, hz, sub_zero]
  · rintro ⟨z, hz, hzy⟩
    change D.ε z = D.ε y at hzy
    change D.q z = 0 at hz
    refine ⟨y - z, ?_, by rw [map_sub, hz, sub_zero]⟩
    change D.ε (y - z) = 0
    rw [map_sub, hzy, sub_self]

omit [IsTopologicalAddGroup T] in
private theorem in_kernel (a : ambientX R) :
    a ∈ (fullRestriction R).ker ↔ D.L (D.u a) ∈ D.q.ker.map D.ε.toLinearMap.toAddMonoidHom := by
  rw [D.imageQ, D.lattice, AddSubgroup.mem_map_iff_mem D.injV]
  change (restrictFixed (dualRestriction R) a.toMul) = 1 ↔ _
  rw [← Subtype.val_inj]
  exact QuotientGroup.eq_one_iff (N := (torusCharacters R).g.range) a.toMul.val

private theorem logarithms (x : U) :
    D.p x ∈ (neutralIn D.E.ker).comap D.σ ↔ D.δ x ∈ (fullRestriction R).ker.map D.u := by
  rw [AddSubgroup.mem_comap, ← D.square, D.mem_neutral, D.equivariant]
  constructor
  · intro hx
    have hper : D.δ x ∈ D.u.range := by
      rw [D.periodsP, AddMonoidHom.mem_ker]
      apply D.embedding.injective
      rw [map_zero, ← D.square]
      rw [D.imageQ] at hx
      exact (show D.L (D.δ x) ∈ D.q.ker by
        rw [← D.periodsQ]
        exact AddSubgroup.map_le_range _ _ hx)
    obtain ⟨a, ha⟩ := hper
    exact ⟨a, (D.in_kernel a).mpr (ha.symm ▸ hx), ha⟩
  · rintro ⟨a, ha, he⟩
    rw [← he]
    exact (D.in_kernel a).mp ha

omit [IsTopologicalAddGroup T] in
include D in
private theorem invariant (a : ambientX R) : fullRestriction R (θ a) = fullRestriction R a := by
  have hm : θ a - θ.symm (θ a) ∈ (fullRestriction R).ker := by
    rw [D.in_kernel, ← D.actP, ← D.equivariant]
    refine ⟨D.L (D.u (θ a)), ?_, rfl⟩
    change D.q (D.L (D.u (θ a))) = 0
    rw [D.square]
    have hp : D.u (θ a) ∈ D.p.ker := by rw [← D.periodsP]; exact ⟨_, rfl⟩
    rw [AddMonoidHom.mem_ker.mp hp, map_zero]
  rwa [AddMonoidHom.mem_ker, θ.symm_apply_apply, map_sub, sub_eq_zero] at hm

end TwistExponential

private theorem period_count {A U S : Type*} [AddCommGroup A] [NormedAddCommGroup U]
    [NormedSpace ℝ U] [AddCommGroup S] [TopologicalSpace S] [IsTopologicalAddGroup S]
    (p : U →+ S) (δ : U →L[ℝ] U) (H : AddSubgroup S)
    (hp : Continuous p) (ho : IsOpenMap p) (hs : Function.Surjective p) [DiscreteTopology p.ker]
    (u : A →+ U) (hu : Function.Injective u) (hker : u.range = p.ker)
    (d : A →+ A) (hact : ∀ a, δ (u a) = u (d a)) (K : AddSubgroup A)
    (hlog : ∀ x, p x ∈ H ↔ δ x ∈ K.map u) (hk : 0 < d.range.relIndex K) :
    Nat.card (H ⧸ AddSubgroup.connectedComponentOfZero H) = d.range.relIndex K := by
  let g := δ.toLinearMap.toAddMonoidHom
  have he : neutralIn H = g.ker.map p := by
    apply neutral_exp p δ H hp ho
    · intro x hx
      rw [hlog, hx]
      exact zero_mem _
    · intro x hx
      rw [← hker]
      exact AddSubgroup.map_le_range _ _ ((hlog x).mp hx)
  have hper : p.ker.map g = d.range.map u := by
    have hgu : g.comp u = u.comp d := AddMonoidHom.ext hact
    rw [← hker, AddMonoidHom.map_range, hgu, AddMonoidHom.range_comp]
  have hfull : (H.comap p).map g = K.map u := by
    have hpre : H.comap p = (K.map u).comap g := by ext x; exact hlog x
    rw [hpre]
    apply AddSubgroup.map_comap_eq_self
    rintro _ ⟨a, ha, rfl⟩
    let n := d.range.relIndex K
    obtain ⟨b, hb⟩ := d.range.nsmul_relIndex_mem (K := K) (g := a) ha
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    refine ⟨(n : ℝ)⁻¹ • u b, ?_⟩
    change δ ((n : ℝ)⁻¹ • u b) = u a
    rw [map_smul, hact, hb, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hn]
  rw [component_index p g H hs he, hper, hfull, AddSubgroup.relIndex_map_map_of_injective _ _ hu]

end Tamagawa

/-- The component group of the intersection supplies the divisor of the split determinant. -/
theorem tamagawaIntersection : TamagawaIntersectionStatement := by
  intro F _ _ I G _ _ i R _ _ θ hinj U V _ _ _ _ S T _ _ _ _ _ _ D
  let d := AddMonoidHom.id (ambientX R) - θ.symm.toAddMonoidHom
  let K := (fullRestriction R).ker
  let Z := (neutralIn D.E.ker).comap D.σ
  obtain ⟨_, hdet, hmul, hp, hrel⟩ := tamagawaTwist (ambientX R) (stableX R) θ
    (fullRestriction R) D.invariant hinj
  have hk : 0 < d.range.relIndex K := by
    rw [hdet, hmul, Nat.cast_mul] at hp
    exact Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp (right_ne_zero_of_mul hp.ne'))
  let _ := D.discreteP
  have he := period_count D.p D.δ Z D.continuousP D.openP D.ontoP D.u D.injU D.periodsP
    d D.actP K D.logarithms hk
  refine ⟨he, he.symm ▸ hk, ?_⟩
  change ((thetaRestriction R θ).range.relIndex (fullRestriction R).range : ℝ) =
    splitDet θ / (Nat.card (Z ⧸ AddSubgroup.connectedComponentOfZero Z) : ℝ)
  rw [he]
  exact hrel

end Langlands.Stabilization.Descent
