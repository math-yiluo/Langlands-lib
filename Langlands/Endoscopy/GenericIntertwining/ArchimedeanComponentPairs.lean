import Langlands.Representation.RealReductive.Levi
import Langlands.Representation.RealReductive.InductionExtension
import Langlands.Representation.RealReductive.CentralizerRealReductiveProof

/-! # Parabolic pairs on an open subgroup with the same matrix realization -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {S : RealReductiveGroup A H} {R : RealReductiveGroup A G}

/-- Compare the join defining `inductionSubgroup` with the preimage of the ambient
contraction parabolic used to extend smooth sections. -/
theorem induction_eq_inducing (P : ParabolicPair R) : P.inductionSubgroup = P.inducingSubgroup := by
  refine le_antisymm (sup_le P.leviSubgroup_le_inducingSubgroup
    P.nilradicalSubgroup_le_inducingSubgroup) ?_
  intro x hx
  obtain ⟨z, hz, n, hn, rfl⟩ := P.exists_eq_mul_of_mem_inducingSubgroup hx
  exact P.inductionSubgroup.mul_mem (P.leviSubgroup_le_inductionSubgroup hz)
    (P.nilradicalSubgroup_le_inductionSubgroup hn)

/-- An open subgroup with the inherited realization and positive involution. -/
structure OpenRealization (S : RealReductiveGroup A H) (R : RealReductiveGroup A G) where
  inc : H →* G
  embedding : Topology.IsOpenEmbedding inc
  units : ∀ x, R.toUnits (inc x) = S.toUnits x
  dagger : S.dagger = R.dagger

namespace OpenRealization

variable (i : OpenRealization S R)

theorem exp_mem_range (X : R.lieAlgebra) : R.exp X ∈ i.inc.range := by
  let γ : ℝ → G := fun t => R.exp (t • X)
  have hc : Continuous γ := R.continuous_exp.comp (continuous_id.smul continuous_const)
  have ho : IsOpen (i.inc.range : Set G) := i.embedding.isOpen_range
  have h : IsClopen (γ ⁻¹' (i.inc.range : Set G)) :=
    ⟨(Subgroup.isClosed_of_isOpen _ ho).preimage hc, ho.preimage hc⟩
  have h0 : (0 : ℝ) ∈ γ ⁻¹' (i.inc.range : Set G) := by
    change R.exp ((0 : ℝ) • X) ∈ i.inc.range
    rw [zero_smul, R.exp_zero]
    exact i.inc.range.one_mem
  have h1 : (1 : ℝ) ∈ γ ⁻¹' (i.inc.range : Set G) := by rw [h.eq_univ ⟨0,h0⟩]; trivial
  change R.exp ((1 : ℝ) • X) ∈ i.inc.range at h1
  rwa [one_smul] at h1

include i in
theorem lie_eq : S.lieAlgebra = R.lieAlgebra := by
  ext X
  constructor
  · intro hx
    apply R.mem_lieAlgebra.mpr
    intro t
    obtain ⟨x, he⟩ := S.mem_lieAlgebra.mp hx t
    exact ⟨i.inc x, by rw [i.units, he]⟩
  · intro hx
    apply S.mem_lieAlgebra.mpr
    intro t
    obtain ⟨x, he⟩ := i.exp_mem_range (t • (⟨X, hx⟩ : R.lieAlgebra))
    refine ⟨x, ?_⟩
    rw [← i.units, he, R.coe_toUnits_exp]
    rfl

/-- The common Lie algebra in the two realizations. -/
def lieEquiv : S.lieAlgebra ≃ₗ[ℝ] R.lieAlgebra :=
  LinearEquiv.ofEq _ _ (congrArg LieSubalgebra.toSubmodule i.lie_eq)

theorem inc_exp (X : S.lieAlgebra) : i.inc (S.exp X) = R.exp (i.lieEquiv X) := by
  apply R.toUnits_injective
  rw [i.units, S.toUnits_exp, R.toUnits_exp]
  rfl

theorem ad_inc (x : H) : R.ad (i.inc x) = S.ad x := by
  ext X
  rw [R.ad_apply, S.ad_apply, i.units]

theorem mem_compact (x : H) : i.inc x ∈ R.maximalCompact ↔ x ∈ S.maximalCompact := by
  rw [R.mem_maximalCompact_iff_dagger_mul_self, S.mem_maximalCompact_iff_dagger_mul_self,
    i.dagger, i.units]

/-- Regard a pair on the open subgroup as a pair on the whole group. -/
abbrev ambient (P : ParabolicPair S) : ParabolicPair R where
  splitPart := P.splitPart
  splitPart_le := by rw [← i.lie_eq]; exact P.splitPart_le
  dagger_eq := by rw [← i.dagger]; exact P.dagger_eq
  commute := P.commute
  mem_splitPart := by rw [← i.lie_eq, ← i.dagger]; exact P.mem_splitPart
  regular := P.regular
  regular_mem := P.regular_mem
  regular_spec := by rw [← i.lie_eq]; exact P.regular_spec

/-- Restrict a pair, retaining its split part and chosen chamber element. -/
def restrict (Q : ParabolicPair R) : ParabolicPair S where
  splitPart := Q.splitPart
  splitPart_le := by rw [i.lie_eq]; exact Q.splitPart_le
  dagger_eq := by rw [i.dagger]; exact Q.dagger_eq
  commute := Q.commute
  mem_splitPart := by rw [i.lie_eq, i.dagger]; exact Q.mem_splitPart
  regular := Q.regular
  regular_mem := Q.regular_mem
  regular_spec := by rw [i.lie_eq]; exact Q.regular_spec

/-- The two operations are inverse on the pairs themselves. -/
def pairEquiv : ParabolicPair S ≃ ParabolicPair R where
  toFun := i.ambient
  invFun := i.restrict
  left_inv _ := rfl
  right_inv _ := rfl

variable (P : ParabolicPair S)

theorem rootSpace_eq : (i.ambient P).rootSpace = P.rootSpace := by
  funext α
  unfold ParabolicPair.rootSpace
  rw [i.lie_eq]

theorem positiveRoots_eq : (i.ambient P).positiveRoots = P.positiveRoots := by
  ext α
  change (α ≠ 0 ∧ (i.ambient P).rootSpace α ≠ ⊥) ∧ 0 < α P.regularElement ↔ _
  rw [i.rootSpace_eq]
  rfl

theorem rho_eq : (i.ambient P).rho = P.rho := by
  unfold ParabolicPair.rho
  rw [i.positiveRoots_eq, i.rootSpace_eq]

theorem nilradical_eq : (i.ambient P).nilradical = P.nilradical := by
  unfold ParabolicPair.nilradical
  rw [i.positiveRoots_eq, i.rootSpace_eq]

theorem mem_parabolic (x : H) : i.inc x ∈ (i.ambient P).parabolicSubgroup ↔
    x ∈ P.parabolicSubgroup := by
  rw [ParabolicPair.mem_parabolicSubgroup, ParabolicPair.mem_parabolicSubgroup, i.ad_inc]
  unfold ParabolicPair.parabolicSubalgebra
  rw [i.rootSpace_eq, i.nilradical_eq]

theorem mem_levi (x : H) : i.inc x ∈ (i.ambient P).leviSubgroup ↔ x ∈ P.leviSubgroup := by
  rw [ParabolicPair.mem_leviSubgroup, ParabolicPair.mem_leviSubgroup, i.ad_inc]

theorem inc_coverA (X : P.splitPart) :
    i.inc (P.coverA (MonoidHom.id H) X) = (i.ambient P).coverA (MonoidHom.id G) X := by
  rw [P.coverA_id, ParabolicPair.coverA_id, i.inc_exp]
  rfl

theorem map_nilradical : P.nilradicalSubgroup.map i.inc = (i.ambient P).nilradicalSubgroup := by
  unfold ParabolicPair.nilradicalSubgroup
  rw [MonoidHom.map_closure, i.nilradical_eq]
  congr 1
  ext g
  constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨i.lieEquiv X, hX, (i.inc_exp X).symm⟩
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨Y, rfl⟩ := i.lieEquiv.surjective X
    exact ⟨_, ⟨Y, hX, rfl⟩, i.inc_exp Y⟩

theorem mem_nilradical (x : H) :
    i.inc x ∈ (i.ambient P).nilradicalSubgroup ↔ x ∈ P.nilradicalSubgroup := by
  rw [← i.map_nilradical]
  constructor
  · rintro ⟨y, hy, he⟩
    exact i.embedding.injective he ▸ hy
  · exact fun h => ⟨x, h, rfl⟩

/-- Inclusion on the centralizers of the split component. -/
def levi : P.leviSubgroup →* (i.ambient P).leviSubgroup :=
  (i.inc.comp P.leviSubgroup.subtype).codRestrict _ (fun z => (i.mem_levi P z).mpr z.2)

theorem inc_zeroLevi {m : H} (hm : m ∈ P.zeroLeviSubgroup) :
    i.inc m ∈ (i.ambient P).zeroLeviSubgroup := by
  refine ⟨(i.mem_levi P m).mpr hm.1, fun χ hχ => ?_⟩
  exact hm.2 (χ.comp (i.levi P))
    (hχ.comp ((i.embedding.continuous.comp continuous_subtype_val).subtype_mk _))

theorem splitCoord_levi (z : P.leviSubgroup) :
    (i.ambient P).splitCoord (i.levi P z) = P.splitCoord z := by
  let m := P.zeroLeviPart z
  have hm := i.inc_zeroLevi P m.property
  let u : (i.ambient P).leviSubgroup := ⟨i.inc m, hm.1⟩
  have he : i.levi P z = u * (i.ambient P).splitPartExp (P.splitCoord z) := by
    apply Subtype.ext
    have ha : ((i.ambient P).splitPartExp (P.splitCoord z) : G) =
        i.inc (P.splitPartExp (P.splitCoord z)) := by
      rw [ParabolicPair.coe_splitPartExp, P.coe_splitPartExp, i.inc_exp]
      rfl
    rw [Subgroup.coe_mul, ha]
    exact (congrArg i.inc (P.zeroLeviPart_mul_splitPartExp z).symm).trans (map_mul _ _ _)
  rw [he]
  exact (i.ambient P).splitCoord_mul_splitPartExp hm _

theorem mem_zeroLevi (m : H) :
    i.inc m ∈ (i.ambient P).zeroLeviSubgroup ↔ m ∈ P.zeroLeviSubgroup := by
  refine ⟨fun hm => ?_, i.inc_zeroLevi P⟩
  let z : P.leviSubgroup := ⟨m, (i.mem_levi P m).mp hm.1⟩
  have hz : P.splitCoord z = 0 :=
    (i.splitCoord_levi P z).symm.trans ((i.ambient P).splitCoord_of_mem hm)
  have he := P.zeroLeviPart_mul_splitPartExp z
  rw [hz, P.splitPartExp_zero, Subgroup.coe_one, mul_one] at he
  change (z : H) ∈ P.zeroLeviSubgroup
  exact he ▸ (P.zeroLeviPart z).property

theorem mem_induction (x : H) : i.inc x ∈ (i.ambient P).inductionSubgroup ↔
    x ∈ P.inductionSubgroup := by
  rw [induction_eq_inducing, induction_eq_inducing]
  constructor
  · intro hx
    obtain ⟨z,hz,n,hn,he⟩ := (i.ambient P).exists_eq_mul_of_mem_inducingSubgroup hx
    rw [← i.map_nilradical] at hn
    obtain ⟨b,hb,rfl⟩ := hn
    have hz' : x * b⁻¹ ∈ P.leviSubgroup := by
      apply (i.mem_levi P _).mp
      rw [map_mul, map_inv, ← he, mul_inv_cancel_right]
      exact hz
    simpa only [inv_mul_cancel_right] using P.inducingSubgroup.mul_mem
      (P.leviSubgroup_le_inducingSubgroup hz') (P.nilradicalSubgroup_le_inducingSubgroup hb)
  · intro hx
    obtain ⟨z,hz,n,hn,rfl⟩ := P.exists_eq_mul_of_mem_inducingSubgroup hx
    rw [map_mul]
    exact (i.ambient P).inducingSubgroup.mul_mem
      ((i.ambient P).leviSubgroup_le_inducingSubgroup ((i.mem_levi P _).mpr hz))
      ((i.ambient P).nilradicalSubgroup_le_inducingSubgroup ((i.mem_nilradical P _).mpr hn))

end OpenRealization

/-- A compact component representative belongs to `MAN` exactly when it fixes the
split Lie space pointwise. -/
theorem compact_mem_induction_iff (P : ParabolicPair R) {k : G} (hk : k ∈ R.maximalCompact) :
    k ∈ P.inductionSubgroup ↔ ∀ X ∈ P.splitPart, R.ad k X = X := by
  rw [induction_eq_inducing, ← P.mem_leviSubgroup]
  exact ⟨fun h => (P.mem_zeroLeviSubgroup_of_mem_inducing hk h).1,
    fun h => P.leviSubgroup_le_inducingSubgroup h⟩

theorem not_mem_induction_of_neg (P : ParabolicPair R) {k : G} (hk : k ∈ R.maximalCompact)
    {X : A} (hx : X ∈ P.splitPart) (hne : X ≠ 0) (hneg : R.ad k X = -X) :
    k ∉ P.inductionSubgroup := by
  intro h
  have hfix := (compact_mem_induction_iff P hk).mp h X hx
  have htwo : (2 : ℝ) • X = 0 := by
    rw [two_smul]
    exact (congrArg (· + X) (hfix.symm.trans hneg)).trans (neg_add_cancel X)
  exact (smul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hne) htwo

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
