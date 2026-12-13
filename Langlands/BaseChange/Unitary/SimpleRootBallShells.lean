import Langlands.BaseChange.Unitary.SimpleRootBallPair
import Langlands.BaseChange.Unitary.SimpleRootBallScale

/-! # Primitive points and the first odd shell -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open Langlands.GroupScheme.RelativeRootSystem Langlands.LinearAlgebra.RationalSpan
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall

universe u

variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} (D : RationalRootModel M R)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

private local instance : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
private local instance : Mono D.splitInclusion.hom.hom.left :=
  D.isMaximalSplitTorus_splitInclusion.1.mono
private local instance : Smooth M.group.X.hom := M.reductive.smooth

local notation "K" => B.level.subgroup

abbrev piPoint : rationalPoints (Gm (Spec (CommRingCat.of k))).toGrp :=
  (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of k)))).symm D.uniformizer

abbrev torusAt (ν : cocharacterLattice D.split) : B.borel.M :=
  M.torusPoints (rationalPoints.map (ν.toMul ≫ D.splitToTorus) (piPoint D))

theorem torusAt_val (ν : cocharacterLattice D.split) :
    (torusAt D ν : G) = M.points (atPoint D.splitInclusion ν (piPoint D)) := rfl

/-- The two opposite factors of a primitive point are integral. -/
def IntegralPairs (J : Subgroup G) : Prop :=
  ∀ α ∈ relativeRoots D.borelSplitInclusion, ∀ x ∈ rootPts D α,
    M.points x ∈ K → M.points x ∉ J → ∃ p, IsOppositeFactorPair D.splitInclusion α x p ∧
      M.points p.1 ∈ K ∧ M.points p.2 ∈ K

/-- The root orbit evaluated at a uniformizer gives a congruence point. -/
def IntegralScaling (J : Subgroup G) : Prop :=
  ∀ α : characterLattice D.split, α ≠ 0 → ∀ x ∈ rootPts D α,
    M.points x ∈ K → ∃ y, Scaled D.splitInclusion α (piPoint D) x y ∧ M.points y ∈ J

variable {i : Fin R.count} (n : B.WeylRepresentative) (hn : n.classOf = R.reflection i)
  (ν : cocharacterLattice D.split) (hν : IsGenericCocharacter D.splitInclusion ν)
  (hP : (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).IsRepresentedBy
      M.borelMap) (h2 : R.root i (D.lattice ν) = 2) {J : Subgroup G}
  (hpairs : IntegralPairs D J) (hscale : IntegralScaling D J)

include hn h2 in
theorem action_on_step {α : characterLattice D.split} (hα : α ∈ relativeRoots D.splitInclusion)
    (ha : α = D.positiveRoots i ∨ 2 • α = D.positiveRoots i)
    {x : rationalPoints M.group} (hx : x ∈ rootPts D α) (hx1 : x ≠ 1)
    {p : rationalPoints M.group × rationalPoints M.group}
    (hp : IsOppositeFactorPair D.splitInclusion α x p) :
    cocharacterAut (normalizingAut D.splitInclusion
      (⟨p.1 * x * p.2, hp.2.2⟩ : normalizerPoints D.splitInclusion)⁻¹) ν =
        ν - (2 : ℤ) • D.lattice.symm (R.coroot i) := by
  have hroot := relativeRootSystem k M.group M.reductive D.split D.splitInclusion
    D.isMaximalSplitTorus_splitInclusion
  have hw := inv_eq_of_mul_eq_one_right
    (hroot.mul_self_of_isRelativeReflection (lift_reflection D n hn hα ha))
  let w : normalizerPoints D.splitInclusion := ⟨p.1 * x * p.2, hp.2.2⟩
  have he : (QuotientGroup.mk w : relativeWeylGroup D.splitInclusion) =
      QuotientGroup.mk (lift D n) := pair_class D n hn hα ha hx hx1 hp
  apply D.lattice.injective
  change D.lattice (relativeWeylCocharacterAction D.splitInclusion (QuotientGroup.mk w⁻¹) ν) = _
  rw [← D.lattice_action, QuotientGroup.mk_inv, he, hw, class_lift D n hn,
    R.reflection_action, h2, map_sub, map_zsmul, D.lattice.apply_symm_apply]


include hn hν hP hpairs in
theorem primitive_pair {α : characterLattice D.split}
    (hα : α ∈ relativeRoots D.borelSplitInclusion)
    (ha : α = D.positiveRoots i ∨ 2 • α = D.positiveRoots i)
    {x : rationalPoints M.group} (hx : x ∈ rootPts D α) (hxK : M.points x ∈ K)
    (hxJ : M.points x ∉ J) :
    ∃ p, IsOppositeFactorPair D.splitInclusion α x p ∧ M.points p.1 ∈ K ∧ M.points p.2 ∈ K ∧
      ∃ t : B.borel.M, (n.element : G)⁻¹ * (M.points p.1 * M.points x * M.points p.2) =
        (t : G) ∧ T.valuation t = 1 := by
  obtain ⟨p, hp, hp₁, hp₂⟩ := hpairs α hα x hx hxK hxJ
  have hx1 : x ≠ 1 := by rintro rfl; exact hxJ (by rw [map_one]; exact J.one_mem)
  have hα' := ((D.mem_borelSplitRoots_iff ν hν hP _).mp hα).1
  refine ⟨p, hp, hp₁, hp₂, ⟨_, pair_ratio D n hn hα' ha hx hx1 hp⟩, rfl, ?_⟩
  rw [← MonoidHom.mem_ker, T.ker_valuation]
  exact (K).mul_mem ((K).inv_mem n.mem_level) ((K).mul_mem ((K).mul_mem hp₁ hxK) hp₂)

variable [IsTopologicalGroup G]

local notation "V" => B.intertwiningRadical n

include hn hν hP hpairs in
theorem primitive_factor {b : characterLattice D.split} (hb : IsBase D i b)
    (hi : i ∈ R.simple) (x : V) (hxK : (x : G) ∈ K) (hxJ : (x : G) ∉ J) :
    Factor R i n K x 0 := by
  have hx := (rootPts_map D hb ν hν hP n hn hi).ge x.property
  obtain ⟨z, hz, he⟩ := hx
  change M.points z = x.val at he
  rw [← he] at hxK hxJ ⊢
  have ha : b = D.positiveRoots i ∨ 2 • b = D.positiveRoots i := by
    rcases hb with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact .inl h
    · exact .inr h
  have hα := mem_base D hb
  obtain ⟨p, hp, _, hp₂, t, ht, ht'⟩ := primitive_pair D n hn ν hν hP hpairs hα ha hz hxK hxJ
  exact factor_of_pair R i n (negative_mem D ν hν hP n hn hi hα ha hp.1).2
    (negative_mem D ν hν hP n hn hi hα ha hp.2.1).1 hp₂ t ht (by rw [ht', zero_smul]; rfl)

omit [IsTopologicalGroup G] in
theorem long_positive (i : Fin R.count) : D.positiveRoots i ∈ relativeRoots D.borelSplitInclusion :=
  (D.positiveRoots_complete _).mpr (.inl ⟨i, rfl⟩)

include hn hν hP in
theorem long_mem (hi : i ∈ R.simple) {x : rationalPoints M.group}
    (hx : x ∈ rootPts D (D.positiveRoots i)) : M.points x ∈ V := by
  obtain ⟨b, hb⟩ := exists_base D i
  rw [← rootPts_map D hb ν hν hP n hn hi]
  refine ⟨x, ?_, rfl⟩
  unfold rootPts
  rw [← common_unipotent D hb ν hν hP _ (class_lift D n hn) hi]
  exact ⟨subgroup_le_dynamicUnipotent D.splitInclusion ν
    (((D.mem_borelSplitRoots_iff ν hν hP _).mp (long_positive D i)).2) _ hx,
    subgroup_le_dynamicUnipotent D.splitInclusion _
      ((reflected_positive D ν hν hP _ (class_lift D n hn) hi i).mpr rfl) _ hx⟩

omit [IsTopologicalGroup G] in
include hn hν hP h2 hpairs hscale in
theorem long_factor (hi : i ∈ R.simple) {x y : rationalPoints M.group}
    (hx : x ∈ rootPts D (D.positiveRoots i)) (hxK : M.points x ∈ K) (hxJ : M.points x ∉ J)
    (hy : Scaled D.splitInclusion (D.positiveRoots i) (piPoint D)⁻¹ x y) :
    Factor R i n J (M.points y) 1 := by
  have hα := long_positive D i
  have ha := ((D.mem_borelSplitRoots_iff ν hν hP _).mp hα).1
  have hneg := neg_ne_zero.mpr ha.1
  have hx1 : x ≠ 1 := by rintro rfl; exact hxJ (by rw [map_one]; exact J.one_mem)
  obtain ⟨p, hp, hp₁, hp₂, t, ht, ht'⟩ := primitive_pair D n hn ν hν hP hpairs hα (.inl rfl) hx hxK hxJ
  obtain ⟨a, hpa, _⟩ := hscale _ hneg p.1 hp.1 hp₁
  obtain ⟨b, hpb, hb⟩ := hscale _ hneg p.2 hp.2.1 hp₂
  have ha' := Scaled.mem D.isSplitTorus_split D.splitInclusion _ hneg _ hp.1 hpa
  have hb' := Scaled.mem D.isSplitTorus_split D.splitInclusion _ hneg _ hp.2.1 hpb
  let c := D.lattice.symm (R.coroot i)
  have he := scaled_pair D.splitInclusion (D.positiveRoots i) ν ((D.pairing i ν).symm.trans h2)
    (piPoint D) ⟨p.1 * x * p.2, hp.2.2⟩ c
    (action_on_step D n hn ν h2 ha (.inl rfl) hx hx1 hp) rfl hy hpa hpb
  refine factor_of_pair R i n (negative_mem D ν hν hP n hn hi hα (.inl rfl) ha').2
    (negative_mem D ν hν hP n hn hi hα (.inl rfl) hb').1 hb (t * torusAt D c) ?_ ?_
  · rw [← map_mul, ← map_mul, he, map_mul, ← mul_assoc, Subgroup.coe_mul, torusAt_val, ← ht]
    simp only [map_mul]
  · rw [map_mul, ht', one_mul, one_smul]
    exact (D.valuation_uniformizer c).trans (congrArg Multiplicative.ofAdd
      (D.lattice.apply_symm_apply _))

/-- The preimage of a subgroup in one rational root group. -/
abbrev onRay (a : characterLattice D.split) (H : Subgroup G) : Subgroup (rootPts D a) :=
  H.comap (M.points.toMonoidHom.comp (rootPts D a).subtype)

include hn hν hP h2 hpairs hscale in
theorem exists_long_map (hi : i ∈ R.simple)
    (C : V ≃ₜ* V) (hC : ∀ x : V, (C x : G) = (torusAt D ν : G) * x * (torusAt D ν : G)⁻¹) :
    let A := onRay D (D.positiveRoots i) K
    let N := (onRay D (D.positiveRoots i) J).subgroupOf A
    ∃ s : A →* V, (∀ z, (C (s z) : G) ∈ J) ∧ (∀ z ∉ N, Factor R i n J (s z) 1) := by
  let a := D.positiveRoots i
  let A := onRay D a K
  have ha := ((D.mem_borelSplitRoots_iff ν hν hP _).mp (long_positive D i)).1.1
  obtain ⟨f, hf⟩ := exists_scale D.isSplitTorus_split D.splitInclusion a ha (piPoint D)⁻¹
  let g := M.points.toMonoidHom.comp ((rootPts D a).subtype.comp (f.comp A.subtype))
  let s := g.codRestrict V (fun z => long_mem D n hn ν hν hP hi (f z.val).property)
  refine ⟨s, fun z => ?_, fun z hz => long_factor D n hn ν hν hP h2 hpairs hscale hi
    z.val.property z.property hz (hf z.val)⟩
  obtain ⟨y, hy, hyJ⟩ := hscale a ha z.val z.val.property z.property
  rw [hC, torusAt_val]
  change M.points _ * M.points (f z.val).val * (M.points _)⁻¹ ∈ J
  rw [← map_inv, ← map_mul, ← map_mul, scaled_step D.splitInclusion a ν
    ((D.pairing i ν).symm.trans h2) (piPoint D) (hf z.val) hy]
  exact hyJ

end Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall
