import Langlands.Representation.RealReductive.CartanWeylDenominator

/-! # The regular conjugation fibres of a Cartan subgroup -/

noncomputable section

open Langlands.LinearLieGroup Langlands.QuotientIntegration Set

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

open private adjoint_conj_apply from Langlands.Representation.RealReductive.CartanSubgroupNormalizer

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- The linear realization induces a homeomorphism of the two left quotients. -/
def cartanQuotientEquiv (h : LieSubalgebra ℝ R.lieAlgebra) :
    LeftQuotient (R.cartanSubgroup h) ≃ₜ LeftQuotient (R.cartanRangeSubgroup h) :=
  Homeomorph.Quotient.congr R.zeroGroupUnitsEquiv.toHomeomorph (by
    intro x y
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change y * x⁻¹ ∈ R.cartanSubgroup h ↔
      R.zeroGroupUnitsEquiv y * (R.zeroGroupUnitsEquiv x)⁻¹ ∈ R.cartanRangeSubgroup h
    rw [← map_inv, ← map_mul, R.zeroGroupUnitsEquiv_mem_cartanRangeSubgroup])

@[simp] theorem cartanQuotientEquiv_mk (h : LieSubalgebra ℝ R.lieAlgebra) (x : R.zeroGroup) :
    R.cartanQuotientEquiv h (Quotient.mk _ x) = Quotient.mk _ (R.zeroGroupUnitsEquiv x) := rfl

variable {h k : LieSubalgebra ℝ R.lieAlgebra}

/-- The conjugation map on the original zero group, transported from the linear realization. -/
def cartanConjOrbit (hR : R.IsConnectedRealPoints) (hh : R.IsCartanSubalgebra h) :
    LeftQuotient (R.cartanSubgroup h) × R.cartanSubgroup h → R.zeroGroup :=
  fun z => R.zeroGroupUnitsEquiv.symm
    (conjOrbitMap (R.cartanRangeSubgroup h) (R.isAbelianLieSubgroup_cartanRange hR hh).mul_comm
      (R.cartanQuotientEquiv h z.1, R.cartanRangeEquiv h z.2))

@[simp] theorem cartanConjOrbit_mk (hR : R.IsConnectedRealPoints) (hh : R.IsCartanSubalgebra h)
    (x : R.zeroGroup) (s : R.cartanSubgroup h) :
    R.cartanConjOrbit hR hh (Quotient.mk _ x, s) = x⁻¹ * (s : R.zeroGroup) * x := by
  change R.zeroGroupUnitsEquiv.symm
    ((R.zeroGroupUnitsEquiv x)⁻¹ * R.zeroGroupUnitsEquiv (s : R.zeroGroup) *
      R.zeroGroupUnitsEquiv x) = _
  rw [← map_inv, ← map_mul, ← map_mul, ContinuousMulEquiv.symm_apply_apply]

theorem continuous_cartanConjOrbit (hR : R.IsConnectedRealPoints) (hh : R.IsCartanSubalgebra h) :
    Continuous (R.cartanConjOrbit hR hh) :=
  R.zeroGroupUnitsEquiv.symm.continuous.comp
    ((continuous_conjOrbitMap _ (R.isAbelianLieSubgroup_cartanRange hR hh).mul_comm).comp
      (((R.cartanQuotientEquiv h).continuous.comp continuous_fst).prodMk
        ((R.cartanRangeEquiv h).continuous.comp continuous_snd)))

private theorem isRegular_conj_iff (hR : R.IsConnectedRealPoints) (a g : G) :
    R.IsRegular (a * g * a⁻¹) ↔ R.IsRegular g := by
  unfold IsRegular
  rw [R.weylDiscriminant_conj hR]

private theorem conjSubalgebra_fixedSubalgebra (a g : G) :
    R.conjSubalgebra a (R.fixedSubalgebra g) = R.fixedSubalgebra (a * g * a⁻¹) := by
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    apply R.mem_fixedSubalgebra.mpr
    change R.adjoint (a * g * a⁻¹) (R.adjoint a Y) = R.adjoint a Y
    rw [adjoint_conj_apply R, R.mem_fixedSubalgebra.mp hY]
  · intro hX
    obtain ⟨Y, rfl⟩ := (R.adjoint a).surjective X
    have he := R.mem_fixedSubalgebra.mp hX
    rw [adjoint_conj_apply R] at he
    exact ⟨Y, R.mem_fixedSubalgebra.mpr ((R.adjoint a).injective he), rfl⟩

/-- A conjugation carrying one regular element to another carries their Cartan subgroups along. -/
theorem map_cartanSubgroup_conj_eq_of_regular (hR : R.IsConnectedRealPoints)
    (hh : R.IsCartanSubalgebra h) (hk : R.IsCartanSubalgebra k) {s t : R.zeroGroup}
    (hs : R.IsRegular (s : G)) (hsH : s ∈ R.cartanSubgroup h) (htK : t ∈ R.cartanSubgroup k)
    (a : R.zeroGroup) (ha : a * s * a⁻¹ = t) :
    (R.cartanSubgroup h).map (MulAut.conj a).toMonoidHom = R.cartanSubgroup k := by
  have haG : (a : G) * (s : G) * (a : G)⁻¹ = (t : G) := congrArg Subtype.val ha
  have ht : R.IsRegular (t : G) := haG ▸ (R.isRegular_conj_iff hR _ _).mpr hs
  rw [← R.cartanSubgroup_conjSubalgebra,
    R.eq_fixedSubalgebra_of_mem_cartanSubgroup hR hs hh hsH,
    R.eq_fixedSubalgebra_of_mem_cartanSubgroup hR ht hk htK,
    R.conjSubalgebra_fixedSubalgebra, haG]

private theorem leftCoset_mul_eq_iff {Γ : Type*} [Group Γ] (H : Subgroup Γ)
    (x a b : Γ) :
    Quotient.mk (QuotientGroup.rightRel H) (a * x) = Quotient.mk _ (b * x) ↔ b * a⁻¹ ∈ H := by
  rw [Quotient.eq, QuotientGroup.rightRel_apply,
    show b * x * (a * x)⁻¹ = b * a⁻¹ by group]

private theorem conj_eq_of_orbit_eq {Γ : Type*} [Group Γ] {x y s t : Γ}
    (he : x⁻¹ * s * x = y⁻¹ * t * y) : (y * x⁻¹) * s * (y * x⁻¹)⁻¹ = t := by
  calc
    _ = y * (x⁻¹ * s * x) * y⁻¹ := by group
    _ = y * (y⁻¹ * t * y) * y⁻¹ := by rw [he]
    _ = _ := by group

/-- Every regular conjugation fibre has the cardinality of the Cartan subgroup's Weyl group. -/
theorem natCard_cartanConjOrbit_regular_fibre (hR : R.IsConnectedRealPoints)
    (hh : R.IsCartanSubalgebra h) (x : R.zeroGroup) (s : R.cartanSubgroup h)
    (hs : R.IsRegular (s : G)) :
    Nat.card {z : LeftQuotient (R.cartanSubgroup h) × R.cartanSubgroup h //
      R.IsRegular (z.2 : G) ∧ R.cartanConjOrbit hR hh z = x⁻¹ * (s : R.zeroGroup) * x} =
      Nat.card (R.cartanWeylGroup h) := by
  let H := R.cartanSubgroup h
  let N := Subgroup.normalizer (H : Set R.zeroGroup)
  let F := {z : LeftQuotient H × H //
    R.IsRegular (z.2 : G) ∧ R.cartanConjOrbit hR hh z = x⁻¹ * (s : R.zeroGroup) * x}
  have fst_inj : Function.Injective (fun z : F => z.val.1) := by
    rintro ⟨⟨q, t⟩, ht⟩ ⟨⟨p, w⟩, hw⟩ (he : q = p)
    subst p
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q
    have he := ht.2.trans hw.2.symm
    rw [R.cartanConjOrbit_mk, R.cartanConjOrbit_mk] at he
    have he' : t = w := Subtype.ext (mul_left_cancel (mul_right_cancel he))
    subst w
    rfl
  let conjugate (n : N) : H :=
    ⟨(n : R.zeroGroup) * (s : R.zeroGroup) * (n : R.zeroGroup)⁻¹,
      (Subgroup.mem_normalizer_iff.mp n.property _).mp s.property⟩
  let representative (n : N) : F := ⟨(Quotient.mk _ ((n : R.zeroGroup) * x), conjugate n), by
    refine ⟨(R.isRegular_conj_iff hR _ _).mpr hs, ?_⟩
    rw [R.cartanConjOrbit_mk]
    dsimp [conjugate]
    group⟩
  have hrel (n m : N) : representative n = representative m ↔
      QuotientGroup.rightRel (H.subgroupOf N) n m := by
    rw [← fst_inj.eq_iff]
    change Quotient.mk (QuotientGroup.rightRel H) ((n : R.zeroGroup) * x) =
      Quotient.mk _ ((m : R.zeroGroup) * x) ↔ _
    rw [leftCoset_mul_eq_iff, QuotientGroup.rightRel_apply]
    rfl
  let f : LeftQuotient (H.subgroupOf N) → F :=
    Quotient.lift representative (fun n m hnm => (hrel n m).mpr hnm)
  have hbij : Function.Bijective f := by
    constructor
    · intro p q
      obtain ⟨n, rfl⟩ := Quotient.exists_rep p
      obtain ⟨m, rfl⟩ := Quotient.exists_rep q
      exact fun he => Quotient.sound ((hrel n m).mp he)
    · rintro ⟨⟨q, t⟩, ht⟩
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q
      let a := y * x⁻¹
      have he := ht.2
      rw [R.cartanConjOrbit_mk] at he
      have ha : a * (s : R.zeroGroup) * a⁻¹ = (t : R.zeroGroup) :=
        conj_eq_of_orbit_eq he.symm
      have haN : a ∈ N := Subgroup.mem_normalizer_iff_map_conj_eq.mpr
        (R.map_cartanSubgroup_conj_eq_of_regular hR hh hh hs s.property t.property a ha)
      refine ⟨Quotient.mk _ ⟨a, haN⟩, fst_inj ?_⟩
      change Quotient.mk (QuotientGroup.rightRel H) (a * x) = Quotient.mk _ y
      rw [show a * x = y by dsimp [a]; group]
  exact Nat.card_congr ((Equiv.ofBijective f hbij).symm.trans
    (QuotientGroup.quotientRightRelEquivQuotientLeftRel (H.subgroupOf N)))

/-- The conjugates of the regular elements in a Cartan subgroup. -/
def cartanRegularConjugates (h : LieSubalgebra ℝ R.lieAlgebra) : Set R.zeroGroup :=
  {g | ∃ (x : R.zeroGroup) (s : R.cartanSubgroup h),
    R.IsRegular (s : G) ∧ x⁻¹ * (s : R.zeroGroup) * x = g}

theorem image_cartanConjOrbit_regular (hR : R.IsConnectedRealPoints) (hh : R.IsCartanSubalgebra h) :
    R.cartanConjOrbit hR hh '' {z | R.IsRegular (z.2 : G)} = R.cartanRegularConjugates h := by
  ext g
  constructor
  · rintro ⟨⟨q, s⟩, hs, hEq⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact ⟨x, s, hs, (R.cartanConjOrbit_mk hR hh x s).symm.trans hEq⟩
  · rintro ⟨x, s, hs, hEq⟩
    exact ⟨(Quotient.mk _ x, s), hs, (R.cartanConjOrbit_mk hR hh x s).trans hEq⟩

theorem disjoint_cartanRegularConjugates (hR : R.IsConnectedRealPoints)
    (hh : R.IsCartanSubalgebra h) (hk : R.IsCartanSubalgebra k)
    (hd : ∀ a : R.zeroGroup, (R.cartanSubgroup h).map (MulAut.conj a).toMonoidHom ≠
      R.cartanSubgroup k) : Disjoint (R.cartanRegularConjugates h) (R.cartanRegularConjugates k) := by
  rw [Set.disjoint_left]
  rintro g ⟨x, s, hs, hg⟩ ⟨y, t, _, hg'⟩
  let a := y * x⁻¹
  have ha : a * (s : R.zeroGroup) * a⁻¹ = (t : R.zeroGroup) :=
    conj_eq_of_orbit_eq (hg.trans hg'.symm)
  exact hd a (R.map_cartanSubgroup_conj_eq_of_regular hR hh hk hs s.property t.property a ha)

theorem iUnion_cartanRegularConjugates (hR : R.IsConnectedRealPoints) {ι : Type*}
    (h : ι → LieSubalgebra ℝ R.lieAlgebra)
    (hc : ∀ k, R.IsCartanSubalgebra k → ∃ (i : ι) (a : R.zeroGroup),
      (R.cartanSubgroup k).map (MulAut.conj a).toMonoidHom = R.cartanSubgroup (h i)) :
    (⋃ i, R.cartanRegularConjugates (h i)) = {g : R.zeroGroup | R.IsRegular (g : G)} := by
  ext g
  rw [mem_iUnion]
  constructor
  · rintro ⟨i, x, s, hs, rfl⟩
    have he := (R.isRegular_conj_iff hR (x⁻¹ : R.zeroGroup) (s : G)).mpr hs
    simpa only [mem_ofPred_eq, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] using he
  · intro hg
    obtain ⟨i, a, ha⟩ := hc _ (R.isCartanSubalgebra_fixedSubalgebra_of_isRegular hR hg)
    let t := a * g * a⁻¹
    have ht : t ∈ R.cartanSubgroup (h i) :=
      ha ▸ Subgroup.mem_map_of_mem (MulAut.conj a).toMonoidHom (R.mem_cartanSubgroup_fixedSubalgebra g)
    refine ⟨i, a, ⟨t, ht⟩, (R.isRegular_conj_iff hR (a : G) (g : G)).mpr hg, ?_⟩
    change a⁻¹ * t * a = g
    dsimp [t]
    group

end Langlands.RealReductive.RealReductiveGroup
