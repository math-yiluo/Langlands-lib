import Langlands.BaseChange.DoubleCosetTwistedTrace
import Langlands.BaseChange.SteinbergIwahoriRotationTrace
import Langlands.BushnellKutzko.SplitTypeJacquet.StandardReduction
import Langlands.Group.GL.SingletonBlocks
import Langlands.Group.GL.UpperTriangularMaximalSolvable
import Langlands.Representation.AffineGeneric.Decomposition
import Langlands.Representation.Conductor.UnramifiedPrincipalSeries

/-!
# Adjacent-transposition Iwahori double cosets

For adjacent coordinates, an element of the standard Iwahori belongs to
the intersection with its conjugate by the transposition exactly when its
upper off-diagonal entry between those coordinates vanishes in the residue field.
Upper elementary transvections then represent the left cosets of this intersection,
with one representative for each residue field element.
-/

noncomputable section

open ValuativeRel Langlands.GeneralLinear Langlands.BushnellKutzko.SplitTypeJacquet

namespace Langlands.BaseChange.CyclicIwahoriSimpleCosets

universe u

variable {n : ℕ}

private theorem swap_lt_swap_of_ne {i j r s : Fin n} (hij : j.val = i.val + 1)
    (hsr : s < r) (hne : ¬ (r = j ∧ s = i)) :
    Equiv.swap i j s < Equiv.swap i j r := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

theorem permutation_swap_conj_mem_upper_iff {L : Type u} [Field L] {i j : Fin n}
    (hij : j.val = i.val + 1) {g : GeneralLinear n L}
    (hg : g ∈ upperTriangularSubgroup n L) :
    permutation n L (Equiv.swap i j) * g * (permutation n L (Equiv.swap i j))⁻¹ ∈
        upperTriangularSubgroup n L ↔ g i j = 0 := by
  rw [mem_upperTriangularSubgroup_iff] at hg ⊢
  simp only [permutation_conjugate_entry, Equiv.swap_inv]
  constructor
  · intro h
    have hlt : i < j := by omega
    simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right] using h j i hlt
  · intro h r s hsr
    by_cases hpair : r = j ∧ s = i
    · obtain ⟨rfl, rfl⟩ := hpair
      simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right] using h
    · exact hg _ _ (swap_lt_swap_of_ne hij hsr hpair)

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {π : 𝒪[F]} (hπ : Irreducible π)

local notation "G" => GeneralLinear (m + 1) F
local notation "I" => rotationParahoric hπ (BlockShape.singletons (m + 1))

private theorem red_mem_upper_iff (g : Kint F m) :
    red F m g ∈ upperTriangularSubgroup (m + 1) 𝓀[F] ↔
      g.val ∈ J0 F (blkOf (BlockShape.singletons (m + 1))) :=
  (BlockShape.singletons_mem_parabolic_iff _ _).symm.trans (red_mem_parabolic_iff g)

/-- View the standard Iwahori as a subgroup of the integral matrix group. -/
def toIntegral : I →* Kint F m where
  toFun g := ⟨g.val, J0_le_Kint (blkOf (BlockShape.singletons (m + 1))) g.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem mem_conjIntersection_simple_iff {i j : Fin (m + 1)} (hij : j.val = i.val + 1)
    (g : I) :
    g ∈ conjIntersectionSubgroup I (permutation (m + 1) F (Equiv.swap i j)) ↔
      red F m (toIntegral hπ g) i j = 0 := by
  let s := Equiv.swap i j
  let p : Kint F m :=
    ⟨permutation (m + 1) F s, AffineGeneric.permutation_mem_integralSubgroup s⟩
  change ((p⁻¹ * toIntegral hπ g * p : Kint F m) : G) ∈
    J0 F (blkOf (BlockShape.singletons (m + 1))) ↔ _
  rw [← red_mem_upper_iff, map_mul, map_mul, map_inv]
  have hp : red F m p = permutation (m + 1) 𝓀[F] s :=
    AffineGeneric.reduction_permutation s
  rw [hp]
  have hg := (red_mem_upper_iff (toIntegral hπ g)).mpr g.property
  simpa only [s, permutation_inv, Equiv.swap_inv] using permutation_swap_conj_mem_upper_iff hij hg

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem transvection_entry_integral (i j r s : Fin (m + 1)) (c : 𝒪[F]) :
    Matrix.transvection i j (c : F) r s ∈ (valuation F).integer := by
  rw [Matrix.transvection, Matrix.add_apply]
  apply (valuation F).integer.add_mem
  · rw [Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · rw [Matrix.single_apply]
    split_ifs
    · exact c.property
    · exact zero_mem _

/-- An elementary transvection with an integral coefficient, in the integral subgroup. -/
def integralTransvection {i j : Fin (m + 1)} (hij : i ≠ j) (c : 𝒪[F]) : Kint F m :=
  ⟨transvectionUnit i j hij (c : F), by
    rw [Conductor.mem_integralSubgroup]
    exact ⟨fun r s => transvection_entry_integral i j r s c,
      fun r s => transvection_entry_integral i j r s (-c)⟩⟩

theorem red_integralTransvection {i j : Fin (m + 1)} (hij : i ≠ j) (c : 𝒪[F]) :
    red F m (integralTransvection hij c) =
      transvectionUnit i j hij (IsLocalRing.residue _ c) := by
  apply Matrix.GeneralLinearGroup.ext
  intro r s
  rw [red_apply_resF]
  change resF (Matrix.transvection i j (c : F) r s) =
    Matrix.transvection i j (IsLocalRing.residue _ c) r s
  by_cases h : i = r ∧ j = s
  · obtain ⟨rfl, rfl⟩ := h
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hij,
      Matrix.single_apply_same, zero_add]
    rw [resF_of_le ((Valuation.mem_integer_iff _ _).mp c.property)]
  · simp only [Matrix.transvection, Matrix.add_apply,
      Matrix.single_apply_of_ne _ _ _ _ _ h, add_zero]
    exact resF_one_apply r s

/-- The integral upper transvection whose coefficient is the chosen lift of `a`. -/
def simpleCosetRep {i j : Fin (m + 1)} (hij : i < j) (a : 𝓀[F]) : I :=
  let g := integralTransvection hij.ne (IntegralReduction.residueSection _ a)
  ⟨g.val, (red_mem_upper_iff g).mp (by
    rw [red_integralTransvection, IntegralReduction.residue_residueSection]
    exact UpperTriangularMaximalSolvable.transvection_mem_upper hij a)⟩

@[simp]
theorem red_simpleCosetRep {i j : Fin (m + 1)} (hij : i < j) (a : 𝓀[F]) :
    red F m (toIntegral hπ (simpleCosetRep hπ hij a)) =
      transvectionUnit i j hij.ne a := by
  change red F m (integralTransvection hij.ne (IntegralReduction.residueSection _ a)) = _
  rw [red_integralTransvection, IntegralReduction.residue_residueSection]

private theorem red_simpleCosetRep_inv_mul {i j : Fin (m + 1)} (hij : i < j)
    (a : 𝓀[F]) (g : I) :
    red F m (toIntegral hπ ((simpleCosetRep hπ hij a)⁻¹ * g)) i j =
      red F m (toIntegral hπ g) i j - a * red F m (toIntegral hπ g) j j := by
  simp only [map_mul, map_inv, red_simpleCosetRep]
  change (Matrix.transvection i j (-a) * ((red F m (toIntegral hπ g)).val)) i j = _
  rw [Matrix.transvection_mul_apply_same, neg_mul, sub_eq_add_neg]

/-- Left cosets of `I ∩ s I s⁻¹` in `I`, indexed by the residue-field upper root parameter. -/
def simpleCosetEquiv {i j : Fin (m + 1)} (hij : j.val = i.val + 1) :
    𝓀[F] ≃ I ⧸ conjIntersectionSubgroup I (permutation (m + 1) F (Equiv.swap i j)) := by
  have hlt : i < j := by omega
  refine Equiv.ofBijective (fun a => QuotientGroup.mk (simpleCosetRep hπ hlt a)) ⟨?_, ?_⟩
  · intro a b hab
    have h := (mem_conjIntersection_simple_iff hπ hij _).mp (QuotientGroup.eq.mp hab)
    rw [red_simpleCosetRep_inv_mul, red_simpleCosetRep] at h
    change Matrix.transvection i j b i j - a * Matrix.transvection i j b j j = 0 at h
    simp [Matrix.transvection, hlt.ne] at h
    exact (sub_eq_zero.mp h).symm
  · intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    let b := red F m (toIntegral hπ g)
    have hb : b ∈ upperTriangularSubgroup (m + 1) 𝓀[F] :=
      (red_mem_upper_iff (toIntegral hπ g)).mpr g.property
    have hdiag : b j j ≠ 0 := Conductor.UnramifiedPrincipalSeries.diagonal_ne_zero m ⟨b, hb⟩ j
    refine ⟨b i j / b j j, QuotientGroup.eq.mpr ((mem_conjIntersection_simple_iff hπ hij _).mpr ?_)⟩
    rw [red_simpleCosetRep_inv_mul]
    change b i j - (b i j / b j j) * b j j = 0
    rw [div_mul_cancel₀ _ hdiag, sub_self]

@[simp]
theorem simpleCosetEquiv_apply {i j : Fin (m + 1)} (hij : j.val = i.val + 1) (a : 𝓀[F]) :
    simpleCosetEquiv hπ hij a = QuotientGroup.mk (simpleCosetRep hπ (by omega : i < j) a) := rfl

end Langlands.BaseChange.CyclicIwahoriSimpleCosets

namespace Langlands.BaseChange

open CyclicIwahoriSimpleCosets

universe u

/-- The left cosets of the adjacent-transposition intersection in the standard Iwahori. -/
def CyclicIwahoriSimpleCosetsStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) {π : 𝒪[F]} (hπ : Irreducible π)
    {i j : Fin (m + 1)} (_ : j.val = i.val + 1) (hlt : i < j),
    let I := rotationParahoric hπ (BlockShape.singletons (m + 1))
    Function.Bijective (fun a : 𝓀[F] =>
      (QuotientGroup.mk (simpleCosetRep hπ hlt a) :
        I ⧸ conjIntersectionSubgroup I (permutation (m + 1) F (Equiv.swap i j))))

theorem cyclicIwahoriSimpleCosets : CyclicIwahoriSimpleCosetsStatement :=
  fun _ _ _ _ _ _ _ hπ _ _ hij _ => (simpleCosetEquiv hπ hij).bijective

end Langlands.BaseChange
