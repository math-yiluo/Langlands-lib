import Langlands.Endoscopy.Classification.IdentityUnitary
import Langlands.Endoscopy.ECR.OrdinaryMultiplicity
import Langlands.Representation.Category.Twist
import Langlands.Representation.Character.WeightedTest
import Langlands.Representation.Unitary.Twist
import Langlands.Endoscopy.ECR.SupportedBranching

/-! # Counting nonunitary terms on identity-component tests -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open HarmonicAnalysis
open scoped Classical

universe u v w i g r o

namespace LocalGroup
variable (H : LocalGroup.{g})

private theorem existsSign
    (hi : H.identity.toSubgroup.index = 1 ∨ H.identity.toSubgroup.index = 2) :
    ∃ χ : H.X →* ℂˣ, IsOpen (χ.ker : Set H.X) ∧
      IsLocallyConstant (fun x => (χ x : ℂ)) ∧ (∀ x, ‖(χ x : ℂ)‖ = 1) ∧
      ∀ x, x ∉ H.identity → (χ x : ℂ) = -1 := by
  let U := H.identity.toSubgroup
  have hmul (x y : H.X) : x * y ∈ U ↔ (x ∈ U ↔ y ∈ U) := by
    rcases hi with hi | hi
    · have h : U = ⊤ := Subgroup.index_eq_one.mp hi
      simp [h]
    · exact Subgroup.mul_mem_iff_of_index_two hi
  let χ : H.X →* ℂˣ :=
    { toFun := fun x => if x ∈ U then 1 else -1
      map_one' := ite_eq_left U.one_mem
      map_mul' := by
        intro x y
        rw [hmul]
        by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [hx, hy] }
  refine ⟨χ, ?_, ?_, ?_, ?_⟩
  · have he : (χ.ker : Set H.X) = U := by
      ext x
      change (if x ∈ U then (1 : ℂˣ) else -1) = 1 ↔ x ∈ U
      by_cases hx : x ∈ U <;> simp [hx]
    rw [he]
    exact H.identity.isOpen
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x ∈ U
    · filter_upwards [H.identity.isOpen.mem_nhds hx] with y hy
      simp [χ, hx, show y ∈ U from hy]
    · filter_upwards [H.identity.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [χ, hx, show y ∉ U from hy]
  · intro x
    by_cases hx : x ∈ U <;> simp [χ, hx]
  · intro x hx
    simp [χ, show x ∉ U from hx]

/-- A linear functional counting the nonunitarizable terms twice. Its
values off the span of the restricted characters are immaterial. -/
private theorem existsDetector
    (hi : H.identity.toSubgroup.index = 1 ∨ H.identity.toSubgroup.index = 2) :
    ∃ D : (H.IdentityTest → ℂ) →ₗ[ℂ] ℂ,
      ∀ (V : SmoothRep.{0,g,r} ℂ H.X) (h : V.IsAdmissible), V.IsIrreducible →
        D (fun f => Character.distribution H.haar V.representation h f.val) =
          if IsUnitarizable V.representation then 0 else 2 := by
  obtain ⟨χ, hχ, hl, hu, hn⟩ := H.existsSign hi
  let P : ECR.OccurrenceTest.{g,r} H.X :=
    { accepts := fun V => ¬ IsUnitarizable V.representation
      invariant := fun e h h' => h ((isUnitarizable_iff_of_equiv e).mpr h') }
  let C := P.counter H.haar
  let F : Distribution H.X →ₗ[ℂ] (SchwartzBruhat H.X → ℂ) :=
    { toFun := fun D => D
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hF : Function.Injective F := fun _ _ h => LinearMap.ext (congrFun h)
  obtain ⟨R, hR⟩ := LinearMap.exists_leftInverse_of_injective F (LinearMap.ker_eq_bot.mpr hF)
  have hRF (d) : R (F d) = d := LinearMap.congr_fun hR d
  let t (f : SchwartzBruhat H.X) : H.IdentityTest :=
    ⟨f + Character.weightedTest χ hl f, fun x hx => by
      change f x + (χ x : ℂ) * f x = 0
      rw [hn x hx, neg_one_mul, add_neg_cancel]⟩
  let T : (H.IdentityTest → ℂ) →ₗ[ℂ] (SchwartzBruhat H.X → ℂ) :=
    { toFun := fun d f => d (t f)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨C.eval.comp (R.comp T), ?_⟩
  intro V h hirr
  let V' := V.twist χ hχ
  have h' : V'.IsAdmissible := (SmoothRep.isAdmissible_twist_iff χ hχ V).mpr h
  have hi' : V'.IsIrreducible := (SmoothRep.isIrreducible_twist_iff χ hχ V).mpr hirr
  have he : T (fun f => Character.distribution H.haar V.representation h f.val) =
      F (Character.distribution H.haar V.representation h +
        Character.distribution H.haar V'.representation h') := by
    funext f
    change Character.distribution H.haar V.representation h (f + Character.weightedTest χ hl f) =
      Character.distribution H.haar V.representation h f +
        Character.distribution H.haar (twist χ V.representation) h' f
    rw [map_add, Character.distribution_twist_weightedTest H.haar V.representation h χ hl h']
  rw [LinearMap.comp_apply, LinearMap.comp_apply, he, hRF, map_add,
    C.irreducible V h hirr, C.irreducible V' h' hi']
  have hw : IsUnitarizable V'.representation ↔ IsUnitarizable V.representation :=
    isUnitarizable_twist_iff χ hu _
  by_cases hv : IsUnitarizable V.representation <;> simp [P, hw, hv, one_add_one_eq_two]

theorem unitary_of_sum_mem
    (hi : H.identity.toSubgroup.index = 1 ∨ H.identity.toSubgroup.index = 2)
    (J : Type o) [Fintype J] (label : J → LocalGroup.Irr.{g,r} H)
    (hs : (fun f : H.IdentityTest => ∑ j, H.theta (label j) f.val) ∈ H.UnitarySpan.{g,r}) :
    ∀ j, H.Unitary (label j) := by
  obtain ⟨D, hd⟩ := H.existsDetector.{g,r} hi
  have hk : H.UnitarySpan.{g,r} ≤ LinearMap.ker D := by
    apply Submodule.span_le.mpr
    rintro d ⟨V, h, hi, hu, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hd V h hi, ite_eq_left hu]
  let θ (j : J) := fun f : H.IdentityTest => H.theta (label j) f.val
  have h : D (∑ j, θ j) = 0 := by
    apply LinearMap.mem_ker.mp
    apply hk
    simpa only [show (∑ j, θ j) = (fun f : H.IdentityTest => ∑ j, H.theta (label j) f.val)
      from funext fun _ => Finset.sum_apply _ _ _] using hs
  have hv (j : J) : D (θ j) = if ¬ H.Unitary (label j) then 2 else 0 := by
    rw [ite_not]
    exact hd _ (label j).property (label j).val.exists_eq.choose_spec.1
  rw [map_sum] at h
  simp only [hv, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul] at h
  have hcard := (mul_eq_zero.mp h).resolve_right (by norm_num)
  have he : (Finset.univ.filter fun j => ¬ H.Unitary (label j)) = ∅ :=
    Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hcard)
  intro j
  by_contra hj
  exact Finset.notMem_empty j (he ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

end LocalGroup

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)

theorem index_smul_arthurTrace :
    ((B.C.kind (B.P x).group).index : ℂ) • B.arthurTrace x =
      fun f : (B.group x).IdentityTest =>
        ∑ j, (B.group x).theta ((B.packet x).label j) f.val := by
  funext f
  have h := B.S.distribution_shift (B.packet x) 0 f.val
  simp only [zero_add, map_zero, AddChar.map_zero_eq_one, one_mul] at h
  exact h

theorem arthurTrace_mem_iff (hx : 0 < x.G.degree) :
    B.arthurTrace x ∈ (B.group x).UnitarySpan.{g,r} ↔ B.UnitaryMembers x := by
  let m : ℂ := (B.C.kind (B.P x).group).index
  have hm : m ≠ 0 := by
    unfold m
    cases B.C.kind (B.P x).group <;> norm_num [ECR.Kind.index]
  constructor
  · intro h
    have he := B.components (B.P x).group (by rw [B.group_eq]; exact hx)
    have hi : (B.group x).identity.toSubgroup.index = 1 ∨
        (B.group x).identity.toSubgroup.index = 2 := by
      rw [he]
      cases B.C.kind (B.P x).group <;> simp [ECR.Kind.index]
    apply (B.group x).unitary_of_sum_mem hi _ (B.packet x).label
    rw [← B.index_smul_arthurTrace x]
    exact Submodule.smul_mem _ m h
  · intro h
    rw [← inv_smul_smul₀ hm (B.arthurTrace x)]
    apply Submodule.smul_mem
    unfold m
    rw [B.index_smul_arthurTrace x]
    let θ (j : (B.packet x).Occ) := fun f : (B.group x).IdentityTest =>
      (B.group x).theta ((B.packet x).label j) f.val
    have ht (j) : θ j ∈ (B.group x).UnitarySpan.{g,r} :=
      Submodule.subset_span ⟨_, ((B.packet x).label j).property,
        ((B.packet x).label j).val.exists_eq.choose_spec.1, h j, rfl⟩
    have hs := Submodule.sum_mem (B.group x).UnitarySpan.{g,r}
      (t := Finset.univ) (fun j _ => ht j)
    rwa [show (∑ j, θ j) = (fun f : (B.group x).IdentityTest =>
        ∑ j, (B.group x).theta ((B.packet x).label j) f.val)
      from funext fun _ => Finset.sum_apply _ _ _] at hs

end PacketTable

theorem identityUnitary : IdentityUnitaryStatement.{u,v,w,i,g,r,o} :=
  ⟨LocalGroup.unitary_of_sum_mem, fun _ _ _ _ => PacketTable.arthurTrace_mem_iff⟩

end Langlands.Endoscopy.Classification
