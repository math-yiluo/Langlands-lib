import Langlands.AbelianScheme.KernelLieSections
import Langlands.AbelianScheme.FrobeniusKernelBound
import Langlands.AbelianScheme.FullActionDegree
import Langlands.AbelianScheme.LieDeterminant
import Langlands.AbelianScheme.LieAdditivityProof
import Mathlib.LinearAlgebra.Projection

/-! # Bounding a factor of Frobenius by a Lie projector -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Module
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme.FrobeniusLieRank

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

variable {k : Type} [Field k] {A : AbelianScheme (Spec (.of k))} {g : ℕ}

private theorem lie_dimension (hg : A.HasRelativeDimension g) :
    Module.Finite Γ(Spec (.of k), ⊤) Γ(A.Lie, ⊤) ∧ finrank Γ(Spec (.of k), ⊤) Γ(A.Lie, ⊤) = g := by
  obtain ⟨q,hq,hcard⟩ := (lieLocalFreenessRank A).2 g hg
  have hc := q.coversTop
  rw [_root_.Opens.coversTop_iff, TopologicalSpace.IsOpenCover] at hc
  let s := IsLocalRing.closedPoint k
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show s ∈ ⨆ j, q.X j by rw [hc]; trivial)
  have ht : ⊤ ≤ q.X i := fun t _ => Subsingleton.elim s t ▸ hi
  obtain ⟨e⟩ := hcard i
  let := Fintype.ofEquiv _ e.symm
  let : Field Γ(Spec (.of k), ⊤) := ((Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.isField
    (Field.toIsField k)).toField
  let b : Module.Basis (q.generators i).I Γ(Spec (.of k), ⊤) Γ(A.Lie, ⊤) := Langlands.Scheme.Modules.localSectionBasis (asIso (q.generators i).π)
    (Over.mk (homOfLE ht))
  exact ⟨Module.Finite.of_basis b, (Module.finrank_eq_card_basis b).trans
    ((Fintype.card_congr e).trans (Fintype.card_fin _))⟩

variable {L : Type} [Field L] [NumberField L] (α : 𝓞 L →+* CategoryTheory.End A)
/-- The order action on global Lie sections with the top open made explicit. -/
abbrev lieAction : 𝓞 L →+* Module.End Γ(Spec (.of k), ⊤) Γ(A.Lie, ⊤) :=
  lieSectionOrderAction A α (Over.mk (𝟙 ⊤))

local notation "ρ" => lieAction α

omit [NumberField L] in
/-- An idempotent modulo the characteristic gives an idempotent on Lie sections. -/
theorem lie_idempotent {p : ℕ} [CharP k p] {x : 𝓞 L} (hx : (p : 𝓞 L) ∣ x ^ 2 - x) :
    IsIdempotentElem (ρ x) := by
  have hz : (p : Γ(Spec (.of k), ⊤)) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom (CharP.cast_eq_zero k p)
  have he : ρ p = 0 := by
    rw [map_natCast]
    ext y
    rw [Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul Γ(Spec (.of k), ⊤), hz, zero_smul]
    rfl
  obtain ⟨b,hb⟩ := hx
  have hy := congrArg ρ hb
  rw [map_sub, map_pow, map_mul, he, zero_mul, sub_eq_zero, pow_two] at hy
  exact hy

omit [NumberField L] in
/-- Complementary ranks of Lie projectors add to the relative dimension. -/
theorem complementary_ranks (hg : A.HasRelativeDimension g) {x : 𝓞 L}
    (he : IsIdempotentElem (ρ x)) :
    finrank Γ(Spec (.of k), ⊤) (LinearMap.range (ρ x)) + finrank Γ(Spec (.of k), ⊤) (LinearMap.range (ρ (1-x))) = g := by
  let : Field Γ(Spec (.of k), ⊤) := ((Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.isField
    (Field.toIsField k)).toField
  obtain ⟨hf,hr⟩ := lie_dimension hg
  rw [map_sub, map_one, ← LinearMap.IsIdempotentElem.ker_eq_range_one_sub he,
    LinearMap.finrank_range_add_finrank_ker, hr]

/-- The order of a factor of Frobenius annihilated on its kernel by a power
of `1-x` is controlled by the image of the Lie projector for `x`. -/
theorem projector_bound [Finite k] (hn : 2 * g = finrank ℚ L) (hg : A.HasRelativeDimension g)
    {π a x : 𝓞 L} (hπ : α π = fieldFrobenius A) {n : ℕ} (ha : a ≠ 0)
    (hdiv : a ∣ π ^ n) (hx : ∃ j : ℕ, a ∣ (1-x)^j) (he : IsIdempotentElem (ρ x)) :
    Ideal.absNorm (Ideal.span {a}) ≤ (Nat.card k ^ n) ^ finrank Γ(Spec (.of k), ⊤) (LinearMap.range (ρ x)) := by
  let : Field Γ(Spec (.of k), ⊤) := ((Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.isField
    (Field.toIsField k)).toField
  have hfinite := (lie_dimension hg).1
  let f := (α a).asHom
  let G : GroupScheme (Spec (.of k)) := GroupScheme.kernel (groupHom f)
  let i := GroupScheme.kernelι (groupHom f)
  obtain ⟨hi,hd⟩ := full_action_degree α hn hg ha
  let : IsFinite (hom f) := hi.1
  let : Flat (hom f) := hi.2.1
  have hp := GroupScheme.kernel_isPullback_scheme (groupHom f)
  let : IsFinite G.X.hom := MorphismProperty.of_isPullback hp hi.1
  obtain ⟨b,hb⟩ := hdiv
  have hz : α b * α a = (fieldFrobenius A) ^ n := by
    rw [← map_mul, mul_comm, ← hb, map_pow, hπ]
  let s := IsLocalRing.closedPoint k
  have hbnd := group_bound G n (kernel_frobenius (α a) (α b) n hz) s
  rw [cotangent_finrank_eq_lie, Scheme.Hom.finrank_of_isPullback _ _ _ _ hp, hd] at hbnd
  refine hbnd.trans (Nat.pow_le_pow_right (pow_pos Nat.card_pos n) ?_)
  let l : Γ(G.Lie, ⊤) →ₗ[Γ(Spec (.of k), ⊤)] Γ(A.Lie, ⊤) := ((GroupScheme.lieMap i).val.app (.op ⊤)).hom
  have him (y : Γ(G.Lie, ⊤)) : l y ∈ LinearMap.range (ρ x) := by
    rw [LinearMap.IsIdempotentElem.range_eq_ker_one_sub he, LinearMap.mem_ker]
    obtain ⟨j,hj⟩ := hx
    obtain ⟨c,hc⟩ := dvd_mul_of_dvd_left hj (1-x)
    have hk : i ≫ groupHom (α ((1-x)^(j+1))).asHom = 1 := by
      apply kernel_mul (f := α a)
      exact ⟨α c, by rw [pow_succ, hc, mul_comm, map_mul]⟩
    have hm : GroupScheme.lieMap i ≫ lieMap (α ((1-x)^(j+1))).asHom = 0 := by
      rw [AbelianScheme.lieMap, ← GroupScheme.lieMap_comp, hk, GroupScheme.lieMap_one]
    have hy : ρ ((1-x)^(j+1)) (l y) = 0 :=
      congrArg (fun t => t.app ⊤ y) hm
    rw [map_pow, map_sub, map_one, he.one_sub.pow_succ_eq] at hy
    exact hy
  exact LinearMap.finrank_le_finrank_of_injective (f := l.codRestrict _ him)
    (fun _ _ h => lieMap_injective i (congrArg Subtype.val h))

end Langlands.AbelianScheme.FrobeniusLieRank
