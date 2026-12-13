import Langlands.BaseChange.Unitary.PrincipalSeriesLevelExtension

/-! # Generation of principal series by cuts of the spherical vector -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.PrincipalSeries.BorelData

open scoped Classical

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G] {B : BorelData G}
  (χ : B.UnramifiedCharacter) (hB : B.IsIwasawa)

/-- The spherical section cut down to the double coset of the identity. -/
def levelCut (J : OpenSubgroup G) (hJ : J ≤ B.level.openSubgroup) : B.principalSeries χ :=
  levelSection χ hB J hJ (fun t => if DoubleCoset.mk B.borel.P J.toSubgroup 1 = t then 1 else 0)

theorem eval_levelCut (J : OpenSubgroup G) (hJ : J ≤ B.level.openSubgroup)
    (x : G) (hx : x ∈ B.level.subgroup) :
    B.eval χ (levelCut χ hB J hJ) x =
      if DoubleCoset.mk B.borel.P J.toSubgroup 1 = DoubleCoset.mk B.borel.P J.toSubgroup x
        then 1 else 0 := eval_levelSection χ hB J hJ _ x hx

/-- Evaluation at a point as a linear functional. -/
def evalAt (x : G) : B.principalSeries χ →ₗ[ℂ] ℂ where
  toFun f := B.eval χ f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hB in
theorem eval_level_doubleCoset (J : OpenSubgroup G) (hJ : J ≤ B.level.openSubgroup)
    (f : B.principalSeries χ) (hf : ∀ k ∈ J, ∀ x, B.eval χ f (x * k) = B.eval χ f x)
    (x y : B.level.subgroup) (he : DoubleCoset.mk B.borel.P J.toSubgroup x.val =
      DoubleCoset.mk B.borel.P J.toSubgroup y.val) : B.eval χ f y = B.eval χ f x := by
  obtain ⟨p,hp,k,hk,hy⟩ := DoubleCoset.eq.mp he
  have hpK : p ∈ B.level.subgroup := by
    rw [show p = y.val * k⁻¹ * x.val⁻¹ by rw [hy]; group]
    exact mul_mem (mul_mem y.property (inv_mem (hJ hk))) (inv_mem x.property)
  rw [hy, hf _ hk]
  exact (eval_borel_mul χ f ⟨p, hp⟩ x).trans (by
    rw [sphericalCharacter_eq_one _ (hB.projection_mem _ hpK), Units.val_one, one_mul])

theorem exists_translated_levelCut (J : OpenSubgroup G) (hJ : J ≤ B.level.openSubgroup)
    (x : B.level.subgroup) :
    ∃ (H : OpenSubgroup G) (hH : H ≤ B.level.openSubgroup), ∀ y : B.level.subgroup,
      B.eval χ (levelCut χ hB H hH) (y.val * x.val⁻¹) =
        if DoubleCoset.mk B.borel.P J.toSubgroup x.val = DoubleCoset.mk B.borel.P J.toSubgroup y.val
          then 1 else 0 := by
  let H := J.comap (MulAut.conj x.val⁻¹).toMonoidHom (by
    change Continuous (fun z : G => x.val⁻¹ * z * (x.val⁻¹)⁻¹)
    fun_prop)
  have hmem (z : G) : z ∈ H ↔ x.val⁻¹ * z * x.val ∈ J := by
    change x.val⁻¹ * z * (x.val⁻¹)⁻¹ ∈ J ↔ _
    rw [inv_inv]
  have hH : H ≤ B.level.openSubgroup := by
    intro z hz
    have ht : x.val⁻¹ * z * x.val ∈ B.level.subgroup := hJ ((hmem z).mp hz)
    have he := mul_mem (mul_mem x.property ht) (inv_mem x.property)
    change z ∈ B.level.subgroup
    simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using he
  refine ⟨H, hH, fun y => ?_⟩
  rw [eval_levelCut _ _ _ _ _ (mul_mem y.property (inv_mem x.property))]
  congr 1
  apply propext
  rw [DoubleCoset.eq, DoubleCoset.eq]
  constructor
  · rintro ⟨p,hp,k,hk,hy⟩
    exact ⟨p,hp,_,(hmem k).mp hk,by rw [mul_one] at hy; rw [show y.val = p * k * x.val by rw [← hy]; group]; group⟩
  · rintro ⟨p,hp,k,hk,hy⟩
    change k ∈ J at hk
    exact ⟨p,hp,x.val * k * x.val⁻¹,(hmem _).mpr (by simpa only [← mul_assoc, inv_mul_cancel,
      one_mul, inv_mul_cancel_right] using hk),by rw [hy]; group⟩

include hB in
theorem zero_of_levelCuts {W : SmoothRep.{0,u,u} ℂ G}
    (q : (B.principalSeries χ).representation.IntertwiningMap W.representation)
    (hq : ∀ (J : OpenSubgroup G) (hJ : J ≤ B.level.openSubgroup), q (levelCut χ hB J hJ) = 0)
    (f : B.principalSeries χ) : q f = 0 := by
  obtain ⟨J₀, hf₀⟩ := B.exists_openSubgroup_eval χ f
  let J := J₀ ⊓ B.level.openSubgroup
  have hJ : J ≤ B.level.openSubgroup := inf_le_right
  let c := fun x : B.level.subgroup => DoubleCoset.mk B.borel.P J.toSubgroup x.val
  have hc : IsLocallyConstant c := by
    refine (IsLocallyConstant.iff_exists_open _).mpr fun x =>
      ⟨{y : B.level.subgroup | x.val⁻¹ * y.val ∈ J}, J.isOpen.preimage
        (continuous_const.mul continuous_subtype_val), by simp, fun y hy => ?_⟩
    exact (DoubleCoset.eq.mpr ⟨1,one_mem _,_,hy, by simp⟩).symm
  let : CompactSpace B.level.subgroup := isCompact_iff_compactSpace.mp B.level.isCompact
  let := hc.range_finite.fintype
  choose r hr using (fun i : Set.range c => i.property)
  choose H hH hval using exists_translated_levelCut χ hB J hJ
  let v := fun i : Set.range c => B.eval χ f (r i) • (B.principalSeries χ).representation
    (r i).val⁻¹ (levelCut χ hB (H (r i)) (hH (r i)))
  have hsum : f = ∑ i, v i := by
    apply eval_eq_of_level _ hB
    intro y hy
    let j : Set.range c := ⟨c ⟨y,hy⟩, ⟨⟨y,hy⟩,rfl⟩⟩
    have hv (i : Set.range c) : evalAt χ y (v i) = B.eval χ f (r i) *
        (if i.val = j.val then 1 else 0) := by
      change B.eval χ f (r i) * B.eval χ (levelCut χ hB _ (hH (r i))) (y * (r i).val⁻¹) = _
      rw [hval (r i) ⟨y,hy⟩, ← hr i]
    change _ = evalAt χ y (∑ i, v i)
    rw [map_sum, Finset.sum_eq_single j, hv, ite_eq_left rfl, mul_one]
    · exact eval_level_doubleCoset χ hB J hJ f (fun k hk => hf₀ k hk.1) (r j) ⟨y,hy⟩ (hr j)
    · intro i _ hi
      rw [hv, ite_eq_right (fun h => hi (Subtype.ext h)), mul_zero]
    · simp
  rw [hsum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  dsimp only [v]
  rw [map_smul, q.isIntertwining, hq, map_zero, smul_zero]

end Langlands.BaseChange.Unitary.PrincipalSeries.BorelData
