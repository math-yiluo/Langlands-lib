import Langlands.Representation.RealReductive.VoganLieEstimate

/-! # The largest invariant subspace with the grading bound -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe k r q u v
variable {Q : Type q} [LieRing Q] [LieAlgebra ℂ Q] {L : Type u} [LieRing L] [LieAlgebra ℂ L]
  {j : Q →ₗ⁅ℂ⁆ L} {V : Type v} [AddCommGroup V] [Module ℂ V]
  {τ : Q →ₗ⁅ℂ⁆ Module.End ℂ V} {D : Submodule ℂ V}

private theorem map_eq_iff {T : Module.End ℂ V} [FiniteDimensional ℂ D]
    (hs : ∀ v ∈ D, T v ∈ D) : D.map T = D ↔ ∀ v ∈ D, T v = 0 → v = 0 := by
  let F := T.restrict hs
  have he : D.map T = D ↔ Function.Surjective F := by
    constructor
    · intro h w
      obtain ⟨v,hv,hvw⟩ := show w.val ∈ D.map T by rw [h]; exact w.property
      exact ⟨⟨v,hv⟩,Subtype.ext hvw⟩
    · intro h
      refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (fun v hv => hs v hv)) ?_
      intro w hw
      obtain ⟨v,hv⟩ := h ⟨w,hw⟩
      exact ⟨v,v.property,congrArg Subtype.val hv⟩
  rw [he,← LinearMap.injective_iff_surjective]
  constructor
  · intro h v hv he
    have hz : F ⟨v,hv⟩ = F 0 := by rw [map_zero]; exact Subtype.ext he
    exact congrArg Subtype.val (h hz)
  · intro h v w he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply h _ (D.sub_mem v.property w.property)
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val he

/-- In a locally finite representation, sums of invariant subspaces with
the grading bound still satisfy it. -/
theorem HasGradingBound.iSup (hl : LocallyFinite τ) {I : Type*} (A : I → Submodule ℂ V)
    (hs : ∀ i (x : Q), ∀ v ∈ A i, τ x v ∈ A i) (h : ∀ i, HasGradingBound.{k,r} j τ (A i)) :
    HasGradingBound.{k,r} j τ (⨆ i, A i) := by
  intro x hd _ _ _ _ hq _ _ _ _ hL v hv hn z he
  by_contra! hz
  let T := τ x - z • (1 : Module.End ℂ V)
  have ht (w : V) : T w = 0 ↔ τ x w = z • w := sub_eq_zero
  have hp : ∃ E : Submodule ℂ V, FiniteDimensional ℂ E ∧ v ∈ E ∧ E.map T = E := by
    refine Submodule.iSup_induction (motive := fun w => ∃ E : Submodule ℂ V,
      FiniteDimensional ℂ E ∧ w ∈ E ∧ E.map T = E) A hv ?_ ?_ ?_
    · intro i w hw
      obtain ⟨F,hF,hw',hf⟩ := hl w
      let E := F ⊓ A i
      let _ : FiniteDimensional ℂ E := Submodule.finiteDimensional_of_le (show E ≤ F from inf_le_left)
      have hT (y) (hy : y ∈ E) : T y ∈ E :=
        E.sub_mem ⟨hf x y hy.1,hs i x y hy.2⟩ (E.smul_mem z hy)
      refine ⟨E,inferInstance,⟨hw',hw⟩,(map_eq_iff hT).mpr ?_⟩
      intro y hy heq
      by_contra hne
      exact hz.not_ge (h i x hd hq hL y hy.2 hne z ((ht y).mp heq))
    · exact ⟨⊥,inferInstance,Submodule.zero_mem _,Submodule.map_bot T⟩
    · rintro y w ⟨E,hE,hy,h1⟩ ⟨F,hF,hw,h2⟩
      exact ⟨E ⊔ F,inferInstance,Submodule.mem_sup.mpr ⟨y,hy,w,hw,rfl⟩,by
        rw [Submodule.map_sup,h1,h2]⟩
  obtain ⟨E,hE,hm,hT⟩ := hp
  have hs' (w) (hw : w ∈ E) : T w ∈ E := hT ▸ (show T w ∈ E.map T from ⟨w,hw,rfl⟩)
  exact hn ((map_eq_iff hs').mp hT v hm ((ht v).mpr he))

/-- The sum of all invariant subspaces satisfying the grading bound. -/
def gradingSubspace (j : Q →ₗ⁅ℂ⁆ L) (τ : Q →ₗ⁅ℂ⁆ Module.End ℂ V) : Submodule ℂ V :=
  ⨆ D : {D : Submodule ℂ V // (∀ x, ∀ v ∈ D, τ x v ∈ D) ∧ HasGradingBound.{k,r} j τ D}, D.val

theorem HasGradingBound.le (h : HasGradingBound.{k,r} j τ D)
    (hs : ∀ x, ∀ v ∈ D, τ x v ∈ D) : D ≤ gradingSubspace.{k,r} j τ :=
  le_iSup (fun D : {D : Submodule ℂ V // (∀ x, ∀ v ∈ D, τ x v ∈ D) ∧
    HasGradingBound.{k,r} j τ D} => D.val) ⟨D,hs,h⟩

theorem gradingSubspace_bound (hl : LocallyFinite τ) :
    HasGradingBound.{k,r} j τ (gradingSubspace.{k,r} j τ) :=
  HasGradingBound.iSup hl _ (fun D => D.property.1) (fun D => D.property.2)

theorem gradingSubspace_stable (x : Q) {v : V} (hv : v ∈ gradingSubspace.{k,r} j τ) :
    τ x v ∈ gradingSubspace.{k,r} j τ := by
  unfold gradingSubspace at hv
  refine Submodule.iSup_induction (motive := fun v => τ x v ∈ gradingSubspace.{k,r} j τ)
    _ hv ?_ (by rw [map_zero]; exact Submodule.zero_mem _) ?_
  · intro D w hw
    exact D.property.2.le D.property.1 (D.property.1 x w hw)
  · intro y w hy hw
    rw [map_add]
    exact Submodule.add_mem _ hy hw

theorem IsRealAdBasis.map {x : Q} {I : Type*} {b : Module.Basis I ℂ Q} {d : I → ℝ}
    (h : IsRealAdBasis x b d) (a : Q ≃ₗ⁅ℂ⁆ Q) : IsRealAdBasis (a x) (b.map a.toLinearEquiv) d := by
  intro i
  change ⁅a x,a (b i)⁆ = (d i : ℂ) • a (b i)
  rw [← LieEquiv.map_lie,h,map_smul]

/-- Compatible automorphisms of the inclusion and representation preserve
the sum, without any connectedness hypothesis. -/
theorem gradingSubspace_map (a : Q ≃ₗ⁅ℂ⁆ Q) (b : L ≃ₗ⁅ℂ⁆ L) (e : V ≃ₗ[ℂ] V)
    (hab : ∀ x, b (j x) = j (a x)) (he : ∀ x w, e (τ x w) = τ (a x) (e w))
    (hl : LocallyFinite τ) {v : V} (hv : v ∈ gradingSubspace.{k,r} j τ) :
    e v ∈ gradingSubspace.{k,r} j τ := by
  let E := (gradingSubspace.{k,r} j τ).map e.toLinearMap
  have hs : ∀ x, ∀ w ∈ E, τ x w ∈ E := by
    rintro x _ ⟨w,hw,rfl⟩
    exact ⟨_,gradingSubspace_stable (a.symm x) hw,by rw [LinearEquiv.coe_coe,he,a.apply_symm_apply]⟩
  have hb : HasGradingBound.{k,r} j τ E := by
    rintro x hd _ _ _ _ hq _ _ _ _ hL _ ⟨w,hw,rfl⟩ hn z hz
    have hj : b.symm (j x) = j (a.symm x) := b.injective (by
      change b (b.symm (j x)) = b (j (a.symm x))
      rw [b.apply_symm_apply,hab,a.apply_symm_apply])
    have hd' : j (a.symm x) ∈ derivedSeries ℂ L 1 := by
      rw [← hj]
      apply LieIdeal.derivedSeries_map_le (f := b.symm.toLieHom) 1
      exact LieIdeal.mem_map (f := b.symm.toLieHom) hd
    have hL' := hL.map b.symm
    rw [hj] at hL'
    apply gradingSubspace_bound hl _ hd' (hq.map a.symm) hL' w hw
      (fun h => hn (by rw [h,map_zero])) z
    apply e.injective
    rw [he,a.apply_symm_apply,map_smul]
    exact hz
  exact hb.le hs (show e v ∈ E from ⟨v,hv,rfl⟩)

end Langlands.RealReductive.VoganLieResolution
