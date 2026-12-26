import Langlands.Stabilization.Local.Weighted.Expansions.RootRestriction
import Langlands.Stabilization.Local.Weighted.Expansions.LatticeLawsProof

/-! # Restricting a root system by a lattice of characters -/

noncomputable section
open Classical Langlands.GMFamily Submodule
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u

namespace Restriction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R Q : Finset E} {a : Submodule ℝ E} {I : Type} [Fintype I]
  {χ : a → I → ℤ} {J : Submodule ℤ (I → ℤ)}

private def realize (e : (I → ℝ) ≃ₗ[ℝ] a) : (I → ℤ) →+ a where
  toFun β := e (fun i => (β i : ℝ))
  map_zero' := by simp; rfl
  map_add' x y := by
    rw [← map_add]
    congr 1
    ext i
    simp

omit [FiniteDimensional ℝ E] [Fintype I] in
private lemma injective (e : (I → ℝ) ≃ₗ[ℝ] a) : Function.Injective (realize e) := by
  intro β γ h
  have he : (fun i => (β i : ℝ)) = fun i => (γ i : ℝ) := e.injective h
  ext i
  exact Int.cast_injective (congrFun he i)

private lemma cut_levi (ha : IsLeviSpace R a) (hs : Q ⊆ R)
    (hz : ∀ r ∈ R, restrictedRoot a r = 0 → r ∈ Q) : IsLeviSpace Q a := by
  obtain ⟨p,hp⟩ := ha
  refine ⟨p, le_antisymm ?_ ?_⟩
  · intro y hy
    rw [hp, mem_leviSpaceOf_iff] at hy
    exact mem_leviSpaceOf_iff.mpr fun x hx => hy x (hs hx)
  · intro y hy
    rw [hp, mem_leviSpaceOf_iff]
    exact fun x hx h => mem_leviSpaceOf_iff.mp hy x
      (hz x hx (restrictedRoot_eq_zero_of_pairing_eq_zero hp hx h)) h

private lemma cut_roots :
    ((restrictedRoots a (absoluteRootsIn R (χ ∘ restrictedRoot a) J)).erase 0).image χ =
      rootsIn (((restrictedRoots a R).erase 0).image χ) J := by
  ext β
  simp only [rootsIn, absoluteRootsIn, restrictedRoots, Finset.mem_filter, Finset.mem_image,
    Finset.mem_erase, Function.comp_apply]
  constructor
  · rintro ⟨_,⟨h0,⟨r,⟨hr,hJ⟩,rfl⟩⟩,rfl⟩
    exact ⟨⟨_,⟨h0,r,hr,rfl⟩,rfl⟩,hJ⟩
  · rintro ⟨⟨_,⟨h0,r,hr,rfl⟩,rfl⟩,hJ⟩
    exact ⟨_,⟨h0,r,⟨hr,hJ⟩,rfl⟩,rfl⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I] in
private lemma cut_image {res : E → I → ℤ} {w : E → E} (hw : R.image w = R)
    (he : ∀ r ∈ R, res (w r) = res r) :
    (absoluteRootsIn R res J).image w = absoluteRootsIn R res J := by
  ext r
  simp only [absoluteRootsIn, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x,⟨hx,hJ⟩,rfl⟩
    exact ⟨hw ▸ Finset.mem_image_of_mem w hx, he x hx ▸ hJ⟩
  · rintro ⟨hr,hJ⟩
    rw [← hw] at hr
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨x,⟨hx,he x hx ▸ hJ⟩,rfl⟩

private lemma cut_center (hs : Q ⊆ R) (ha : IsLeviSpace Q a) (e : (I → ℝ) ≃ₗ[ℝ] a)
    (hχ : ∀ r ∈ Q, realize e (χ (restrictedRoot a r)) = restrictedRoot a r)
    (hJ : J ∈ classes (((restrictedRoots a Q).erase 0).image χ)
      (Module.finrank ℝ a - Module.finrank ℝ (centralSpace R))) :
    centralSpace Q = centralSpace R := by
  have hz : centralSpace Q ≤ a := by
    obtain ⟨p,hp⟩ := ha
    rw [hp]
    exact centralSpace_le_leviSpaceOf p
  have hi : centralSpace R ≤ centralSpace Q := by
    simp only [centralSpace, le_iInf_iff]
    exact fun r hr => iInf₂_le r (hs hr)
  symm
  apply Submodule.eq_of_le_of_finrank_le hi
  obtain ⟨β,hβ,-⟩ := mem_classes.mp hJ
  let v := fun i => (realize e (β i) : E)
  have hv : LinearIndependent ℝ v :=
    (hβ.2.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)).map'
      a.subtype (Submodule.ker_subtype a)
  have hspan : span ℝ (Set.range v) ≤ a ⊓ (centralSpace Q)ᗮ := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨(realize e (β i)).prop, ?_⟩
    obtain ⟨α,hα,he⟩ := Finset.mem_image.mp (hβ.1 i)
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hα).2
    dsimp only [v]
    rw [← he, hχ r hr]
    intro y hy
    rw [real_inner_comm, inner_restrictedRoot (hz hy)]
    simp only [centralSpace, mem_iInf, mem_orthogonal_singleton_iff_inner_right] at hy
    exact hy r hr
  have hdim := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hv, Fintype.card_fin] at hdim
  have hadd := Submodule.finrank_add_inf_finrank_orthogonal hz
  rw [inf_comm] at hadd
  omega

end Restriction
open Restriction

/-- The roots whose restricted character lies in the lattice form a closed root
subsystem with the same Levi flat; its common kernel is unchanged for a class of
full rank. -/
theorem rootRestriction : RootRestrictionStatement.{u} := by
  intro E _ _ _ R a hR ha I _ χ e res S n hχ J Q
  have he (r) (hr : r ∈ R) : realize e (res r) = restrictedRoot a r := hχ r hr
  have mem (r) : r ∈ Q ↔ r ∈ R ∧ res r ∈ J := Finset.mem_filter
  have hs : Q ⊆ R := fun r hr => ((mem r).mp hr).1
  have hj (r) (hr : r ∈ Q) := ((mem r).mp hr).2
  have hz : ∀ r ∈ R, restrictedRoot a r = 0 → r ∈ Q := by
    intro r hr hr0
    have h : res r = 0 := injective e ((he r hr).trans (hr0.trans (map_zero _).symm))
    exact (mem r).mpr ⟨hr,h ▸ J.zero_mem⟩
  have hq := cut_levi ha hs hz
  have hS : ((restrictedRoots a Q).erase 0).image χ = rootsIn S J := cut_roots
  refine ⟨hs, ⟨fun h => hR.1 (hs h), ?_, fun x hx y hy => hR.2.2 x (hs hx) y (hs hy)⟩,
    ?_, hz, hq, hS, ?_, ?_⟩
  · intro x hx y hy
    have hr := hR.2.1 x (hs hx) y (hs hy)
    obtain ⟨k,hk⟩ := hR.2.2 x (hs hx) y (hs hy)
    refine (mem _).mpr ⟨hr, ?_⟩
    have heq : res (y - (2 * ⟪y,x⟫ / ⟪x,x⟫) • x) = res y - k • res x := by
      apply injective e
      rw [he _ hr, map_sub, map_zsmul, he x (hs hx), he y (hs hy), hk,
        Int.cast_smul_eq_zsmul ℝ, restrictedRoot, map_sub, map_zsmul]
      rfl
    rw [heq]
    exact J.sub_mem (hj y hy) (J.smul_mem k (hj x hx))
  · intro x hx y hy hr
    refine (mem _).mpr ⟨hr, ?_⟩
    have heq : res (x + y) = res x + res y := by
      apply injective e
      rw [he _ hr, map_add, he x (hs hx), he y (hs hy), restrictedRoot, map_add]
      rfl
    rw [heq]
    exact J.add_mem (hj x hx) (hj y hy)
  · intro w hw hp
    exact cut_image (res := res) hw fun r hr => congrArg χ (hp r hr)
  · intro hJ
    apply cut_center (χ := χ) (J := J) hs hq e (fun r hr => he r (hs hr))
    rw [hS]
    exact mem_classes_rootsIn.mpr ⟨hJ,le_rfl⟩

end Langlands.Stabilization.Local.Weighted.Expansions
