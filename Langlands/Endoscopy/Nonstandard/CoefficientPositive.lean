import Langlands.Endoscopy.Nonstandard.LatticeCoefficient
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.Flat.Basic

/-! # Positivity of the nonstandard coroot coefficient -/

open Submodule

namespace Langlands.Endoscopy.Nonstandard

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Clear denominators on a finite generating set, then intersect with a common subgroup. -/
private theorem finiteRelIndex_fixed_span {s t : Set V} (hs : s.Finite)
    (h : (fun x => ℚ ∙ x) '' s ⊆ (fun x => ℚ ∙ x) '' t) (F : AddSubgroup V) :
    ((span ℤ t).toAddSubgroup ⊓ F).IsFiniteRelIndex ((span ℤ s).toAddSubgroup ⊓ F) := by
  classical
  have clear : ∀ x : s, ∃ d : ℕ, d ≠ 0 ∧ d • x.val ∈ span ℤ t := by
    intro x
    obtain ⟨y, hy, he⟩ := h ⟨x, x.property, rfl⟩
    change ℚ ∙ y = ℚ ∙ x.val at he
    have hx : x.val ∈ ℚ ∙ y := by
      rw [he]
      exact mem_span_singleton_self _
    obtain ⟨q, hq⟩ := mem_span_singleton.mp hx
    refine ⟨q.den, q.den_nz, ?_⟩
    rw [← hq, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Rat.den_mul_eq_num,
      Int.cast_smul_eq_zsmul]
    exact smul_mem _ _ (subset_span hy)
  choose d hd hm using clear
  let := hs.fintype
  let n := ∏ x, d x
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => hd x
  have hmap : (span ℤ s).map (n • LinearMap.id : V →ₗ[ℤ] V) ≤ span ℤ t := by
    apply (map_span_le ..).mpr
    intro x hx
    obtain ⟨k, hk⟩ : d ⟨x, hx⟩ ∣ n := Finset.dvd_prod_of_mem d (Finset.mem_univ _)
    change n • x ∈ span ℤ t
    rw [hk, mul_comm, mul_smul]
    exact (span ℤ t).toAddSubgroup.nsmul_mem (hm ⟨x, hx⟩) k
  have hfg := fg_toAddSubgroup (fg_span (R := ℤ) hs)
  have := AddSubgroup.isFiniteRelIndex_map_nsmulAddMonoidHom_of_fg hfg hn
  have hle : (span ℤ t).toAddSubgroup.IsFiniteRelIndex (span ℤ s).toAddSubgroup := by
    apply AddSubgroup.isFiniteRelIndex_of_le_left
      (H := (span ℤ s).toAddSubgroup.map (nsmulAddMonoidHom n))
    rintro _ ⟨x, hx, rfl⟩
    exact hmap ⟨x, hx, rfl⟩
  exact (AddSubgroup.isFiniteRelIndex_of_le_right _ inf_le_left).inf
    (AddSubgroup.isFiniteRelIndex_of_le_right F inf_le_right)

variable {Γ : Type*} [Group Γ]

/-- Equivariance and injectivity identify integral fixed points with the intersection
of the embedded lattice and the rational fixed space. -/
private theorem map_invariantCoroots (D : BasedDatum) (ρ : Γ →* D.datum.Aut)
    (e : D.YQ ≃ₗ[ℚ] V) (σ : Γ → V ≃ₗ[ℚ] V)
    (he : ∀ γ y, σ γ (e y) = e ((ρ γ).coweightEquiv.symm.baseChange ℤ ℚ _ _ y))
    (S : Set D.I) :
    (invariantCoroots D ρ S).map e.toLinearMap.toAddMonoidHom =
    (span ℤ (e '' D.coroots S)).toAddSubgroup ⊓
      (⨅ γ, (σ γ).toLinearMap.eqLocus LinearMap.id).toAddSubgroup := by
  let f := (e.toLinearMap.restrictScalars ℤ).comp (ratMap D.Y)
  have inj : Function.Injective f :=
    e.injective.comp (Module.Flat.tensorProduct_mk_injective ℤ D.Y ℚ)
  have hf (γ : Γ) (y : D.Y) : σ γ (f y) = f ((ρ γ).coweightEquiv.symm y) := by
    change σ γ (e (ratMap D.Y y)) = e (ratMap D.Y _)
    rw [he]
    exact congrArg e (LinearEquiv.baseChange_tmul ℤ ℚ _ _ 1 y)
  have hspan : span ℤ (e '' D.coroots S) = (span ℤ (D.datum.coroot '' S)).map f := by
    rw [map_span, BasedDatum.coroots, Set.image_image, Set.image_image]
    rfl
  rw [hspan]
  ext z
  constructor
  · rintro ⟨_, ⟨y, ⟨hy, hfix⟩, rfl⟩, rfl⟩
    refine ⟨⟨y, hy, rfl⟩, (mem_iInf _).mpr fun γ => ?_⟩
    change σ γ (f y) = f y
    rw [hf]
    exact congrArg f ((mem_iInf _).mp hfix γ)
  · rintro ⟨⟨y, hy, rfl⟩, hfix⟩
    refine ⟨ratMap D.Y y, ⟨y, ⟨hy, (mem_iInf _).mpr fun γ => ?_⟩, rfl⟩, rfl⟩
    apply inj
    exact (hf γ y).symm.trans ((mem_iInf _).mp hfix γ)

variable [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B}

/-- Matching coroot lines suffice for commensurability after taking invariants. -/
theorem CommonAction.commensurable_transported (ρ : CommonAction ψ Γ)
    {S : Set A.I} {T : Set B.I} (h : CarriesLines ψ.push (A.coroots S) (B.coroots T)) :
    (invariantCoroots B ρ.second T).Commensurable (ρ.transported S) := by
  let σ := fun γ => (ρ.second γ).coweightEquiv.symm.baseChange ℤ ℚ _ _
  have hB := map_invariantCoroots B ρ.second (LinearEquiv.refl ℚ _) σ (fun _ _ => rfl) T
  have hA := map_invariantCoroots A ρ.first ψ.push σ (fun γ => (ρ.compat γ).2.2.2) S
  change (invariantCoroots B ρ.second T).map (AddMonoidHom.id _) =
    (span ℤ (id '' B.coroots T)).toAddSubgroup ⊓ _ at hB
  rw [AddSubgroup.map_id, Set.image_id] at hB
  rw [CommonAction.transported, hA, hB]
  have he : (fun x => ℚ ∙ x) '' (ψ.push '' A.coroots S) = (fun x => ℚ ∙ x) '' B.coroots T := by
    rw [Set.image_image]
    exact h
  have hs : (ψ.push '' A.coroots S).Finite := ((Set.toFinite S).image _).image _
  have ht : (B.coroots T).Finite := (Set.toFinite T).image _
  exact ⟨finiteRelIndex_fixed_span hs he.le _, finiteRelIndex_fixed_span ht he.ge _⟩

private theorem relativeIndex_pos_of_commensurable {G : Type*} [AddCommGroup G]
    {U W : AddSubgroup G} (h : U.Commensurable W) : 0 < relativeIndex U W :=
  div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.2.relIndex_ne_zero))
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.1.relIndex_ne_zero))

/-- The ambient and Levi indices are ratios of positive finite indices. -/
theorem coefficientPositive {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] (ρ : CommonAction ψ Γ) (M : LeviPair ρ) :
    CoefficientPositiveStatement ρ M := by
  have hG := ρ.commensurable_transported ψ.coroots
  have hM := ρ.commensurable_transported M.coroots
  exact ⟨hG, hM, div_pos (relativeIndex_pos_of_commensurable hG)
    (relativeIndex_pos_of_commensurable hM)⟩

end Langlands.Endoscopy.Nonstandard
