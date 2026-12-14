import Langlands.Covering.KazhdanPatterson.KPRestrictedHeckeBoundStatement

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.UnitaryOccurrence Filter
open scoped InnerProductSpace RestrictedProduct

namespace RestrictedHecke

private theorem finite_of_submodule_le {R : Type} [Ring R] [Algebra ℂ R] [StarRing R]
    [StarModule ℂ R] (A : StarSubalgebra ℂ R) (M : Submodule ℂ R) [FiniteDimensional ℂ M]
    (hle : A.toSubalgebra.toSubmodule ≤ M) : FiniteDimensional ℂ A := by
  have hf := FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  exact hf

private theorem exists_stable_space {R : Type} [Ring R] [Algebra ℂ R] {ι : Type}
    (T : ι → Set R) (hfin : ∀ i, FiniteDimensional ℂ (Algebra.adjoin ℂ (T i)))
    (hcomm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, Commute a b) (s : Finset ι) :
    ∃ M : Submodule ℂ R, M.FG ∧ 1 ∈ M ∧ ∀ i ∈ s, ∀ a ∈ T i, ∀ x ∈ M, a * x ∈ M := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, Submodule.fg_span_singleton 1, Submodule.mem_span_singleton_self _, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨M, hM, h1, hm⟩ := ih
    let A := Algebra.adjoin ℂ (T i)
    have hA : A.toSubmodule.FG := Module.Finite.iff_fg.mp (hfin i)
    refine ⟨A.toSubmodule * M, hA.mul hM, ?_, ?_⟩
    · simpa only [one_mul] using Submodule.mul_mem_mul
        (show (1 : R) ∈ A.toSubmodule from A.one_mem) h1
    intro j hj a ha x hx
    refine Submodule.mul_induction_on (C := fun t => a * t ∈ A.toSubmodule * M) hx ?_ ?_
    · intro b hb y hy
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [← mul_assoc]
        exact Submodule.mul_mem_mul (A.mul_mem (Algebra.subset_adjoin ha) hb) hy
      · have hji : j ≠ i := fun e => hi (e ▸ hj)
        have hc : Commute a b := Algebra.commute_of_mem_adjoin_of_forall_mem_commute hb
          (hcomm j i hji a ha)
        rw [← mul_assoc, hc.eq, mul_assoc]
        exact Submodule.mul_mem_mul hb (hm j hj a ha y hy)
    · intro x y hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy

private theorem finite_adjoin_of_restriction {U V : Type} [NormedAddCommGroup U]
    [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (j : V →L[ℂ] U) (q : U →L[ℂ] V) (hq : ∀ x, q (j x) = x)
    (A : Subalgebra ℂ (U →L[ℂ] U)) [FiniteDimensional ℂ A] (T : Set (V →L[ℂ] V))
    (hT : ∀ t ∈ T, ∃ a ∈ A, ∀ x, j (t x) = a (j x)) :
    FiniteDimensional ℂ (Algebra.adjoin ℂ T) := by
  let f : A →ₗ[ℂ] (V →L[ℂ] V) :=
    { toFun a := q.comp (a.val.comp j)
      map_add' a b := by ext x; exact map_add q _ _
      map_smul' c a := by ext x; exact map_smul q _ _ }
  have hle : (Algebra.adjoin ℂ T).toSubmodule ≤ f.range := by
    intro t ht
    have H : ∃ a ∈ A, ∀ x, j (t x) = a (j x) := by
      change t ∈ Algebra.adjoin ℂ T at ht
      induction ht using Algebra.adjoin_induction with
      | mem t ht => exact hT t ht
      | algebraMap c => exact ⟨_, A.algebraMap_mem c, fun x => map_smul j c x⟩
      | add s t _ _ hs ht =>
        obtain ⟨a, ha, he⟩ := hs
        obtain ⟨b, hb, he'⟩ := ht
        exact ⟨_, A.add_mem ha hb, fun x => by rw [add_apply, map_add, he, he', add_apply]⟩
      | mul s t _ _ hs ht =>
        obtain ⟨a, ha, he⟩ := hs
        obtain ⟨b, hb, he'⟩ := ht
        refine ⟨_, A.mul_mem ha hb, fun x => ?_⟩
        change j (s (t x)) = a (b (j x))
        rw [he, he']
    obtain ⟨a, ha, he⟩ := H
    refine ⟨⟨a, ha⟩, ContinuousLinearMap.ext fun x => ?_⟩
    change q (a (j x)) = t x
    rw [← he, hq]
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

variable {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : (Πʳ i, [G i, K i]) →* (E →L[ℂ] E)) (hπ : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)

local notation "B" => (Πʳ i, [G i, K i])
local notation "L" => kpProductLevel K
local notation "V" => fixedSpace π L
local notation "e" => RestrictedProduct.mulSingleMonoidHom K
local notation "σ" => fun i => π.comp (RestrictedProduct.mulSingleMonoidHom K i)

private theorem single_mem {i : ι} {g : G i} (hg : g ∈ K i) : e i g ∈ L := by
  intro j
  change RestrictedProduct.mulSingle K i g j ∈ K j
  by_cases h : j = i
  · subst j; simpa using hg
  · rw [RestrictedProduct.mulSingle_eq_of_ne K g h]; exact (K j).one_mem

private theorem single_commute (i : ι) (g : G i) (z : B) (hz : z i = 1) :
    z * e i g = e i g * z := by
  apply RestrictedProduct.ext
  intro j
  change z j * RestrictedProduct.mulSingle K i g j = RestrictedProduct.mulSingle K i g j * z j
  by_cases h : j = i
  · subst j; simp [hz]
  · rw [RestrictedProduct.mulSingle_eq_of_ne K g h, mul_one, one_mul]

omit [CompleteSpace E] in
private theorem single_le (i : ι) : V ≤ fixedSpace ((σ) i) (K i) := by
  intro x hx
  exact mem_fixedSpace.mpr fun k hk => mem_fixedSpace.mp hx _ (single_mem K hk)

private def incl (i : ι) : V →L[ℂ] fixedSpace ((σ) i) (K i) :=
  (fixedSpace π L).subtypeL.codRestrict _ (fun x => single_le K π i x.property)

omit [CompleteSpace E] in
private theorem commute_away (i : ι) (z : B) (hz : z i = 1) (g : G i) :
    π z * (σ) i g = (σ) i g * π z := by
  change π z * π (e i g) = π (e i g) * π z
  rw [← map_mul, ← map_mul, single_commute K i g z hz]

include hπ in
private theorem local_preserves (i : ι) (g : G i) (x : V) :
    (heckeOp ((σ) i) (K i) g (incl K π i x) : E) ∈ V := by
  let y := incl K π i x
  let a := heckeOp ((σ) i) (K i) g
  apply mem_fixedSpace.mpr
  intro k hk
  let z := (e i (k i))⁻¹ * k
  have hz : z i = 1 := by simp [z]
  have hzk : z ∈ L := (L).mul_mem ((L).inv_mem (single_mem K (hk i))) hk
  have hstar : star (π z) = π z⁻¹ := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right, inner_map_left hπ]
  have hzc : ∀ b, star (π z) * (σ) i b = (σ) i b * star (π z) := by
    rw [hstar]; exact commute_away K π i z⁻¹ (by simp [hz])
  let c := cornerOp ((σ) i) (K i) (π z)
  have hval (w : fixedSpace ((σ) i) (K i)) : (c w : E) = π z w :=
    coe_proj_of_mem (mem_fixedSpace_of_commute (commute_away K π i z hz) w.property)
  have hcy : c y = y := Subtype.ext ((hval y).trans (mem_fixedSpace.mp x.property z hzk))
  have hca : a * c = c * a := heckeOp_mul_cornerOp (commute_away K π i z hz) hzc g
  have hfix : π z (a y) = (a y : E) := by
    rw [← hval]
    have he : a (c y) = c (a y) := DFunLike.congr_fun hca y
    rw [← he, hcy]
  change π k (a y) = (a y : E)
  have he : k = e i (k i) * z := by simp [z]
  conv_lhs => rw [he, map_mul]
  change π (e i (k i)) (π z (a y)) = _
  rw [hfix]
  exact mem_fixedSpace.mp (a y).property _ (hk i)

include hπ in
private theorem factor (i : ι) (g : G i) (z : B) (hz : z i = 1) (x : V) :
    heckeOp π L (z * e i g) x = proj π L (π z (heckeOp ((σ) i) (K i) g (incl K π i x))) := by
  apply ext_inner_left ℂ
  intro y
  rw [heckeOp_apply, map_mul]
  change ⟪y, (fixedSpace π L).orthogonalProjectionOnto (π z (π (e i g) x))⟫_ℂ = _
  have he (v : E) : ⟪π z⁻¹ y, v⟫_ℂ = ⟪y.val, π z v⟫_ℂ := by rw [inner_map_left hπ, inv_inv]
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, ← he, ← he]
  have hy : π z⁻¹ y ∈ fixedSpace ((σ) i) (K i) :=
    mem_fixedSpace_of_commute (commute_away K π i z⁻¹ (by simp [hz])) (single_le K π i y.property)
  exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨_, hy⟩ (π (e i g) x)).symm

set_option maxHeartbeats 650000 in
include hπ in
private theorem single_apply (i : ι) (g : G i) (x : V) :
    incl K π i (heckeOp π L (e i g) x) = heckeOp ((σ) i) (K i) g (incl K π i x) := by
  have he := factor K π hπ i g 1 rfl x
  rw [one_mul, map_one, one_apply_eq_self] at he
  rw [he]
  have h := coe_proj_of_mem (π₁ := π) (K := L) (local_preserves K π hπ i g x)
  apply Subtype.ext
  exact h

include hπ in
/-- Compressing translations with disjoint supports separates a single coordinate. -/
theorem heckeOp_mul_single (i : ι) (g : G i) (z : B) (hz : z i = 1) :
    heckeOp π L (z * e i g) = heckeOp π L z * heckeOp π L (e i g) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [factor K π hπ i g z hz x, ← single_apply K π hπ]
  rfl

include hπ in
private theorem generated (D : Subalgebra ℂ (V →L[ℂ] V))
    (hD : ∀ i g, heckeOp π L (e i g) ∈ D) : (heckeAlgebra π L).toSubalgebra ≤ D := by
  apply heckeAlgebra_le hπ
  intro z
  have aux (s : Finset ι) (x : B) (hx : ∀ i ∉ s, x i ∈ K i) : heckeOp π L x ∈ D := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      have hx' : x ∈ L := fun i => hx i (by simp)
      have he : heckeOp π L x = 1 := by
        apply ContinuousLinearMap.ext
        intro v
        rw [heckeOp_apply, mem_fixedSpace.mp v.property x hx', proj_coe]
        rfl
      rw [he]
      exact D.one_mem
    | @insert i s hi ih =>
      let y := x * (e i (x i))⁻¹
      have hy : y i = 1 := by simp [y]
      have hys : ∀ j ∉ s, y j ∈ K j := by
        intro j hj
        by_cases h : j = i
        · subst j; rw [hy]; exact (K i).one_mem
        · simpa [y, RestrictedProduct.mulSingle_eq_of_ne K _ h] using hx j (by simp [h, hj])
      have he := heckeOp_mul_single K π hπ i (x i) y hy
      rw [show y * e i (x i) = x by simp [y]] at he
      rw [he]
      exact D.mul_mem (ih _ hys) (hD _ _)
  exact aux (eventually_cofinite.mp z.eventually).toFinset z fun i hi => by
    by_contra hn
    exact hi (((eventually_cofinite.mp z.eventually).mem_toFinset).mpr hn)

include hπ in
private theorem single_commute_operators (i j : ι) (h : i ≠ j) (g : G i) (k : G j) :
    Commute (heckeOp π L (e i g)) (heckeOp π L (e j k)) := by
  have h1 : e i g j = 1 := RestrictedProduct.mulSingle_eq_of_ne K _ h.symm
  have h2 : e j k i = 1 := RestrictedProduct.mulSingle_eq_of_ne K _ h
  exact ((heckeOp_mul_single K π hπ j k (e i g) h1).symm.trans
    (congrArg (heckeOp π L) (single_commute K j k _ h1))).trans
    (heckeOp_mul_single K π hπ i g (e j k) h2)

set_option maxHeartbeats 600000 in
include hπ in
private theorem finite_restricted
    (hf : ∀ i, FiniteDimensional ℂ (heckeAlgebra ((σ) i) (K i)))
    (hs : ∀ᶠ i in cofinite, ∀ a ∈ heckeAlgebra ((σ) i) (K i), ∃ c : ℂ, a = c • 1) :
    FiniteDimensional ℂ (heckeAlgebra π L) := by
  let T (i : ι) : Set (V →L[ℂ] V) := Set.range fun g => heckeOp π L (e i g)
  have hfin (i : ι) : FiniteDimensional ℂ (Algebra.adjoin ℂ (T i)) := by
    let q := (proj π L).comp (fixedSpace ((σ) i) (K i)).subtypeL
    have hq : ∀ x, q (incl K π i x) = x := fun x => proj_coe x
    refine finite_adjoin_of_restriction (incl K π i) q hq
      (heckeAlgebra ((σ) i) (K i)).toSubalgebra (T i) ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨_, heckeOp_mem g, single_apply K π hπ i g⟩
  have hc : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, Commute a b := by
    rintro i j h _ ⟨g, rfl⟩ _ ⟨k, rfl⟩
    exact single_commute_operators K π hπ i j h g k
  obtain ⟨M, hM, h1, hm⟩ := exists_stable_space T hfin hc (eventually_cofinite.mp hs).toFinset
  let D : Subalgebra ℂ (V →L[ℂ] V) :=
    { carrier := {a | ∀ b ∈ M, a * b ∈ M}
      algebraMap_mem' := fun c b hb => by rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; exact M.smul_mem _ hb
      add_mem' := fun ha hb x hx => by rw [add_mul]; exact M.add_mem (ha x hx) (hb x hx)
      mul_mem' := fun ha hb x hx => by rw [mul_assoc]; exact ha _ (hb x hx) }
  have hD (i : ι) (g : G i) : heckeOp π L (e i g) ∈ D := by
    by_cases hi : i ∈ (eventually_cofinite.mp hs).toFinset
    · exact hm i hi _ ⟨g, rfl⟩
    have hsi : ∀ a ∈ heckeAlgebra ((σ) i) (K i), ∃ c : ℂ, a = c • 1 :=
      Classical.byContradiction fun hn => hi (((eventually_cofinite.mp hs).mem_toFinset).mpr hn)
    obtain ⟨c, he⟩ := hsi _ (heckeOp_mem g)
    have hsc : heckeOp π L (e i g) = c • 1 := by
      apply ContinuousLinearMap.ext
      intro x
      have h := single_apply K π hπ i g x
      rw [he] at h
      have hv := congrArg Subtype.val h
      apply Subtype.ext
      exact hv
    rw [hsc]
    exact D.toSubmodule.smul_mem c (show (1 : V →L[ℂ] V) ∈ D from D.one_mem)
  have hle : (heckeAlgebra π L).toSubalgebra.toSubmodule ≤ M := by
    intro a ha
    have h : ∀ b ∈ M, a * b ∈ M := generated K π hπ D hD ha
    simpa only [mul_one] using h 1 h1
  have : FiniteDimensional ℂ M := Module.Finite.iff_fg.mpr hM
  exact finite_of_submodule_le _ M hle

end RestrictedHecke

/-- The product-level algebra is finite dimensional when each local algebra
is finite dimensional and almost all are scalar. -/
theorem kpRestrictedHeckeBound : KPRestrictedHeckeBoundStatement := by
  intro ι _ G _ K E _ _ _ π hπ _ hf hs
  exact RestrictedHecke.finite_restricted K π hπ hf hs

end Langlands.KazhdanPatterson
