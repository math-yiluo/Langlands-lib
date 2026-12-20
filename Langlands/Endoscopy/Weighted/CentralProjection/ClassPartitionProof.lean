import Langlands.Endoscopy.Weighted.CentralProjection.ClassPartition

/-! # Decomposition over the rational Levi classes -/

namespace Langlands.Endoscopy.Weighted.CentralProjection

open QuotientIntegration MulAction

universe u v w z i k

variable {G : Type u} {H : Type v} [Group G] [Group H]
variable {A : Type w} {B : Type z} [MulAction G A] [MulAction H B]
variable {I : Type i} {J : Type k} {j : H →* G} {M : Subgroup G}
variable {f : B → A} {X : Set A} {Y : Set B} {x : I → A} {y : J → B}

theorem GeneratesModuloCover.factor [j.range.Normal] (gen : GeneratesModuloCover j M) (g : G) :
    ∃ m ∈ M, ∃ h : H, m * j h = g := by
  obtain ⟨T, U, hT, hU, hgen⟩ := gen
  have h : Subgroup.closure ((T : Set G) ∪ U) ≤ M ⊔ j.range := by
    rw [Subgroup.closure_le]
    rintro a (ha | ha)
    · exact (show T ≤ M ⊔ j.range from hT.trans le_sup_left) ha
    · exact (show j.range ≤ M ⊔ j.range from le_sup_right) (hU ha)
  rw [hgen] at h
  obtain ⟨m, hm, _, ⟨b, rfl⟩, heq⟩ := Subgroup.mem_sup_of_normal_right.mp
    (h (Subgroup.mem_top g))
  exact ⟨m, hm, b, heq⟩

private theorem coset_iff (t : A) (a b : G) :
    leftQuotientMap (stabilizer G t) a = leftQuotientMap (stabilizer G t) b ↔
      a⁻¹ • t = b⁻¹ • t := by
  change Quotient.mk _ a = (Quotient.mk _ b : LeftQuotient (stabilizer G t)) ↔ _
  rw [Quotient.eq, QuotientGroup.rightRel_apply, mem_stabilizer_iff, mul_smul,
    eq_inv_smul_iff]

private theorem assignment_exists (hxy : f '' Y = X) (hx : ClassRepresentatives M X x)
    (hy : ClassRepresentatives (M.comap j) Y y) : Nonempty (ClassAssignment M f x y) := by
  have h : ∀ r, ∃ i, ∃ a : M, (a : G)⁻¹ • x i = f (y r) := by
    intro r
    have hmem : f (y r) ∈ X := by
      rw [← hxy]
      exact ⟨y r, (hy.cover _).mpr ⟨r, 1, (M.comap j).one_mem, by simp⟩, rfl⟩
    obtain ⟨i, a, ha, h⟩ := (hx.cover _).mp hmem
    exact ⟨i, ⟨a, ha⟩, h⟩
  choose p a hp using h
  exact ⟨⟨p, a, hp⟩⟩

theorem ClassAssignment.eqn_fiber (D : ClassAssignment M f x y) {i : I} (r : Fiber D.p i) :
    (D.a r.val : G)⁻¹ • x i = f (y r.val) := by
  simpa only [r.property] using D.eqn r.val

private theorem stab_fiber (hf : Function.Injective f) (he : ∀ h b, f (h • b) = j h • f b)
    (D : ClassAssignment M f x y) {i : I} (r : Fiber D.p i) :
    IsStabilizer j (stabilizer G (x i)) (stabilizer H (y r.val)) (D.a r.val) := by
  intro h
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hf.eq_iff, he, mul_smul, mul_smul,
    D.eqn_fiber r]
  conv_rhs => rw [smul_eq_iff_eq_inv_smul, D.eqn_fiber r]

private theorem chart_cover [j.range.Normal] (gen : GeneratesModuloCover j M)
    (he : ∀ h b, f (h • b) = j h • f b) (hxy : f '' Y = X)
    (hx : ClassRepresentatives M X x) (hy : ClassRepresentatives (M.comap j) Y y)
    (D : ClassAssignment M f x y) (i : I)
    (hs : ∀ r : Fiber D.p i,
      IsStabilizer j (stabilizer G (x i)) (stabilizer H (y r.val)) (D.a r.val))
    (q : LeftQuotient (stabilizer G (x i))) : ∃ r, q ∈ Set.range (chart (hs r)) := by
  induction q using Quotient.inductionOn with
  | h g =>
    obtain ⟨m, hm, b, rfl⟩ := gen.factor g
    have hm' : m⁻¹ • x i ∈ X := (hx.cover _).mpr ⟨i, m, hm, rfl⟩
    rw [← hxy] at hm'
    obtain ⟨t, ht, hft⟩ := hm'
    obtain ⟨r, c, hc, rfl⟩ := (hy.cover _).mp ht
    rw [he, ← D.eqn r, map_inv] at hft
    have hc' : j c ∈ M := hc
    have hr : D.p r = i := by
      apply hx.unique _ _ (m * ((j c)⁻¹ * (D.a r : G)⁻¹))
        (M.mul_mem hm (M.mul_mem (M.inv_mem hc') (M.inv_mem (D.a r).property)))
      rw [mul_smul, mul_smul, hft, smul_inv_smul]
    let r' : Fiber D.p i := ⟨r, hr⟩
    refine ⟨r', Quotient.mk _ (c * b), ?_⟩
    apply (coset_iff (x i) (D.a r' * j (c * b)) (m * j b)).mpr
    change ((D.a r : G) * j (c * b))⁻¹ • x i = _
    rw [map_mul, mul_inv_rev, mul_inv_rev, mul_inv_rev, mul_smul, mul_smul,
      mul_smul, ← hft, hr]

private theorem chart_unique (hf : Function.Injective f) (he : ∀ h b, f (h • b) = j h • f b)
    (hy : ClassRepresentatives (M.comap j) Y y) (D : ClassAssignment M f x y) (i : I)
    (hreg : stabilizer G (x i) ≤ M)
    (hs : ∀ r : Fiber D.p i,
      IsStabilizer j (stabilizer G (x i)) (stabilizer H (y r.val)) (D.a r.val))
    (q : LeftQuotient (stabilizer G (x i))) (r s : Fiber D.p i)
    (hr : q ∈ Set.range (chart (hs r))) (hs' : q ∈ Set.range (chart (hs s))) : r = s := by
  obtain ⟨qr, rfl⟩ := hr
  obtain ⟨qs, hq⟩ := hs'
  induction qr using Quotient.inductionOn with
  | h b =>
    induction qs using Quotient.inductionOn with
    | h c =>
      have heq := (coset_iff (x i) (D.a s.val * j c) (D.a r.val * j b)).mp hq
      rw [mul_inv_rev, mul_inv_rev, mul_smul, mul_smul, D.eqn_fiber s, D.eqn_fiber r] at heq
      have hconj : j (c * b⁻¹) • f (y r.val) = f (y s.val) := by
        rw [map_mul, map_inv, mul_smul, ← heq, smul_inv_smul]
      have hmem : (D.a s.val : G) * j (c * b⁻¹) * (D.a r.val : G)⁻¹ ∈ M := by
        apply hreg
        rw [mem_stabilizer_iff, mul_smul, mul_smul, D.eqn_fiber r, hconj,
          ← D.eqn_fiber s, smul_inv_smul]
      have hmem' : c * b⁻¹ ∈ M.comap j := by
        change j (c * b⁻¹) ∈ M
        simpa [mul_assoc] using M.mul_mem (M.inv_mem (D.a s.val).property)
          (M.mul_mem hmem (D.a r.val).property)
      apply Subtype.ext
      apply hy.unique _ _ _ hmem'
      exact hf ((he _ _).trans hconj)

theorem classPartition : ClassPartitionStatement.{u,v,w,z,i,k} := by
  intro G H _ _ A B _ _ I J j _ M gen f hf he X Y hxy x y hx hy hreg
  refine ⟨assignment_exists hxy hx hy, ?_⟩
  intro D i
  let hs := fun r : Fiber D.p i => stab_fiber hf he D r
  refine ⟨hs, ?_⟩
  intro q
  obtain ⟨r, hr⟩ := chart_cover gen he hxy hx hy D i hs q
  exact ⟨r, hr, fun s hs' => chart_unique hf he hy D i (hreg i) hs q s r hs' hr⟩

end Langlands.Endoscopy.Weighted.CentralProjection
