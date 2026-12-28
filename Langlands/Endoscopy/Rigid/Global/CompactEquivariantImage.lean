import Langlands.Endoscopy.Rigid.Global.FiniteClassCriterion

/-! # Compact images of equivariant lattice maps

Consider a homomorphism of topological groups with discrete kernel. If the
values of a lattice map in the quotient have compact sets of representatives,
then the condition that the map admit an equivariant lift is closed. It is
enough to test equivariance on a finite basis and finitely many operators.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.LevelFirst

universe u v w w' t t'

variable {G : Type u} [Group G] {L : Type v} [AddCommGroup L]
  {J : Type w} [CommGroup J] {C : Type w'} [CommGroup C]
  {I : Type t} [Fintype I] {R : Type t'}

section Basis

variable (b : Module.Basis I ℤ L)

/-- Extend values on an integral basis to the full lattice. -/
def basisProduct (a : I → J) (x : L) : J := ∏ i, a i ^ (b.repr x i)

theorem basisProduct_apply (a : I → J) (i : I) : basisProduct b a (b i) = a i := by
  classical
  rw [basisProduct, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    rw [Module.Basis.repr_self_apply, ite_eq_right (Ne.symm hj), zpow_zero]
  · simp

theorem basisProduct_zero (a : I → J) : basisProduct b a 0 = 1 := by
  simp [basisProduct]

theorem basisProduct_add (a : I → J) (x y : L) :
    basisProduct b a (x + y) = basisProduct b a x * basisProduct b a y := by
  simp [basisProduct, zpow_add, Finset.prod_mul_distrib]

theorem basisProduct_div (a c : I → J) (x : L) :
    basisProduct b (a / c) x = basisProduct b a x / basisProduct b c x := by
  simp only [basisProduct, Pi.div_apply, div_zpow, Finset.prod_div_distrib]

theorem map_basisProduct (π : J →* C) (a : I → J) (x : L) :
    π (basisProduct b a x) = basisProduct b (π ∘ a) x := by
  simp only [basisProduct, map_prod, map_zpow, Function.comp_apply]

omit [Fintype I] in
private theorem basis_ext {f h : L → J} (f0 : f 0 = 1) (h0 : h 0 = 1)
    (fa : ∀ x y, f (x + y) = f x * f y) (ha : ∀ x y, h (x + y) = h x * h y)
    (e : ∀ i, f (b i) = h (b i)) : f = h := by
  let m (p : L → J) (p0 : p 0 = 1) (pa : ∀ x y, p (x + y) = p x * p y) : L →+ Additive J :=
    { toFun x := Additive.ofMul (p x)
      map_zero' := congrArg Additive.ofMul p0
      map_add' x y := congrArg Additive.ofMul (pa x y) }
  have he : (m f f0 fa).toIntLinearMap = (m h h0 ha).toIntLinearMap :=
    b.ext fun i => congrArg Additive.ofMul (e i)
  exact funext fun x => congrArg Additive.toMul (LinearMap.congr_fun he x)

theorem basisProduct_eval {A : G →* Module.End ℤ L} {B : G → J →* J} (p : equivMaps A B) :
    basisProduct b (p.val ∘ b) = p.val :=
  basis_ext b (basisProduct_zero _ _) (equivMaps.zero p) (basisProduct_add _ _)
    (equivMaps.add p) (basisProduct_apply _ _)

theorem continuous_basisProduct [TopologicalSpace J] [IsTopologicalGroup J] (x : L) :
    Continuous (fun a : I → J => basisProduct b a x) := by
  unfold basisProduct
  exact continuous_finsetProd _ fun i _ => (continuous_apply i).zpow _

end Basis

section Equivariance

variable (b : Module.Basis I ℤ L) (A : G →* Module.End ℤ L) (B : G → J →* J) (r : R → G)

/-- Discrepancy between the two actions on each basis vector for the selected operators. -/
def discrepancy (a : I → J) (k : R × I) : J :=
  basisProduct b a (A (r k.1) (b k.2)) / B (r k.1) (a k.2)

theorem discrepancy_div (a c : I → J) :
    discrepancy b A B r (a / c) = discrepancy b A B r a / discrepancy b A B r c := by
  funext k
  simp only [discrepancy, basisProduct_div, Pi.div_apply, map_div, div_div_div_comm]

theorem discrepancy_eq_one_iff
    (hr : ∀ g, ∃ s, A g = A (r s) ∧ B g = B (r s)) (a : I → J) :
    discrepancy b A B r a = 1 ↔ basisProduct b a ∈ equivMaps A B := by
  constructor
  · intro e
    refine ⟨basisProduct_zero _ _, basisProduct_add _ _, fun g => ?_⟩
    obtain ⟨s, hA, hB⟩ := hr g
    rw [hA, hB]
    apply funext_iff.mp
    apply basis_ext b
    · simp [basisProduct_zero]
    · simp [basisProduct_zero]
    · simp [basisProduct_add]
    · simp [basisProduct_add]
    · intro i
      simp only [basisProduct_apply]
      exact div_eq_one.mp (congrFun e (s, i))
  · intro h
    funext k
    have he := equivMaps.act (⟨_, h⟩ : equivMaps A B) (r k.1) (b k.2)
    change basisProduct b a _ = B _ (basisProduct b a (b k.2)) at he
    rw [basisProduct_apply] at he
    exact div_eq_one.mpr he

theorem continuous_discrepancy [TopologicalSpace J] [IsTopologicalGroup J]
    (hc : ∀ g, Continuous (B g)) : Continuous (discrepancy b A B r) :=
  continuous_pi fun k => (continuous_basisProduct b _).div'
    ((hc (r k.1)).comp (continuous_apply k.2))

variable (π : J →* C)

private theorem discrepancy_criterion
    (hr : ∀ g, ∃ s, A g = A (r s) ∧ B g = B (r s)) (a : I → J) :
    (∃ p : equivMaps A B, ∀ i, π (p.val (b i)) = π (a i)) ↔
      discrepancy b A B r a ∈ discrepancy b A B r '' {z : I → J | ∀ i, π (z i) = 1} := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨a / (p.val ∘ b), fun i => ?_, ?_⟩
    · rw [Pi.div_apply, Function.comp_apply, map_div, hp, div_self']
    · have e := (discrepancy_eq_one_iff b A B r hr (p.val ∘ b)).mpr
        (by rw [basisProduct_eval]; exact p.property)
      rw [discrepancy_div, e, div_one]
  · rintro ⟨z, hz, e⟩
    have hm := (discrepancy_eq_one_iff b A B r hr (a / z)).mp
      (by rw [discrepancy_div, e, div_self'])
    refine ⟨⟨_, hm⟩, fun i => ?_⟩
    change π (basisProduct b (a / z) (b i)) = _
    rw [basisProduct_apply, Pi.div_apply, map_div, hz i, div_one]

end Equivariance

section Compact

variable (A : G →* Module.End ℤ L) (B : G → J →* J) (π : J →* C) (N : Subgroup C)

/-- Project the values of an equivariant map to the quotient group. -/
def mapValues : equivMaps A B →* (L → C) where
  toFun p := π ∘ p.val
  map_one' := funext fun _ => map_one π
  map_mul' p q := funext fun x => map_mul π (p.val x) (q.val x)

/-- Maps with values in `N` admitting equivariant lifts through `π`. -/
def equivImage : Subgroup (L → C) where
  carrier := {f | (∀ x, f x ∈ N) ∧ ∃ p : equivMaps A B, mapValues A B π p = f}
  one_mem' := ⟨fun _ => N.one_mem, 1, map_one _⟩
  mul_mem' := by
    rintro _ _ ⟨hf, p, rfl⟩ ⟨hg, q, rfl⟩
    exact ⟨fun x => N.mul_mem (hf x) (hg x), p * q, map_mul _ p q⟩
  inv_mem' := by
    rintro _ ⟨hf, p, rfl⟩
    exact ⟨fun x => N.inv_mem (hf x), p⁻¹, map_inv _ p⟩

variable [TopologicalSpace J] [IsTopologicalGroup J]
  [TopologicalSpace C] [T2Space C] [DiscreteTopology π.ker]

omit [IsTopologicalGroup J] in
private theorem isClosed_discrete_values {T : Type*} [Finite T] (hπ : Continuous π)
    (S : Set (T → J)) (hS : ∀ f ∈ S, ∀ t, π (f t) = 1) : IsClosed S := by
  have hker : IsClosed (π.ker : Set J) := isClosed_eq hπ continuous_const
  let j (f : T → π.ker) (t : T) := (f t).val
  have hj : Topology.IsClosedEmbedding j :=
    Topology.IsClosedEmbedding.piMap (f := fun _ : T => (Subtype.val : π.ker → J))
      (fun _ => hker.isClosedEmbedding_subtypeVal)
  have e : S = j '' (j ⁻¹' S) := by
    refine Set.Subset.antisymm ?_ (Set.image_preimage_subset _ _)
    intro f hf
    exact ⟨fun t => ⟨f t, hS f hf t⟩, hf, rfl⟩
  rw [e]
  exact hj.isClosedMap _ (isClosed_discrete _)

theorem isCompact_equivImage (b : Module.Basis I ℤ L) [Finite R] (r : R → G)
    (hr : ∀ g, ∃ s, A g = A (r s) ∧ B g = B (r s))
    (hc : ∀ g, Continuous (B g)) (hπ : Continuous π)
    (hB : ∀ g x, π x = 1 → π (B g x) = 1)
    (hN : IsClosed (N : Set C))
    (K : Set J) (hK : IsCompact K) (hcover : (N : Set C) ⊆ π '' K) :
    IsCompact (equivImage A B π N : Set (L → C)) := by
  let S := discrepancy b A B r '' {z : I → J | ∀ i, π (z i) = 1}
  have hS : IsClosed S := by
    apply isClosed_discrete_values π hπ
    rintro _ ⟨z, hz, rfl⟩ k
    rw [discrepancy, map_div, map_basisProduct, hB _ _ (hz k.2)]
    simp [basisProduct, show ∀ i, π (z i) = 1 from hz]
  let v (a : I → J) (x : L) := π (basisProduct b a x)
  have hv : Continuous v := continuous_pi fun x => hπ.comp (continuous_basisProduct b x)
  let D := (Set.univ.pi (fun _ : I => K)) ∩ (discrepancy b A B r ⁻¹' S)
  have hD : IsCompact D :=
    (isCompact_univ_pi (fun _ => hK)).inter_right
      (hS.preimage (continuous_discrepancy b A B r hc))
  have e : (equivImage A B π N : Set (L → C)) =
      (v '' D) ∩ (Set.univ.pi fun _ : L => (N : Set C)) := by
    ext f
    constructor
    · rintro ⟨hf, p, rfl⟩
      refine ⟨?_, fun x _ => hf x⟩
      choose a ha he using fun i => hcover (hf (b i))
      refine ⟨a, ⟨fun i _ => ha i, (discrepancy_criterion b A B r π hr a).mp
        ⟨p, fun i => (he i).symm⟩⟩, ?_⟩
      funext x
      change π (basisProduct b a x) = π (p.val x)
      have eq : π ∘ a = π ∘ (p.val ∘ b) := funext he
      rw [map_basisProduct, eq, ← map_basisProduct, basisProduct_eval]
    · rintro ⟨⟨a, ha, rfl⟩, hn⟩
      obtain ⟨p, hp⟩ := (discrepancy_criterion b A B r π hr a).mpr ha.2
      refine ⟨fun x => hn x (Set.mem_univ _), p, ?_⟩
      funext x
      change π (p.val x) = π (basisProduct b a x)
      have eq : π ∘ a = π ∘ (p.val ∘ b) := funext fun i => (hp i).symm
      rw [map_basisProduct, eq, ← map_basisProduct, basisProduct_eval]
  rw [e]
  exact (hD.image hv).inter_right (isClosed_set_pi fun _ _ => hN)

end Compact

end Langlands.Endoscopy.Rigid.Global.LevelFirst
