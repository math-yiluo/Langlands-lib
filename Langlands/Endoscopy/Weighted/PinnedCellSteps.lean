import Langlands.Endoscopy.Weighted.PinnedUnitSteps

/-! # Positive unipotent transitions of the shifted pinned cell -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.PinnedTransition
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo KostantTransition
open scoped CategoryTheory.MonObj
universe u v w t
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 12000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G} {c : p.base.support → ℤ}
    (r : KostantRootMaps p c)
local notation "L" => Additive (lieKernel G k)
local notation "P" => Lie.AffinePoints G k

/-- The positive unipotent factor carrying the shifted Cartan vector to `Y`. -/
structure PositiveLift (r : KostantRootMaps p c) (z : RegularCartan p) (Y : L) (u : P) : Prop where
  positive : u ∈ kostantUPlus p
  action : adjoint G k u (z.vector + r.lowering) = Y

variable {z : RegularCartan p} {Y : Additive (lieKernel G k)} {u v : Lie.AffinePoints G k}
    (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k)) (hc : ∀ i, IsUnit (c i : k))

private theorem positive_eq {b b' : P} (hu : u ∈ kostantUPlus p) (hv : v ∈ kostantUPlus p)
    (hb : b ∈ kostantUMinus p) (hb' : b' ∈ kostantUMinus p) (he : u * b = v * b') : u = v := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  apply inv_mul_eq_one.mp
  apply Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic
    (Dynamic.oppositeCocharacter p.positiveGm)
  · rw [Dynamic.oppositeCocharacter_oppositeCocharacter]
    exact (kostantUPlus p).mul_mem (inv_mem hu) hv
  · have h : u⁻¹ * v = b * b'⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← he, inv_mul_cancel_left]
    rw [h]
    exact Dynamic.unipotent_le_parabolic _ _ ((kostantUMinus p).mul_mem hb (inv_mem hb'))

include hw in
theorem PositiveLift.unique {r : KostantRootMaps p c} (h : PositiveLift r z Y u)
    (h' : PositiveLift r z Y v) : u = v := by
  obtain ⟨b, hb, he⟩ := PinnedOrbit.negative p z r
  have hl {g : P} (hg : PositiveLift r z Y g) : IsNormalizedKostantLift p z.vector Y (g * b) :=
    ⟨by rw [map_mul, Module.End.mul_apply, he, hg.action], g, hg.positive, b, hb, rfl⟩
  exact mul_right_cancel (normalized_unique hw (hl h) (hl h'))

include hw hc in
/-- On a simple reflection, the positive component changes by the simple
root element at the root value itself. -/
theorem reflect_positive (h : PositiveLift r z Y u) (a : p.base.support) :
    ∃ z' : RegularCartan p,
      z'.x = z.x.comp (toralAction k p.rootDatum (RootPairing.weylGroup.ofIdx p.rootDatum a)) ∧
      PositiveLift r z' Y (u * simpleRootPoint (r.pos a) (z.value a)) := by
  obtain ⟨z', he, hz⟩ := translate r a z
  have hcell : InPinnedCell p r.lowering z.vector Y := ⟨u, h.positive, h.action⟩
  obtain ⟨u', hu', huY⟩ := (pinnedCell.translate hw hc r z z' ⟨_, he⟩).mp hcell
  obtain ⟨b, hb, hbY⟩ := PinnedOrbit.negative p z' r
  have hl : IsNormalizedKostantLift p z'.vector Y (u' * b) :=
    ⟨by rw [map_mul, Module.End.mul_apply, hbY, huY], u', hu', b, hb, rfl⟩
  obtain ⟨v, hv, hvY⟩ := lower_factor r a z
  let t := z.value a
  let m := step r a t
  let b' := simpleRootPoint (r.neg a) (-(t : k)⁻¹) * (m⁻¹ * v * m)
  let u₀ := u * simpleRootPoint (r.pos a) t
  have hu₀ : u₀ ∈ kostantUPlus p := (kostantUPlus p).mul_mem h.positive (positive_point r a _)
  have hb' : b' ∈ kostantUMinus p :=
    (kostantUMinus p).mul_mem (negative_point r a _) (mem_common.mp hv).2
  have eq : u₀ * b' = u * (simpleRootPoint (r.neg a) (t : k)⁻¹ * v) * m := by
    unfold u₀ b'
    calc
      _ = u * (simpleRootPoint (r.neg a) (t : k)⁻¹ * m) * (m⁻¹ * v * m) := by
        rw [show simpleRootPoint (r.neg a) (t : k)⁻¹ * m = _ from factor r a t]
        simp only [mul_assoc]
      _ = _ := by group
  have hl' : IsNormalizedKostantLift p z'.vector Y (u₀ * b') := by
    refine ⟨?_, u₀, hu₀, b', hb', rfl⟩
    rw [eq, map_mul, Module.End.mul_apply, hz, map_mul, Module.End.mul_apply, hvY, h.action]
  have hu := positive_eq hu₀ hu' hb' hb (normalized_unique hw hl' hl)
  refine ⟨z', he, hu₀, ?_⟩
  change adjoint G k u₀ _ = _
  rw [hu, huY]

variable (J : Subgroup (Lie.AffinePoints G k)) (hj : ∀ (a : p.base.support) (i : p.rootIndex),
    simpleRootPoint (r.pos a) (z.value i) ∈ J)
include hw hc hj

private theorem positive_word (h : PositiveLift r z Y u) (l : List p.base.support) :
    ∃ (z' : RegularCartan p) (u' : P),
      z'.x = z.x.comp (toralAction k p.rootDatum (simpleWord p l)) ∧
      PositiveLift r z' Y u' ∧ u⁻¹ * u' ∈ J := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨z, u, ?_, h, by rw [inv_mul_cancel]; exact J.one_mem⟩
    apply AlgHom.ext
    intro f
    rw [show simpleWord p [] = 1 from rfl, map_one, AlgHom.comp_apply, AlgHom.one_apply]
  | append_singleton l a ih =>
    obtain ⟨z', u', hz, h', he⟩ := ih
    obtain ⟨z'', hz', h''⟩ := reflect_positive r hw hc h' a
    refine ⟨z'', _, ?_, h'', ?_⟩
    · rw [hz', hz, word_snoc, map_mul]
      apply AlgHom.ext
      intro f
      simp only [AlgHom.comp_apply, AlgHom.mul_apply]
    · rw [← mul_assoc, translated_value _ hz]
      exact J.mul_mem he (hj _ _)

/-- A subgroup containing the permitted positive steps contains the difference
between the positive lifts at any two Weyl-related Cartan sources. -/
theorem positive_transition (h : PositiveLift r z Y u) (w : p.rootDatum.weylGroup)
    {z' : RegularCartan p} (hz : z'.x = z.x.comp (toralAction k p.rootDatum w))
    (h' : PositiveLift r z' Y v) : u⁻¹ * v ∈ J := by
  obtain ⟨l, rfl, _⟩ := reduced_exists p w
  obtain ⟨z'', u', hz'', hu', hm⟩ := positive_word r hw hc J hj h l
  have hv : PositiveLift r z'' Y v := ⟨h'.positive, by rw [vector_eq (hz''.trans hz.symm), h'.action]⟩
  rwa [hv.unique hw hu']

variable {Γ : Type t} [Group Γ] {B : Type v} [Group B] [MulDistribMulAction Γ B]
    {X : Type w} [MulAction Γ X] [MulAction B X] [SMulDistribClass Γ B X]

/-- Translate the pinned cell back to its shifted Cartan source. The defects
are generated by positive steps, even when the translating point is not in `J`. -/
theorem exists_positive_translate (A : KostantChart Γ B X z) (x : MulAction.fixedPoints Γ X)
    (hx : A.cell r x.val)
    (hs : ∀ σ : Γ, ∀ z' : RegularCartan p, A.lie (σ • A.lie.symm z.vector) = z'.vector →
      A.lie (σ • A.lie.symm (z.vector + r.lowering)) = z'.vector + r.lowering) :
    ∃ g ∈ A.radical, g • x.val = A.lie.symm (z.vector + r.lowering) ∧
      ∀ σ : Γ, A.group (g * (σ • g)⁻¹) ∈ J ∧
        (σ • A.lie.symm z.vector = A.lie.symm z.vector → σ • g = g) := by
  obtain ⟨m, hm, hy⟩ := hx
  let a := A.group.symm m
  have he : A.group a = m := A.group.apply_symm_apply _
  have ha : a • A.lie.symm (z.vector + r.lowering) = x.val := by
    apply A.lie.injective
    rw [A.act, he, Equiv.apply_symm_apply, hy]
  have hm' : PositiveLift r z (A.lie x.val) (A.group a) := by rw [he]; exact ⟨hm, hy⟩
  refine ⟨a⁻¹, A.radical.inv_mem hm'.positive, inv_smul_eq_iff.mpr ha.symm, fun σ => ?_⟩
  obtain ⟨z', hz', hi⟩ := A.stable σ
  have h' : PositiveLift r z' (A.lie x.val) (A.group (σ • a)) := by
    refine ⟨A.plus σ a hm'.positive, ?_⟩
    rw [← hs σ z' hz', ← A.act, ← smul_distrib_smul, ha, x.property σ]
  constructor
  · have : Finite p.rootDatum.weylGroup := finite_weylGroup p.rootDatum
    obtain ⟨w, h⟩ := exists_weyl_of_invariants p.rootDatum hi
    rw [smul_inv', inv_inv, map_mul, map_inv]
    exact positive_transition r hw hc J hj hm' w h h'
  · intro h
    rw [h, Equiv.apply_symm_apply] at hz'
    have h'' : PositiveLift r z (A.lie x.val) (A.group (σ • a)) :=
      ⟨h'.positive, by rw [hz', h'.action]⟩
    rw [smul_inv', A.group.injective (h''.unique hw hm')]

end Langlands.Endoscopy.Weighted.PinnedTransition
