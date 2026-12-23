import Langlands.Endoscopy.Weighted.PinnedTransition
import Langlands.Endoscopy.Weighted.KostantCorrectionElimination
import Langlands.Endoscopy.Weighted.KostantLiftUnique
import Langlands.Endoscopy.Weighted.PinnedCellProof
import Langlands.Endoscopy.Weighted.WeylUnitCentralizerProof
import Langlands.Ngo.PrincipalRootBracketProof

/-! # Pinned cell lifts under the Weyl order hypothesis -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.Weighted.PinnedTransition
open KostantTransition
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6500

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {c : p.base.support → ℤ}
  (r : KostantRootMaps p c) (a : p.base.support)

local notation "L" => Additive (lieKernel G k)
local notation "X" => characterLattice p.torus


/-- The lowering element is the sum of the chosen negative simple root vectors. -/
structure CellLift (r : KostantRootMaps p c) (z : RegularCartan p) (Y : L)
    (C : Lie.AffinePoints G k) : Prop where
  cell : InPinnedCell p r.lowering z.vector Y
  normalized : IsNormalizedKostantLift p z.vector Y C

theorem exists_cellLift {z : RegularCartan p} {Y : L} (h : InPinnedCell p r.lowering z.vector Y) :
    ∃ C, CellLift r z Y C := by
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨v, hv, hneg⟩ := PinnedOrbit.negative p z r
  exact ⟨u * v, ⟨u, hu, he⟩, by rw [map_mul, Module.End.mul_apply, hneg, he], u, hu, v, hv, rfl⟩

/-- Two normalized transporters to any common target coincide. -/
theorem normalized_unique (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k))
    {z : RegularCartan p} {Y : Additive (lieKernel G k)} {g g' : Lie.AffinePoints G k}
    (h : IsNormalizedKostantLift p z.vector Y g)
    (h' : IsNormalizedKostantLift p z.vector Y g') : g = g' := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hfix : adjoint G k (g⁻¹ * g') z.vector = z.vector := by
    rw [map_mul, Module.End.mul_apply, h'.1, ← h.1, ← Module.End.mul_apply,
      ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have ht : g⁻¹ * g' ∈ (Dynamic.centralizer p.positiveGm).carrier _ := by
    rw [p.centralizer_positiveGm]
    exact GeometricLie.mem_range_of_toralVector_fixed p hw z.tangent z.discriminant_unit hfix
  have ht' : g⁻¹ * g' ∈ (Dynamic.parabolic (Dynamic.oppositeCocharacter p.positiveGm)).carrier _ := by
    apply Dynamic.centralizer_le_parabolic
    rwa [Dynamic.centralizer_oppositeCocharacter]
  obtain ⟨u, hu, v, hv, rfl⟩ := h.2
  obtain ⟨u', hu', v', hv', rfl⟩ := h'.2
  have huu : u⁻¹ * u' = 1 := by
    apply Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic
      (Dynamic.oppositeCocharacter p.positiveGm)
    · rw [Dynamic.oppositeCocharacter_oppositeCocharacter]
      exact (kostantUPlus p).mul_mem ((kostantUPlus p).inv_mem hu) hu'
    · have he : u⁻¹ * u' = v * ((u * v)⁻¹ * (u' * v')) * v'⁻¹ := by group
      rw [he]
      exact mul_mem (mul_mem (Dynamic.unipotent_le_parabolic _ _ hv) ht')
        (inv_mem (Dynamic.unipotent_le_parabolic _ _ hv'))
  have he := inv_mul_eq_one.mp huu
  subst u'
  apply inv_mul_eq_one.mp
  apply Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic p.positiveGm
  · rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact (kostantUMinus p).mul_mem ((kostantUMinus p).inv_mem hv) hv'
  · exact Dynamic.centralizer_le_parabolic _ _ ht


section Elimination
/- Eliminate positive wall degree terms using only the root groups in the
intersection of the two negative chambers. -/
private theorem errors_le (n : ℕ) : errors a n ≤ errors a 0 := by
  refine iSup_le fun α => space_le_errors a ?_ α.property.2
  have := α.property.1
  omega

private theorem errors_eventually_bot : ∃ n, errors a n = ⊥ := by
  let := Fintype.ofFinite p.rootIndex
  let f := fun i : p.rootIndex => (depth p (p.rootDatum.root i)).toNat
  refine ⟨Finset.univ.sup f, bot_unique (iSup_le fun α => ?_)⟩
  by_contra hn
  have hne : α.val ≠ 0 := fun e => (ne_of_gt α.property.2) (by rw [e, map_zero])
  have hr : α.val ∈ roots p.inclusion := ⟨hne, fun h => hn h.le⟩
  rw [← p.isRootDatum.2.1] at hr
  obtain ⟨i, hi⟩ := hr
  have hb : (depth p (p.rootDatum.root i)).toNat ≤ Finset.univ.sup f :=
    Finset.le_sup (f := f) (Finset.mem_univ i)
  rw [hi] at hb
  have := α.property.1
  omega

private theorem raise (n : ℕ) (α : X) (ha : (n : ℤ) < depth p α) (hw : 0 < wall a α)
    (g : Lie.AffinePoints G k)
    (hg : ∀ (β : X) (v : L), v ∈ weightSpace p.inclusion β →
      adjoint G k g v - v ∈ ⨆ m : ℕ, weightSpace p.inclusion (β + (m + 1) • α))
    (y : L) (hy : y ∈ errors a 0) : adjoint G k g y - y ∈ errors a (n + 1) := by
  refine Submodule.iSup_induction _
    (motive := fun z => adjoint G k g z - z ∈ errors a (n + 1)) hy ?_ ?_ ?_
  · intro β z hz
    apply (show (⨆ m : ℕ, weightSpace p.inclusion (β.val + (m+1) • α)) ≤
      errors a (n+1) from ?_) (hg β.val z hz)
    refine iSup_le fun m => space_le_errors a ?_ ?_
    · rw [map_add, add_smul, one_smul, map_add, map_nsmul]
      have hm : 0 ≤ m • depth p α := nsmul_nonneg (by omega) m
      have := β.property.1
      omega
    · rw [map_add, map_nsmul]
      exact add_pos β.property.2 (nsmul_pos hw (Nat.succ_ne_zero m))
  · simp
  · intro b d hb hd
    rw [map_add, add_sub_add_comm]
    exact add_mem hb hd

variable (z : RegularCartan p) (m : Lie.AffinePoints G k)

/-- The extra summand `e` can be removed while disturbing any other summands
only above depth `n+1`. -/
private def Removable (n : ℕ) (e : L) : Prop :=
  e ∈ errors a 0 ∧ ∀ y ∈ errors a 0, ∃ g ∈ common p m, ∃ q ∈ errors a (n+1),
    adjoint G k g (z.vector + (y + e)) = z.vector + (y + q)

private theorem removable_zero (n : ℕ) : Removable a z m n 0 := by
  refine ⟨zero_mem _, fun y _ => ⟨1, one_mem _, 0, zero_mem _, ?_⟩⟩
  rw [map_one]
  rfl

private theorem removable_add (n : ℕ) (b d : L) (hb : Removable a z m n b)
    (hd : Removable a z m n d) : Removable a z m n (b+d) := by
  refine ⟨add_mem hb.1 hd.1, fun y hy => ?_⟩
  obtain ⟨g, hg, q, hq, eq⟩ := hb.2 (y+d) (add_mem hy hd.1)
  obtain ⟨g', hg', q', hq', eq'⟩ := hd.2 (y+q) (add_mem hy (errors_le a (n+1) hq))
  refine ⟨g' * g, mul_mem hg' hg, q + q', add_mem hq hq', ?_⟩
  rw [map_mul, Module.End.mul_apply, show y + (b + d) = y + d + b by abel, eq,
    add_right_comm y d q, eq', add_assoc y q q']

private def ContainsRoots : Prop :=
  ∀ (α : X), α ∈ roots p.inclusion → 0 < depth p α → 0 < wall a α →
    ∀ {g : Lie.AffinePoints G k}, g ∈ (RelativeRoot.subgroup p.inclusion α).carrier _ →
      g ∈ common p m

variable (hm : ContainsRoots a m)

include hm in
private theorem removable (n : ℕ) (e : L) (he : e ∈ errors a n) : Removable a z m n e := by
  refine Submodule.iSup_induction _ (motive := Removable a z m n) he ?_
    (removable_zero a z m n) (removable_add a z m n)
  intro α v hv
  by_cases hbot : weightSpace p.inclusion α.val = ⊥
  · rw [hbot, Submodule.mem_bot] at hv
    exact hv.symm ▸ removable_zero a z m n
  have hr : α.val ∈ roots p.inclusion :=
    ⟨fun e => (ne_of_gt α.property.2) (by rw [e, map_zero]), hbot⟩
  have hn : (Lie.characterValue α.val z.ξ.val : DualNumber k).snd ≠ 0 := by
    have h := hr
    rw [← p.isRootDatum.2.1] at h
    obtain ⟨i, hi⟩ := h
    rw [← hi, ← z.tangent]
    exact z.regular i
  have hv' : v ∈ errors a 0 := errors_le a n (Submodule.mem_iSup_of_mem α hv)
  obtain ⟨g, hg, htr, hu⟩ := KostantRootAction.rootTranslation p z.ξ α.val hr hn (-v) (neg_mem hv)
  have h := hm α.val hr (lt_of_le_of_lt (Int.natCast_nonneg n) α.property.1) α.property.2 hg
  refine ⟨hv', fun y hy => ⟨g, h, adjoint G k g (y+v) - (y+v),
    raise a n α.val α.property.1 α.property.2 g hu (y+v) (add_mem hy hv'), ?_⟩⟩
  rw [RegularCartan.vector, map_add, htr]
  abel

include hm in
private theorem eliminate (e : L) (he : e ∈ errors a 0) :
    ∃ v ∈ common p m, adjoint G k v z.vector = z.vector + e := by
  have step (n : ℕ) : ∃ g ∈ common p m, ∃ q ∈ errors a n,
      adjoint G k g (z.vector + e) = z.vector + q := by
    induction n with
    | zero =>
      refine ⟨1, one_mem _, e, he, ?_⟩
      rw [map_one]
      rfl
    | succ n ih =>
      obtain ⟨g, hg, q, hq, eq⟩ := ih
      obtain ⟨g', hg', q', hq', eq'⟩ := (removable a z m hm n q hq).2 0 (zero_mem _)
      rw [zero_add, zero_add] at eq'
      exact ⟨g' * g, mul_mem hg' hg, q', hq', by rw [map_mul, Module.End.mul_apply, eq, eq']⟩
  obtain ⟨n, hn⟩ := errors_eventually_bot a
  obtain ⟨g, hg, q, hq, eq⟩ := step n
  rw [hn, Submodule.mem_bot] at hq
  rw [hq, add_zero] at eq
  refine ⟨g⁻¹, inv_mem hg, ?_⟩
  calc
    _ = adjoint G k g⁻¹ (adjoint G k g (z.vector + e)) := congrArg _ eq.symm
    _ = _ := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

end Elimination

section Lowering
open Langlands.GroupScheme.LocalSplitCell Langlands.GroupScheme.Lie
variable (z : RegularCartan p)
local instance : IsAffineHom (Ga k).X.hom := VectorGroup.isAffineHom_groupScheme (CommRingCat.of k) 1
local notation "K" => CommAlgCat.of k k
local notation "D" => CommAlgCat.of k (DualNumber k)

private theorem affinePoint_naturality {A B : CommAlgCat.{u} k}
    (f : A ⟶ B) (t : Fin 1 → A) :
    (algSpec (.of k)).map f.op ≫
        VectorGroup.affinePoint (R := .of k) A t =
      VectorGroup.affinePoint (R := .of k) B (fun i => f.hom (t i)) := by
  unfold VectorGroup.affinePoint
  rw [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply CommAlgCat.hom_ext
  apply MvPolynomial.algHom_ext
  intro i
  simp only [unop_comp, Quiver.Hom.unop_op, CommAlgCat.hom_comp,
    CommAlgCat.hom_ofHom, AlgHom.comp_apply, MvPolynomial.aeval_X]

private theorem fst_one (α : characterLattice p.torus) (ξ : lieKernel p.torus.toGrp k) :
    (Lie.characterValue α ξ.val : DualNumber k).fst = 1 := by
  let y := Lie.targetMap (CommGroupScheme.groupHom α) k ξ
  have hy : Lie.reduction (Gm (Spec (CommRingCat.of k))).toGrp y.val = 1 := y.property
  have h := Gm.affineUnitsEquiv_naturality (CommRingCat.of k)
    (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k)) y.val
  change Gm.affineUnitsEquiv _ _ (Lie.reduction (Gm (Spec (CommRingCat.of k))).toGrp y.val) =
    _ at h
  rw [hy, map_one] at h
  exact (congrArg (fun z : kˣ => z.val) h).symm

private theorem conjugate {H : Type*} [Group H] (a b z : H)
    (h : z * (a * b * a⁻¹) = b) : b * a * b⁻¹ = z * a := by
  rw [← mul_assoc, ← mul_assoc, mul_inv_eq_iff_eq_mul] at h
  rw [mul_inv_eq_iff_eq_mul, h]

private theorem parameter :
    TrivSqZeroExt.inr (1 : k) +
      (characterValue (-p.rootDatum.root a) z.ξ.val : DualNumber k) *
        TrivSqZeroExt.inl (z.value a : k)⁻¹ = TrivSqZeroExt.inl (z.value a : k)⁻¹ := by
  have h : (characterValue (-p.rootDatum.root a) z.ξ.val : DualNumber k).snd =
      -(z.value a : k) := by
    rw [← z.tangent]
    change z.x (toralLinear k (-p.rootDatum.root a)) = -z.x (toralLinear k (p.rootDatum.root a))
    rw [toralLinear, TensorProduct.tmul_neg, map_neg, map_neg]
    rfl
  have h1 := fst_one (p := p) (-p.rootDatum.root a) z.ξ
  apply TrivSqZeroExt.ext
  · simp [h1]
  · simp [TrivSqZeroExt.snd_mul, h, mul_comm]

private theorem lower_simple :
    adjoint G k (simpleRootPoint (r.neg a) (z.value a : k)⁻¹) z.vector =
      targetMapLinear (r.neg a) k (gaEpsilon k) + z.vector := by
  apply Additive.toMul.injective
  apply Subtype.ext
  let g := simpleRootPoint (r.neg a) (z.value a : k)⁻¹
  let H : AffinePoints G (DualNumber k) := z.ξ.val ≫ p.inclusion.hom.hom
  change constant G g * H * (constant G g)⁻¹ =
    (targetMapLinear (r.neg a) k (gaEpsilon k)).toMul.val * H
  apply conjugate
  have hg : constant G g = VectorGroup.affinePoint (R := .of k) D
      (fun _ : Fin 1 => TrivSqZeroExt.inl (z.value a : k)⁻¹) ≫ (r.neg a).hom.hom := by
    unfold g simpleRootPoint
    rw [constant, affineMap_apply, ← Category.assoc, affinePoint_naturality]
    rfl
  have ht : (targetMapLinear (r.neg a) k (gaEpsilon k)).toMul.val =
      VectorGroup.affinePoint (R := .of k) D (fun _ : Fin 1 => TrivSqZeroExt.inr (1 : k)) ≫
        (r.neg a).hom.hom := by
    rw [VectorGroup.affinePoint_eq_scalarPoint]
    rfl
  unfold H
  rw [hg, (r.neg_weight a).affinePoint_conjugation D z.ξ.val (TrivSqZeroExt.inl (z.value a : k)⁻¹),
    ht, ← MonObj.mul_comp, ← VectorGroup.affinePoint_add]
  congr 2
  funext i
  exact parameter a z

private theorem point_inv (t : k) :
    (simpleRootPoint (r.neg a) t)⁻¹ = simpleRootPoint (r.neg a) (-t) := by
  simp only [simpleRootPoint, VectorGroup.affinePoint_eq_scalarPoint, map_neg]
  exact (rootPoint_neg _ _ _).symm

private theorem shifted_other (b : p.base.support) (hb : b ≠ a) (s : k) :
    adjoint G k (simpleRootPoint (r.neg a) s) (targetMapLinear (r.neg b) k (gaEpsilon k)) ∈
      errors a 0 := by
  let := p.isConnectedReductive.smooth
  have h := LinkedRoots.tangent_mem (r.neg_weight b)
  have hd := simple_depth b
  have hw := wall_other a b hb
  have h0 : targetMapLinear (r.neg b) k (gaEpsilon k) ∈ errors a 0 :=
    space_le_errors a (by simpa using hd) hw h
  have hshift := KostantRootAction.shifted p (finiteCoordinates G) _ _ (r.neg_weight a) s _ _ h
  have hs : (⨆ m : ℕ, weightSpace p.inclusion
      (-p.rootDatum.root b + (m + 1) • (-p.rootDatum.root a))) ≤ errors a 0 := by
    refine iSup_le fun m => space_le_errors a ?_ ?_
    · rw [Nat.cast_zero, map_add, map_nsmul]
      exact add_pos hd (nsmul_pos (simple_depth a) (Nat.succ_ne_zero m))
    · rw [map_add, map_nsmul, wall_zero, smul_zero, add_zero]
      exact hw
  have h1 := add_mem (hs hshift) h0
  rw [sub_add_cancel] at h1
  exact h1

private theorem split_minus :
    ∃ e ∈ errors a 0, adjoint G k (simpleRootPoint (r.neg a) (z.value a : k)⁻¹)
      (z.vector + e) = z.vector + r.lowering := by
  let g := simpleRootPoint (r.neg a) (z.value a : k)⁻¹
  let y : L := ∑ b ∈ Finset.univ.erase a, targetMapLinear (r.neg b) k (gaEpsilon k)
  refine ⟨adjoint G k g⁻¹ y, ?_, ?_⟩
  · unfold g y
    rw [point_inv, map_sum]
    exact Submodule.sum_mem _ fun b hb => shifted_other r a b (Finset.mem_erase.mp hb).1 _
  · have he : r.lowering = targetMapLinear (r.neg a) k (gaEpsilon k) + y := by
      unfold KostantRootMaps.lowering
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
    unfold g
    rw [map_add, lower_simple, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply, he]
    abel

theorem lower_factor :
    ∃ v ∈ common p (step r a (z.value a)),
      adjoint G k (simpleRootPoint (r.neg a) (z.value a : k)⁻¹ * v) z.vector =
        z.vector + r.lowering := by
  obtain ⟨e, he, eq⟩ := split_minus r a z
  obtain ⟨v, hv, hv'⟩ := eliminate a z _ (root_common r a (z.value a)) e he
  exact ⟨v, hv, by rw [map_mul, Module.End.mul_apply, hv', eq]⟩

end Lowering

/-- Reflect the Cartan source by a simple reflection, keeping the same target. -/
theorem reflect (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k))
    (hc : ∀ i, IsUnit (c i : k)) {z : RegularCartan p} {Y : L} {C : Lie.AffinePoints G k}
    (hC : CellLift r z Y C) :
    ∃ z' : RegularCartan p,
      z'.x = z.x.comp (toralAction k p.rootDatum (RootPairing.weylGroup.ofIdx p.rootDatum a)) ∧
      CellLift r z' Y (C * step r a (z.value a)) := by
  obtain ⟨z', he, hz⟩ := translate r a z
  refine ⟨z', he, (pinnedCell.translate hw hc r z z' ⟨_, he⟩).mp hC.cell,
    by rw [map_mul, Module.End.mul_apply, hz, hC.normalized.1], ?_⟩
  obtain ⟨u, hu, hu'⟩ := hC.cell
  obtain ⟨v, hv, hv'⟩ := lower_factor r a z
  let t := z.value a
  let m := step r a t
  have hnorm : IsNormalizedKostantLift p z.vector Y
      (u * (simpleRootPoint (r.neg a) (t : k)⁻¹ * v)) := by
    refine ⟨?_, u, hu, _, (kostantUMinus p).mul_mem (negative_point r a _) (mem_common.mp hv).1, rfl⟩
    rw [map_mul, Module.End.mul_apply, hv', hu']
  refine ⟨u * simpleRootPoint (r.pos a) t, (kostantUPlus p).mul_mem hu (positive_point r a _),
    simpleRootPoint (r.neg a) (-(t : k)⁻¹) * (m⁻¹ * v * m),
    (kostantUMinus p).mul_mem (negative_point r a _) (mem_common.mp hv).2, ?_⟩
  calc
    C * m = u * (simpleRootPoint (r.neg a) (t : k)⁻¹ * m) * (m⁻¹ * v * m) := by
      rw [normalized_unique hw hC.normalized hnorm]
      group
    _ = _ := by
      rw [factor r a t]
      simp only [mul_assoc]

end Langlands.Endoscopy.Weighted.PinnedTransition
