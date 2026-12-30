import Langlands.Endoscopy.Weighted.FacetIndexBounds
import Langlands.Endoscopy.Weighted.FacetOppositeGrade
import Langlands.Endoscopy.Weighted.FacetHeckeWallParam
import Langlands.Endoscopy.Weighted.FacetQuotients

/-! # Counting root coordinates at a wall -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Iwahori

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000

variable {D : BasedDatum.{i,x,y}} {R I : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {z p q : ToralPoint D ℚ} {s s' : Set R}

theorem stable_toward (hz : t.Position z) (hp : t.Position p) (τ : TameOperator k) (a : R) :
    t.index τ a ∈ toward z p R ↔ a ∈ toward z p R := by
  change z (D.datum.root (t.index τ a)) < p (D.datum.root (t.index τ a)) ↔ z (D.datum.root a) < p (D.datum.root a)
  constructor <;> intro <;> linarith [hz τ a, hp τ a]

theorem part_zero (t : Transport R k) (z : ToralPoint D ℚ) (s : Set R) :
    (0 : Residues R k) ∈ part t z s := ⟨zero_mem _, rfl, fun _ h => (h rfl).elim⟩

theorem part_empty (t : Transport R k) (z : ToralPoint D ℚ) :
    Nat.card (part t z ∅) = 1 := by
  have h : part t z ∅ = {0} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨part_zero .., fun x hx => Prod.ext hx.2.1 ?_⟩
    exact funext fun a => Classical.byContradiction fun h => hx.2.2 a h
  rw [h, Nat.card_unique]

/-- Cutting a fixed vector down to a stable set of coordinates preserves the descent equations. -/
theorem restrict_mem (x : Residues R k) (hx : x ∈ t.grade z 0)
    (hs : ∀ τ a, t.index τ a ∈ s ↔ a ∈ s) [DecidablePred (· ∈ s)] :
    (0, fun a => if a ∈ s then x.2 a else 0) ∈ part t z s := by
  refine ⟨⟨fun _ => rfl, ?_, fun τ χ => by simp, ?_⟩, rfl, ?_⟩
  · intro a h
    simp [hx.2.1 a h]
  · intro τ a
    by_cases ha : a ∈ s
    · simp only [ite_eq_left ha, ite_eq_left ((hs τ a).mpr ha), hx.2.2.2 τ a]
    · simp [ha, hs τ a]
  · intro a h
    by_contra hn
    exact h (ite_eq_right hn)

/-- Splitting off a stable set of coordinates multiplies the cardinalities. -/
theorem part_split (t : Transport R k) (z : ToralPoint D ℚ) (s : Set R)
    (hs : ∀ τ a, t.index τ a ∈ s ↔ a ∈ s) (S : Set R) :
    Nat.card (part t z S) = Nat.card (part t z (S ∩ s)) * Nat.card (part t z (S \ s)) := by
  classical
  let add : part t z (S ∩ s) × part t z (S \ s) → part t z S := fun ⟨x, y⟩ =>
    ⟨x.val + y.val, (t.grade z 0).add_mem x.property.1 y.property.1,
      by simp [x.property.2.1, y.property.2.1], fun a h => by
        by_cases h' : x.val.2 a = 0
        · exact (y.property.2.2 a fun h'' => h (by simp [h', h''])).1
        · exact (x.property.2.2 a h').1⟩
  rw [← Nat.card_prod]
  apply (Nat.card_congr (Equiv.ofBijective add ?_)).symm
  constructor
  · rintro ⟨x,y⟩ ⟨x',y'⟩ h
    have hh (a : R) : x.val.2 a + y.val.2 a = x'.val.2 a + y'.val.2 a :=
      congrArg (fun b : part t z S => b.val.2 a) h
    refine Prod.ext (Subtype.ext (Prod.ext (x.property.2.1.trans x'.property.2.1.symm)
      (funext fun a => ?_))) (Subtype.ext (Prod.ext (y.property.2.1.trans y'.property.2.1.symm)
        (funext fun a => ?_)))
    · by_cases ha : a ∈ s
      · have hy : y.val.2 a = 0 := Classical.byContradiction fun hy => (y.property.2.2 a hy).2 ha
        have hy' : y'.val.2 a = 0 := Classical.byContradiction fun hy => (y'.property.2.2 a hy).2 ha
        simpa [hy, hy'] using hh a
      · exact (show x.val.2 a = 0 from Classical.byContradiction fun hx => ha (x.property.2.2 a hx).2).trans
          (Classical.byContradiction fun hx => ha (x'.property.2.2 a (Ne.symm hx)).2)
    · by_cases ha : a ∈ s
      · exact (show y.val.2 a = 0 from Classical.byContradiction fun hy => (y.property.2.2 a hy).2 ha).trans
          (Classical.byContradiction fun hy => (y'.property.2.2 a (Ne.symm hy)).2 ha)
      · have hx : x.val.2 a = 0 := Classical.byContradiction fun hx => ha (x.property.2.2 a hx).2
        have hx' : x'.val.2 a = 0 := Classical.byContradiction fun hx => ha (x'.property.2.2 a hx).2
        simpa [hx, hx'] using hh a
  · intro x
    have h := restrict_mem x.val x.property.1 hs
    have h' := restrict_mem (s := sᶜ) x.val x.property.1 (fun τ a => not_congr (hs τ a))
    refine ⟨⟨⟨_,h.1,h.2.1,fun a ha => ⟨x.property.2.2 a ?_,h.2.2 a ha⟩⟩,
      ⟨_,h'.1,h'.2.1,fun a ha => ⟨x.property.2.2 a ?_,h'.2.2 a ha⟩⟩⟩, ?_⟩
    · intro h0
      exact ha (by simp [h0])
    · intro h0
      exact ha (by simp [h0])
    · apply Subtype.ext
      apply Prod.ext
      · simp [add,x.property.2.1]
      · funext a
        by_cases ha : a ∈ s <;> simp [add,ha]

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {W : Words I} {N : ℕ}

instance finite_part (t : Transport R k) (z : ToralPoint D ℚ) (s : Set R) :
    Finite (part t z s) := by
  let := finiteGrade t z 0
  exact Finite.of_injective (Set.inclusion (show part t z s ⊆ (t.grade z 0 : Set _) from
    fun _ hx => hx.1)) (Set.inclusion_injective _)

/-- Opposite sets of roots have equally many fixed coordinates. The inverse of a
coordinate is taken after multiplying by the opposite-root bracket constant. -/
theorem part_opposite (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hw : C.NormalizedBy W) (ht : C.Realizes t) (hz : t.Position z)
    (hs : ∀ a b : R, D.datum.root b = -D.datum.root a → (a ∈ s ↔ b ∈ s')) :
    Nat.card (part t z s) ≤ Nat.card (part t z s') := by
  obtain ⟨f,hf,h0,he,hi⟩ := exists_opposite_map hp hr hw ht hz
  let g : part t z s → part t z s' := fun x =>
    ⟨_,hf ⟨x.val,x.property.1⟩,h0 _,fun b hb => by
      obtain ⟨a,ha⟩ := C.exists_neg_root b
      have h : D.datum.root b = -D.datum.root a := by rw [ha,neg_neg]
      exact (hs a b h).mp (x.property.2.2 a ((he ⟨x.val,x.property.1⟩ a b h).mp hb))⟩
  apply Nat.card_le_card_of_injective g
  intro x y h
  exact Subtype.ext (Prod.ext (x.property.2.1.trans y.property.2.1.symm)
    (hi ⟨x.val,x.property.1⟩ ⟨y.val,y.property.1⟩ (congrArg Subtype.val h)))

omit [Finite k] in
/-- A finite partition by transport-invariant labels. Only roots occurring at
depth zero need to have their labels in the indexing set. -/
theorem part_product {Idx : Type*} (t : Transport R k) (z : ToralPoint D ℚ) (s : Set R)
    (l : R → Idx) (hl : ∀ τ a, l (t.index τ a) = l a) (S : Finset Idx)
    (hS : ∀ a ∈ s, t.Occurs z 0 a → l a ∈ S) :
    (∏ i ∈ S, Nat.card (part t z (s ∩ {a | l a = i}))) = Nat.card (part t z s) := by
  classical
  let roots (U : Finset Idx) := s ∩ {a | l a ∈ U}
  have he : part t z (roots S) = part t z s := by
    ext x
    constructor
    · exact fun h => ⟨h.1,h.2.1,fun a ha => (h.2.2 a ha).1⟩
    · exact fun h => ⟨h.1,h.2.1,fun a ha => ⟨h.2.2 a ha,hS a (h.2.2 a ha) ⟨x,h.1,ha⟩⟩⟩
  rw [← he]
  clear he hS
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, show roots ∅ = ∅ by simp [roots], part_empty]
  | @insert i S hi ih =>
    have hs : ∀ τ a, t.index τ a ∈ {a | l a = i} ↔ a ∈ {a | l a = i} := by
      intro τ a
      simp [hl]
    have h₁ : roots (insert i S) ∩ {a | l a = i} = s ∩ {a | l a = i} := by
      ext a
      simp only [roots, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert]
      tauto
    have h₂ : roots (insert i S) \ {a | l a = i} = roots S := by
      ext a
      by_cases ha : l a = i <;> simp [roots,ha,hi]
    rw [Finset.prod_insert hi, ih, part_split t z _ hs (roots (insert i S)), h₁, h₂]

variable {H : Set (ToralPoint D ℚ)}

private def level (t : Transport R k) (z : ToralPoint D ℚ) (a : R) :=
  t.rootLevel a (z (D.datum.root a))

omit [Finite k] in
private theorem level_index (hz : t.Position z) (τ : TameOperator k) (a : R) :
    level t z (t.index τ a) = level t z a := by
  ext u
  simp only [level,Transport.rootLevel,Set.mem_ofPred_eq]
  refine and_congr_right fun hu => ?_
  constructor <;> intro <;> linarith [hu τ a, hz τ a]

omit [Finite k] in
private theorem level_neg {a b : R} (h : D.datum.root b = -D.datum.root a) :
    level t z b = level t z a := by
  ext u
  simp [level,Transport.rootLevel,h]

/-- A minimal root has the same value at any two positions. Averaging the
displacement changes its action on characters but preserves its root values. -/
private theorem minimal_constant (ht : C.Realizes t) (hz : t.Position z) (hp : t.Position p)
    {a : R} (ha : a.val ∈ t.minimalRoots) : p (D.datum.root a) = z (D.datum.root a) := by
  classical
  obtain ⟨G, hG, hfin⟩ := weightImageStatement ht
  let := Fintype.ofFinite G
  let c : ToralPoint D ℚ :=
    ∑ g : G, (p - z).comp (g.val : D.X ≃ₗ[ℤ] D.X).toLinearMap
  have hc (x : D.X) : c x = ∑ g : G, (p - z) (g.val x) := by simp [c]
  have hfix : t.RationalDirection c := by
    intro τ x
    have hmem : t.weight τ ∈ G := by
      rw [← SetLike.mem_coe, hG]
      exact ⟨τ,rfl⟩
    rw [hc,hc]
    exact Equiv.sum_comp (Equiv.mulRight (⟨t.weight τ,hmem⟩ : G))
      (fun g : G => (p - z) (g.val x))
  have he (g : G) : (p - z) (g.val (D.datum.root a)) = (p - z) (D.datum.root a) := by
    have hg : g.val ∈ (G : Set (D.X ≃ₗ[ℤ] D.X)) := g.property
    rw [hG] at hg
    obtain ⟨τ,hτ⟩ := hg
    rw [← hτ,t.root,LinearMap.sub_apply,LinearMap.sub_apply]
    linarith [hp τ a,hz τ a]
  have h0 := ha.2 c hfix
  rw [hc] at h0
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by exact_mod_cast Fintype.card_ne_zero))

omit [Finite k] in
/-- A nonconstant affine root which is constant on a wall has precisely that
wall as its level set. -/
private theorem level_of_constant (hz : t.Position z) (hH : t.IsWall H) (hZ : z ∈ H)
    {a : R} (ha : a.val ∉ t.minimalRoots)
    (hc : ∀ u ∈ H, u (D.datum.root a) = z (D.datum.root a)) : level t z a = H := by
  obtain ⟨b,c,rfl,-,-⟩ := hH
  have hcZ : z (D.datum.root b) = c := hZ.2
  refine Set.Subset.antisymm ?_ fun u hu => ⟨hu.1,hc u hu⟩
  rintro u ⟨hu,hua⟩
  refine ⟨hu,?_⟩
  by_contra hub
  apply ha
  refine ⟨a.property,fun d hd => ?_⟩
  let r := d (D.datum.root b) / (u (D.datum.root b) - c)
  let v := z + d - r • (u - z)
  have hv : t.Position v := by
    intro τ i
    have hdi : d (D.datum.root (t.index τ i)) = d (D.datum.root i) := by
      rw [← t.root,hd τ]
    simp only [v,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hdi]
    linear_combination (1 + r) * hz τ i - r * hu τ i
  have hvb : v (D.datum.root b) = c := by
    simp only [v,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hcZ,r]
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hub)]
    ring
  have hva := hc v ⟨hv,hvb⟩
  simpa [v,hua] using hva

private theorem wallGrade_eq_part (ht : C.Realizes t) (hz : t.Position z)
    (hH : t.IsWall H) (hZ : z ∈ H) :
    t.wallGrade H z = part t z {a | level t z a = H} := by
  ext x
  constructor
  · intro hx
    exact ⟨hx.1,hx.2.1,fun a ha =>
      level_of_constant hz hH hZ (hx.2.2 a ha).1 (hx.2.2 a ha).2⟩
  · intro hx
    refine ⟨hx.1,hx.2.1,fun a ha => ?_⟩
    have he : level t z a = H := hx.2.2 a ha
    refine ⟨fun hm => ?_,fun u hu => (show u ∈ level t z a by rwa [he]).2⟩
    obtain ⟨_,_,_,_,p,hp,hpH⟩ := hH
    apply hpH
    rw [← he]
    exact ⟨hp,minimal_constant ht hz hp hm⟩

/-- Only one side of the wall is needed in the parameter. The positive and
negative parts have equal size, including when several root lengths occur. -/
private theorem wallParam_eq_part (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hw : C.NormalizedBy W) (ht : C.Realizes t)
    (hz : t.Position z) (hreg : t.Regular p) (hH : t.IsWall H) (hZ : z ∈ H) :
    t.wallParam H =
      (Nat.card (part t z (toward z p R ∩ {a | level t z a = H})) : ℝ) := by
  let S := {a | level t z a = H}
  have hsign (a b : R) (hab : D.datum.root b = -D.datum.root a) :
      a ∈ S ∩ toward z p R ↔ b ∈ S \ toward z p R := by
    have he : b ∈ S ↔ a ∈ S := by simp [S,level_neg (t := t) (z := z) hab]
    rw [Set.mem_inter_iff,Set.mem_sdiff,he]
    refine and_congr_right fun ha => ?_
    have hne : p (D.datum.root a) ≠ z (D.datum.root a) := by
      intro e
      apply hreg.2 H hH
      rw [← (show level t z a = H from ha)]
      exact ⟨hreg.1,e⟩
    simp only [toward,Set.mem_ofPred_eq,hab,map_neg,neg_lt_neg_iff,not_lt]
    exact ⟨le_of_lt,fun h => h.lt_of_ne hne.symm⟩
  have hcard : Nat.card (part t z (S ∩ toward z p R)) =
      Nat.card (part t z (S \ toward z p R)) := by
    refine le_antisymm (part_opposite hp hr hw ht hz hsign)
      (part_opposite hp hr hw ht hz fun a b hab => ?_)
    exact (hsign b a (by rw [hab,neg_neg])).symm
  rw [t.wallParam_eq_sqrt hZ,wallGrade_eq_part ht hz hH hZ,
    part_split t z _ (stable_toward hz hreg.1) S,← hcard,Nat.cast_mul,← sq,
    Real.sqrt_sq (by positivity),Set.inter_comm S]

/-- The product over walls through a position counts the moving coordinates of
its depth-zero grade on the side of a regular position. -/
theorem wallProduct : WallProductStatement.{i,x,y,r,u} := by
  intro D I R k _ _ F _ _ _ _ A B P C W t N z p hp hr hw ht hz hreg
  classical
  let walls := {H | t.IsWall H ∧ z ∈ H}
  have hf : walls.Finite := by
    refine (Set.finite_range (level t z)).subset ?_
    rintro H ⟨⟨a,c,rfl,-,-⟩,hZ⟩
    refine ⟨a,?_⟩
    unfold level
    rw [show z (D.datum.root a) = c from hZ.2]
  have hle (a : R) (ha : a ∈ toward z p R) (ho : t.Occurs z 0 a) :
      level t z a ∈ hf.toFinset := by
    rw [Set.Finite.mem_toFinset]
    have hza : z ∈ level t z a := ⟨hz,rfl⟩
    exact ⟨⟨a,_,rfl,⟨z,hza,ho⟩,p,hreg.1,fun h => (ne_of_gt ha) h.2⟩,hza⟩
  change (∏ᶠ H ∈ walls, t.wallParam H) = _
  rw [finprod_mem_eq_finite_toFinset_prod _ hf,
    ← part_product t z _ (level t z) (level_index hz) hf.toFinset hle,Nat.cast_prod]
  refine Finset.prod_congr rfl fun H hH => ?_
  have h : H ∈ walls := hf.mem_toFinset.mp hH
  exact wallParam_eq_part hp hr hw ht hz hreg h.1 h.2

end Langlands.Endoscopy.Weighted.Facet.Iwahori
