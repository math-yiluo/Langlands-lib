import Langlands.Endoscopy.Weighted.FacetHeckeReflection
import Langlands.Endoscopy.Weighted.FacetHeckeAdjacent
import Langlands.Endoscopy.Weighted.FacetHeckeDescentStatement
import Langlands.Endoscopy.Weighted.FacetAlcovePanel
import Langlands.Endoscopy.Weighted.FacetAlcoveStrict
import Langlands.Endoscopy.Weighted.FacetIwahoriLiftProof
import Langlands.Endoscopy.Weighted.FacetIwahoriBruhatProof

/-! # Simple reflections and descent from the panel subgroups -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u w
variable {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k]
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {t : Transport R k}
  {v₀ c p y : ToralPoint D ℚ} {H : Set (ToralPoint D ℚ)}

namespace Transport

private theorem metWalls_image_subset (s : t.iwahoriWeyl v₀)
    (hs : ∀ J, t.IsWall J → t.IsWall (s.val.symm '' J)) (hc : t.Position c) (hp : t.Position p)
    (hf : s.val p = p) (hfp : ∀ x ∈ H, s.val x = x) (h : t.metWalls c p ⊆ {H}) :
    t.metWalls p (s.val c) ⊆ {H} := by
  rintro J ⟨hJ, x, hx, hxJ⟩
  rw [segment_symm, ← hf, ← iwahoriWeyl_image_segment s hc hp] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  have hJH : s.val.symm '' J = H := h ⟨hs _ hJ, z, hz, s.val z, hxJ, s.val.symm_apply_apply _⟩
  have he : s.val '' H = H := by
    have hi : Set.EqOn s.val id H := hfp
    rw [hi.image_eq, Set.image_id]
  change J = H
  calc J = s.val '' (s.val.symm '' J) := by simp [Set.image_image]
       _ = H := by rw [hJH, he]

/-- A nontrivial pointwise stabilizer of the unique separating wall of two
adjacent alcoves gives a simple reflection. -/
theorem reflection_of_adjacent (he : t.Invariant e) (hc : t.Regular c) (hy : t.Regular y)
    (hcy : t.crossingWalls c y = {H}) (s : t.iwahoriWeyl v₀) (hs : s ≠ 1)
    (hwall : ∀ (n : t.iwahoriWeyl v₀) J, t.IsWall J → t.IsWall (n.val '' J))
    (hf : ∀ u ∈ H, s.val u = u) : t.IsReflection c s ∧ t.crossingWalls c (s.val c) = {H} := by
  have hH : H ∈ t.crossingWalls c y := hcy.symm ▸ Set.mem_singleton H
  obtain ⟨v, hv, hv'⟩ := hH.2.2.2
  have hpos := hc.1.segment hy.1 hv
  have h₁ : t.metWalls c v ⊆ {H} := by
    rw [← hcy, ← metWalls_eq_crossingWalls hc hy]
    exact metWalls_sub hv
  have h₂ := metWalls_image_subset s (hwall s⁻¹) hc.1 hpos (hf v hv') hf h₁
  have hsc := regular_of_wall_image hwall s hc
  have hsep := separates_of_fixes_wall he s hs hH.1 hf hc.1 hH.2.1
  have h : t.crossingWalls c (s.val c) = {H} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨hH.1, hsep⟩)
    rw [← metWalls_eq_crossingWalls hc hsc]
    exact (metWalls_triangle hc.1 hpos hsc.1).trans (Set.union_subset h₁ h₂)
  exact ⟨⟨congrArg Subtype.val (mul_eq_one_of_fixes_wall he s s hs hs hH.1 hf hf),
    Set.ncard_eq_one.mpr ⟨H, h⟩, H, hH.1, hf⟩, h⟩

theorem IsReflection.ne_identity {s : t.iwahoriWeyl v₀} (h : t.IsReflection c s) : s ≠ 1 := by
  intro he
  have hc : (t.crossingWalls c (s.val c)).ncard = 1 := h.2.1
  obtain ⟨J, hJ⟩ := Set.ncard_eq_one.mp hc
  obtain ⟨_, hn, _, z, hz, hz'⟩ := (Set.eq_singleton_iff_unique_mem.mp hJ).1
  rw [he] at hz
  change z ∈ segment ℚ c c at hz
  have hez : z = c := by simpa using hz
  exact hn (hez ▸ hz')

theorem IsReflection.crossing_eq (he : t.Invariant e) (hc : t.Regular c) {s : t.iwahoriWeyl v₀}
    (hs : t.IsReflection c s) (hH : t.IsWall H) (hf : ∀ u ∈ H, s.val u = u) :
    t.crossingWalls c (s.val c) = {H} := by
  have hmem : H ∈ t.crossingWalls c (s.val c) :=
    ⟨hH, separates_of_fixes_wall he s hs.ne_identity hH hf hc.1 (hc.2 H hH)⟩
  have hlen : (t.crossingWalls c (s.val c)).ncard = 1 := hs.2.1
  obtain ⟨J, heq⟩ := Set.ncard_eq_one.mp hlen
  rw [heq] at hmem
  have he : H = J := hmem
  rwa [he]

theorem distance_step (hfin : ∀ x y, t.Position x → t.Position y → (t.crossingWalls x y).Finite)
    (hwall : ∀ (n : t.iwahoriWeyl v₀) J, t.IsWall J → t.IsWall (n.val '' J))
    (hc : t.Regular c) (hp : t.Regular p) {s : t.iwahoriWeyl v₀}
    (hs : t.IsReflection c s) (hsc : t.crossingWalls c (s.val c) = {H})
    (hH : H ∈ t.crossingWalls c p) :
    (t.crossingWalls c p).ncard = (t.crossingWalls c (s.val p)).ncard + 1 := by
  have hreg := regular_of_wall_image hwall s hc
  have hd : Disjoint (t.crossingWalls c (s.val c)) (t.crossingWalls (s.val c) p) := by
    rw [hsc, Set.disjoint_singleton_left, crossingWalls_comm t (s.val c) p,
      crossingWalls_triangle hp hc hreg, crossingWalls_comm t p c, hsc]
    simp [hH]
  have he := crossingWalls_ncard_image hwall s hreg.1 hp.1
  have hsq : s.val (s.val c) = c := congrArg (fun n : Equiv.Perm (ToralPoint D ℚ) => n c) hs.1
  rw [hsq] at he
  rw [(crossingWalls_add_iff hfin hc hreg hp).mpr hd, hsc, Set.ncard_singleton, ← he, add_comm]

end Transport

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {W : Words I} {N : ℕ}

namespace Chart

theorem one_lifts_one (C : Chart R P) (t : Transport R k) : C.Lifts t 1 1 :=
  fun v _ => Chart.carries_self_iff.mpr ((C.mem_fixer v 1).mp (C.fixer v).one_mem)

theorem Lifts.inv_mul_mem_alcoveFixer {n : Equiv.Perm (ToralPoint D ℚ)}
    {g h : rationalPoints C.G} (hg : C.Lifts t n g) (hh : C.Lifts t n h) (c : ToralPoint D ℚ) :
    h⁻¹ * g ∈ C.alcoveFixer t c := by
  simp only [alcoveFixer, Subgroup.mem_iInf, mem_fixer]
  intro v hv
  exact carries_self_iff.mp ((hg v hv.1).trans (hh v hv.1).symm)

theorem Lifts.mem_alcoveFixer_of_one {g : rationalPoints C.G} (hg : C.Lifts t 1 g)
    (c : ToralPoint D ℚ) : g ∈ C.alcoveFixer t c := by
  simpa using hg.inv_mul_mem_alcoveFixer (C.one_lifts_one t) c

end Chart

namespace Inherited

variable [FiniteDimensional ℝ V]

theorem wall_image_of_lifts (hL : IwahoriWeylLiftStatement.{i,x,y,r,u,w})
    (hN : WaldspurgerGood N (ringChar k)) (hD : Module.finrank ℤ D.X ≤ N)
    (he : t.Invariant e) (h₀ : t.Position v₀) (Y : Inherited t S W v₀ e P)
    (n : t.iwahoriWeyl v₀) (J) (hJ : t.IsWall J) : t.IsWall (n.val '' J) := by
  obtain ⟨g, _, hg⟩ := (hL hN hD he h₀ Y).1 n
  exact Chart.Lifts.isWall_image (n := n) hg Y.realizes Y.f hJ

/-- A wall adjacent to the base alcove has a simple reflection in the common group. -/
theorem adjacent_reflection_of_bruhat (hB : IwahoriBruhatStatement.{i,x,y,r,u,w})
    (hL : IwahoriWeylLiftStatement.{i,x,y,r,u,w}) (hN : WaldspurgerGood N (ringChar k))
    (hD : Module.finrank ℤ D.X ≤ N) (he : t.Invariant e) (h₀ : t.Position v₀)
    (hc : t.Regular c) (hcl : t.InClosure v₀ c) (Y : Inherited t S W v₀ e P)
    (hy : t.Regular y) (hsep : t.crossingWalls c y = {H}) :
    ∃ s : t.iwahoriWeyl v₀, t.IsReflection c s ∧ t.crossingWalls c (s.val c) = {H} := by
  obtain ⟨L, hI, hJ, hfix⟩ := Y.realizes.exists_panelSubgroup h₀ hc hy hsep
  have hstrict := Y.realizes.alcoveFixer_not_le_of_adjacent hN hD Y.words Y.f hy hc ⟨H, hsep⟩
  have hx : ∃ x ∈ Y.C.alcoveFixer t y, x ∉ Y.C.alcoveFixer t c := by
    by_contra! h
    exact hstrict (fun _ hm => h _ hm)
  obtain ⟨x, hxy, hxc⟩ := hx
  obtain ⟨s, ⟨g, hg, a, ha, b, hb, rfl⟩, _⟩ := hB hN hD he h₀ hc hcl Y x
  have hL' : g ∈ L := (L.mul_mem_cancel_left (hI ha)).mp
    ((L.mul_mem_cancel_right (hI hb)).mp (hJ hxy))
  have hs : s ≠ 1 := by
    intro heq
    subst s
    have hg' := Chart.Lifts.mem_alcoveFixer_of_one hg c
    exact hxc ((Y.C.alcoveFixer t c).mul_mem ((Y.C.alcoveFixer t c).mul_mem ha hg') hb)
  exact ⟨s, Transport.reflection_of_adjacent he hc hy hsep s hs
    (wall_image_of_lifts hL hN hD he h₀ Y) ((hfix s g hg).mp hL')⟩

/-- One step towards the base alcove, for any regular target position. -/
theorem exists_alcove_step_of_bruhat (hB : IwahoriBruhatStatement.{i,x,y,r,u,w})
    (hL : IwahoriWeylLiftStatement.{i,x,y,r,u,w}) (hN : WaldspurgerGood N (ringChar k))
    (hD : Module.finrank ℤ D.X ≤ N) (he : t.Invariant e) (h₀ : t.Position v₀)
    (hc : t.Regular c) (hcl : t.InClosure v₀ c) (Y : Inherited t S W v₀ e P)
    (hp : t.Regular p)
    (hpos : 0 < Nat.card {J : Set (ToralPoint D ℚ) // t.IsWall J ∧ Separates J c p}) :
    ∃ s : t.iwahoriWeyl v₀, t.IsReflection c s ∧
      Nat.card {J : Set (ToralPoint D ℚ) // t.IsWall J ∧ Separates J c p} =
      Nat.card {J : Set (ToralPoint D ℚ) // t.IsWall J ∧ Separates J c (s.val p)} + 1 := by
  obtain ⟨⟨J, hJ⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  obtain ⟨H, hH, y, hy, hsep⟩ := Transport.exists_adjacent
    (fun _ _ hx hy => Y.realizes.finite_walls_segment hx hy) hc hp ⟨J, hJ⟩
  obtain ⟨s, hs, hsc⟩ := adjacent_reflection_of_bruhat hB hL hN hD he h₀ hc hcl Y hy hsep
  exact ⟨s, hs, Transport.distance_step (fun _ _ hx hy => Y.realizes.finite_separating_walls hx hy)
    (wall_image_of_lifts hL hN hD he h₀ Y) hc hp hs hsc hH⟩

theorem exists_right_descent_of_bruhat (hB : IwahoriBruhatStatement.{i,x,y,r,u,w})
    (hL : IwahoriWeylLiftStatement.{i,x,y,r,u,w}) (hN : WaldspurgerGood N (ringChar k))
    (hD : Module.finrank ℤ D.X ≤ N) (he : t.Invariant e) (h₀ : t.Position v₀)
    (hc : t.Regular c) (hcl : t.InClosure v₀ c) (Y : Inherited t S W v₀ e P)
    (n : t.iwahoriWeyl v₀) (hn : 0 < t.length c n) :
    ∃ s : t.iwahoriWeyl v₀, t.IsReflection c s ∧ t.length c n = t.length c ↑(n * s) + 1 := by
  have hw := wall_image_of_lifts hL hN hD he h₀ Y
  have hne := Transport.length_inverse_eq hw hc.1 n
  have hp := Transport.regular_of_wall_image hw n⁻¹ hc
  obtain ⟨s, hs, hd⟩ := exists_alcove_step_of_bruhat hB hL hN hD he h₀ hc hcl Y hp
    (show 0 < t.length c ↑n⁻¹ by rwa [hne])
  have hs' : s⁻¹ = s := inv_eq_of_mul_eq_one_right (Subtype.ext hs.1 : s * s = 1)
  refine ⟨s, hs, ?_⟩
  rw [← Transport.length_inverse_eq hw hc.1 (n * s), mul_inv_rev, hs', ← hne]
  exact hd

end Inherited

theorem alcoveStep_of_bruhat (hB : IwahoriBruhatStatement.{i,x,y,r,u,w})
    (hL : IwahoriWeylLiftStatement.{i,x,y,r,u,w}) : AlcoveStepStatement.{i,x,y,r,u,w} := by
  intro D I R S k _ _ F _ _ _ _ A B P V _ _ _ e W t v₀ c p N hN hD he h₀ hc hcl Y hp hpos
  exact Inherited.exists_alcove_step_of_bruhat hB hL hN hD he h₀ hc hcl Y hp hpos

theorem alcoveStep : AlcoveStepStatement.{i,x,y,r,u,w} :=
  alcoveStep_of_bruhat iwahoriBruhat iwahoriWeylLift

namespace Inherited

variable [FiniteDimensional ℝ V]

/-- Reflect a regular point across a base wall to decrease its distance by one. -/
theorem exists_alcove_step (hN : WaldspurgerGood N (ringChar k))
    (hD : Module.finrank ℤ D.X ≤ N) (he : t.Invariant e) (h₀ : t.Position v₀)
    (hc : t.Regular c) (hcl : t.InClosure v₀ c) (Y : Inherited t S W v₀ e P)
    (hp : t.Regular p)
    (hpos : 0 < Nat.card {J : Set (ToralPoint D ℚ) // t.IsWall J ∧ Separates J c p}) :
    ∃ s : t.iwahoriWeyl v₀, t.IsReflection c s ∧
      Nat.card {J : Set (ToralPoint D ℚ) // t.IsWall J ∧ Separates J c p} =
      Nat.card {J : Set (ToralPoint D ℚ) // t.IsWall J ∧ Separates J c (s.val p)} + 1 :=
  alcoveStep hN hD he h₀ hc hcl Y hp hpos

end Inherited

end Langlands.Endoscopy.Weighted.Facet
