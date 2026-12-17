import Langlands.Ngo.Hitchin.CameralIncidenceTangent
import Langlands.Ngo.Hitchin.WallDensity
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible

/-! # Smooth points in the incidence above a reflection wall -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.AlgebraicGeometry.Picard
namespace Langlands.Ngo.Hitchin.Wall

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : Type u} [Field k] {B U C T Z Y : Scheme.{u}}
local notation "K" => Spec (CommRingCat.of k)
local notation "D" => Spec (CommRingCat.of (DualNumber k))

/-- Fixing the value of a section at one point gives an irreducible space.
Use this to intersect two opens on the incidence while keeping the lift fixed. -/
private lemma fixed_value (f : T ⟶ C) (e : Z ⟶ C) (m : B ⟶ Z)
    [GeometricallyIrreducible (m ≫ e)] (v : K ⟶ T)
    (V Q : (pullback f e).Opens)
    (a : K ⟶ B) (ha : v ≫ f = (a ≫ m) ≫ e)
    (hV : pullback.lift v (a ≫ m) ha (IsLocalRing.closedPoint k) ∈ V)
    (a' : K ⟶ B) (ha' : v ≫ f = (a' ≫ m) ≫ e)
    (hQ : pullback.lift v (a' ≫ m) ha' (IsLocalRing.closedPoint k) ∈ Q) :
    ∃ z : ↥(pullback f e), z ∈ V ∧ pullback.fst f e z = v (IsLocalRing.closedPoint k) ∧ z ∈ Q := by
  let l := pullback.fst (m ≫ e) (v ≫ f)
  let r := pullback.snd (m ≫ e) (v ≫ f)
  let d := pullback.lift (r ≫ v) (l ≫ m) (by
    rw [Category.assoc, Category.assoc]
    exact (pullback.condition (f := m ≫ e) (g := v ≫ f)).symm) (f := f) (g := e)
  have ir : IrreducibleSpace ↥(pullback (m ≫ e) (v ≫ f)) :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton (f := r)
  have hits (W : (pullback f e).Opens) (c : K ⟶ B) (hc : v ≫ f = (c ≫ m) ≫ e)
      (h : pullback.lift v (c ≫ m) hc (IsLocalRing.closedPoint k) ∈ W) :
      (d ⁻¹' (W : Set _)).Nonempty := by
    let i := pullback.lift c (𝟙 K) (f := m ≫ e) (g := v ≫ f) (by
      rw [Category.id_comp, hc, Category.assoc])
    have hi : i ≫ d = pullback.lift v (c ≫ m) hc := by
      apply pullback.hom_ext <;> simp [d, r, l, i]
    refine ⟨i (IsLocalRing.closedPoint k), ?_⟩
    change (i ≫ d) _ ∈ W
    rwa [hi]
  obtain ⟨w, hw, hw'⟩ := nonempty_preirreducible_inter (V.isOpen.preimage d.continuous)
    (Q.isOpen.preimage d.continuous) (hits V a ha hV) (hits Q a' ha' hQ)
  refine ⟨d w, hw, ?_, hw'⟩
  change (d ≫ pullback.fst f e) w = _
  rw [show d ≫ pullback.fst f e = r ≫ v from pullback.lift_fst _ _ _, Scheme.Hom.comp_apply,
    Subsingleton.elim (r w) (IsLocalRing.closedPoint k)]

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

/-- The zero set of a single function, viewed in the spectrum scheme. -/
def wall (a : S) : Set (Spec (.of S)) := {v : PrimeSpectrum S | a ∈ v.asIdeal}

theorem closed_wall (a : S) : IsClosed (wall a) :=
  by
    have he : wall a = (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum S))ᶜ := by
      ext v
      change a ∈ (v : PrimeSpectrum S).asIdeal ↔ ¬ a ∉ (v : PrimeSpectrum S).asIdeal
      exact not_not.symm
    rw [he]
    exact (PrimeSpectrum.basicOpen a).isOpen.isClosed_compl

lemma sp_wall (v : S →ₐ[k] k) (a : S) :
    sp v (IsLocalRing.closedPoint k) ∈ wall a ↔ v a = 0 := by
  change v a ∈ IsLocalRing.maximalIdeal k ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]

/-- A point of a given open above a prime hypersurface can be moved within
that hypersurface to any prescribed dense principal open, then made closed. -/
private lemma good_closed [JacobsonSpace Y] (f : Y ⟶ Spec (.of S)) (hf : IsOpenMap f)
    (a d : S) (ha : Prime a) (hd : ¬a ∣ d) (V : Y.Opens) (y : Y) (hy : y ∈ V)
    (h : f y ∈ wall a) : ∃ z : Y, z ∈ V ∧ f z ∈ wall a ∧ f z ∉ wall d ∧ z ∈ closedPoints Y := by
  let w : PrimeSpectrum S := ⟨Ideal.span {a}, (Ideal.span_singleton_prime ha.ne_zero).mpr ha⟩
  have hw : w ⤳ f y := (PrimeSpectrum.le_iff_specializes _ _).mp ((Ideal.span_singleton_le_iff_mem _).mpr h)
  obtain ⟨z, hz, he⟩ := hw.mem_open (hf _ V.isOpen) ⟨y, hy, rfl⟩
  let U := (V : Set Y) ∩ f ⁻¹' (wall d)ᶜ
  have ho : IsOpen U := V.isOpen.inter ((closed_wall d).isOpen_compl.preimage f.continuous)
  have hne : (U ∩ f ⁻¹' wall a).Nonempty := by
    refine ⟨z, ⟨hz, ?_⟩, ?_⟩
    · change f z ∉ wall d
      rw [he]
      exact fun H => hd (Ideal.mem_span_singleton.mp H)
    · change f z ∈ wall a
      rw [he]
      exact Ideal.mem_span_singleton.mpr (dvd_refl _)
  obtain ⟨z', ⟨⟨hz', hd'⟩, ha'⟩, hc⟩ := nonempty_inter_closedPoints hne
    (ho.isLocallyClosed.inter ((closed_wall a).preimage f.continuous).isLocallyClosed)
  exact ⟨z', hz', ha', hd', hc⟩

/-- Interpolation in the chosen trivialization. The tangent may be prescribed
arbitrarily, with the parameter constant along the infinitesimal test. -/
def Jets {b : B ⟶ K} {u : U ⟶ K} (e : pullback b u ⟶ Spec (.of R)) : Prop :=
  ∀ (x : K ⟶ U) (hx : x ≫ u = 𝟙 _) (t : R →ₐ[k] DualNumber k),
    ∃ (a : K ⟶ B) (j : D ⟶ pullback b u),
      dualNumberAugmentation k ≫ j = a ≫ mark b x hx ∧
      j ≫ pullback.fst b u = dualNumberProjection k ≫ a ∧ j ≫ e = sp t

private lemma lift_mark {b : B ⟶ K} {u : U ⟶ K} (f : T ⟶ C) (e : pullback b u ⟶ C)
    (y : K ⟶ pullback f e) (hy : y ≫ pullback.snd f e ≫ pullback.fst b u ≫ b = 𝟙 _) :
    ∃ (x : K ⟶ U) (hx : x ≫ u = 𝟙 _) (a : K ⟶ B), y ≫ pullback.snd f e = a ≫ mark b x hx := by
  let z := y ≫ pullback.snd f e
  have h : z ≫ pullback.fst b u ≫ b = 𝟙 _ := by unfold z; rw [Category.assoc, hy]
  refine ⟨z ≫ pullback.snd b u, by rw [Category.assoc, ← pullback.condition, h],
    z ≫ pullback.fst b u, ?_⟩
  change z = _
  apply pullback.hom_ext
  · simp
  · simp only [Category.assoc, mark_snd]
    rw [← Category.assoc (pullback.fst b u), ← Category.assoc z, h, Category.id_comp]

private lemma point_on_wall {b : B ⟶ K} {u : U ⟶ K} [Smooth b] [Smooth u]
    (p : R →ₐ[k] S) [Smooth (Spec.algebraMap k S)] [LocallyOfFinitePresentation (sp p)]
    (e : pullback b u ⟶ Spec (.of R)) (he : e ≫ Spec.algebraMap k R = pullback.fst b u ≫ b)
    [Smooth e] (hg : ∀ (x : K ⟶ U) (hx : x ≫ u = 𝟙 _),
      GeometricallyIrreducible (mark b x hx ≫ e)) (hj : Jets (k := k) e)
    (V : (pullback (sp p) e).Opens) (y : K ⟶ pullback (sp p) e)
    (hy : y ≫ pullback.snd (sp p) e ≫ pullback.fst b u ≫ b = 𝟙 _)
    (hV : y (IsLocalRing.closedPoint k) ∈ V) (v : S →ₐ[k] k)
    (hv : y ≫ pullback.fst (sp p) e = sp v) (t : R →ₐ[k] DualNumber k) (ht : Supplement p v t) :
    ∃ z : ↥(pullback (sp p) e), z ∈ V ∧ pullback.fst (sp p) e z = sp v (IsLocalRing.closedPoint k) ∧
      z ∈ (pullback.snd (sp p) e ≫ pullback.fst b u).smoothLocus := by
  obtain ⟨x, hx, a, ha⟩ := lift_mark (sp p) e y hy
  have := hg x hx
  have ha' : sp v ≫ sp p = (a ≫ mark b x hx) ≫ e := by
    rw [← hv, ← ha, Category.assoc, Category.assoc, pullback.condition]
  have hya : pullback.lift (sp v) (a ≫ mark b x hx) ha' = y := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans hv.symm
    · exact (pullback.lift_snd _ _ _).trans ha.symm
  obtain ⟨c, j, hj₁, hj₂, hj₃⟩ := hj x hx t
  have hc : sp v ≫ sp p = (c ≫ mark b x hx) ≫ e := by
    rw [← hj₁, Category.assoc, hj₃, sp_comp]
    change sp _ = sp (TrivSqZeroExt.fstHom k k k) ≫ sp t
    rw [sp_comp, show (TrivSqZeroExt.fstHom k k k).comp t = v.comp p from AlgHom.ext ht.1]
  exact fixed_value (sp p) e (mark b x hx) (sp v) V _ a ha' (by rwa [hya]) c hc
    (smooth_incidence p e he v t ht _ hc j hj₁ (by simp [hj₂]) hj₃)

/-- Smooth points of the incidence are dense above a wall whenever a single
extra tangent direction suffices at general rational points of the wall. -/
theorem hits_wall [IsAlgClosed k] {b : B ⟶ K} {u : U ⟶ K} [Smooth b] [Smooth u]
    (p : R →ₐ[k] S) [Smooth (Spec.algebraMap k S)] [LocallyOfFinitePresentation (sp p)]
    (e : pullback b u ⟶ Spec (.of R)) (he : e ≫ Spec.algebraMap k R = pullback.fst b u ≫ b)
    [Smooth e] (hg : ∀ (x : K ⟶ U) (hx : x ≫ u = 𝟙 _),
      GeometricallyIrreducible (mark b x hx ≫ e)) (hj : Jets (k := k) e)
    (a : S) (ha : Prime a) (hs : ∃ d : S, ¬a ∣ d ∧ ∀ v : S →ₐ[k] k,
      v a = 0 → v d ≠ 0 → ∃ t, Supplement p v t)
    (V : (pullback (sp p) e).Opens) (y : ↥(pullback (sp p) e)) (hy : y ∈ V)
    (hw : pullback.fst (sp p) e y ∈ wall a) :
    ∃ z : ↥(pullback (sp p) e), z ∈ V ∧ pullback.fst (sp p) e z ∈ wall a ∧
      z ∈ (pullback.snd (sp p) e ≫ pullback.fst b u).smoothLocus := by
  let r := pullback.fst (sp p) e ≫ Spec.algebraMap k S
  have := LocallyOfFiniteType.jacobsonSpace r
  obtain ⟨d, hd, hs⟩ := hs
  obtain ⟨z, hz, hza, hzd, hzc⟩ := good_closed _ (pullback.fst (sp p) e).isOpenMap a d ha hd V y hy hw
  let i := pointOfClosedPoint r z hzc
  have hi : i ≫ pullback.fst (sp p) e ≫ Spec.algebraMap k S = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  have hz' : i (IsLocalRing.closedPoint k) = z := pointOfClosedPoint_apply _ _ _ _
  have hi' : i ≫ pullback.snd (sp p) e ≫ pullback.fst b u ≫ b = 𝟙 _ := by
    rw [← he, ← Category.assoc (pullback.snd _ _), ← pullback.condition, Category.assoc, sp_base, hi]
  obtain ⟨v, hv⟩ := exists_sp (k := k) (f := i ≫ pullback.fst (sp p) e) (by
    rw [Category.assoc, hi]; exact (Spec.map_id _).symm)
  have hpt : sp v (IsLocalRing.closedPoint k) = pullback.fst (sp p) e z := by
    rw [hv, Scheme.Hom.comp_apply, hz']
  obtain ⟨t, ht⟩ := hs v ((sp_wall v a).mp (by rwa [hpt]))
    (fun h => hzd (hpt ▸ (sp_wall v d).mpr h))
  obtain ⟨w, hw, hw', hw''⟩ := point_on_wall p e he hg hj V i hi' (by rwa [hz']) v hv.symm t ht
  exact ⟨w, hw, by rwa [hw', hpt], hw''⟩

end Langlands.Ngo.Hitchin.Wall
