import Langlands.Endoscopy.Transfer.OrbitPolynomialSupport
import Langlands.AlgebraicGeometry.PointTopology.NormedFinitePointProper
import Langlands.Galois.Local.AbsoluteDefinitions

/-! # Root bounds for norm parameters and localization of matching -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology
namespace Langlands.Endoscopy.Transfer.OrbitPolynomial
open Langlands.GroupScheme SimultaneousTransfer Langlands.AlgebraicGeometry.PointTopology
open scoped SimultaneousTransfer.PointInstances
universe u v w

section
variable {F : Type u} [NormedField F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}
  {N : NormData α θ} {P : Type v} {Q : Type w} [TopologicalSpace P] [TopologicalSpace Q]
  {src : rationalPoints G → P} {tgt : rationalPoints H → Q}
  (M : Coordinates N src tgt)

private theorem specialize (i : M.Index) {s : P} {r : Q} (hr : r ∈ fiber N src tgt s) :
    (M.poly i s).Monic ∧
    (M.poly i s).natDegree = (prodXSubSMul M.Weyl M.A (M.fn i)).natDegree ∧
    (M.poly i s).IsRoot (M.coord r i) := by
  obtain ⟨p, δ, rfl, rfl, t, x, y, hx, hy⟩ := hr
  let e := algebraMap F (AlgebraicClosure F)
  have h := M.source i p t x hx
  have mono := prodXSubSMul.monic M.Weyl M.A (M.fn i)
  have hm : (M.poly i (src p)).Monic := by
    apply Polynomial.monic_of_injective e.injective
    rw [h]
    exact mono.map _
  refine ⟨hm, ?_, ?_⟩
  · rw [← hm.natDegree_map e, h, mono.natDegree_map]
  · apply e.injective
    rw [← Polynomial.eval_map_apply, h, M.target i δ _ y hy,
      Polynomial.eval_map_apply, prodXSubSMul.eval, map_zero, map_zero]

include M

private theorem finite_fiber (s : P) : (fiber N src tgt s).Finite := by
  classical
  have hf : {x : M.Index → F | ∀ i, x i ∈ (M.poly i s).roots.toFinset}.Finite :=
    Set.Finite.pi' (κ := fun _ : M.Index => F)
      (t := fun i => ((M.poly i s).roots.toFinset : Set F)) fun i => Finset.finite_toSet _
  refine (hf.preimage M.closed.injective.injOn).subset ?_
  intro r hr i
  obtain ⟨hm, _, he⟩ := specialize M i hr
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hm.ne_zero).mpr he)

private theorem bounded [ProperSpace F] {K : Set P} (hK : IsCompact K) :
    ∃ L : Set Q, IsCompact L ∧ ∀ s ∈ K, fiber N src tgt s ⊆ L := by
  have hb (i : M.Index) : ∃ c : ℝ, ∀ s ∈ K, ∀ r ∈ fiber N src tgt s, ‖M.coord r i‖ ≤ c := by
    let d := (prodXSubSMul M.Weyl M.A (M.fn i)).natDegree
    let b (s : P) : ℝ := 1 + ∑ n ∈ Finset.range d, ‖(M.poly i s).coeff n‖
    have h : Continuous b := continuous_const.add <|
      continuous_finsetSum _ fun n _ => (M.continuous i n).norm
    obtain ⟨c, hc⟩ := (hK.image h).isBounded.exists_norm_le
    refine ⟨c, fun s hs r hr => ?_⟩
    obtain ⟨hm, hd, he⟩ := specialize M i hr
    have bound := norm_root_le_one_add_sum (M.poly i s) hm (RingHom.id F)
      (x := M.coord r i) he
    rw [hd] at bound
    exact bound.trans ((le_abs_self (b s)).trans (hc _ ⟨s, hs, rfl⟩))
  choose c hc using hb
  let B (i : M.Index) := Metric.closedBall (0 : F) (c i)
  have hB : IsCompact (Set.univ.pi B) := isCompact_univ_pi fun i => isCompact_closedBall _ _
  refine ⟨_, M.closed.isCompact_preimage hB, ?_⟩
  intro s hs r hr i _
  exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hc i s hs r hr)

end

theorem support : SupportStatement.{u,v,w} := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ _ G H _ _ α θ N P Q _ _ src tgt M
    exact ⟨finite_fiber M, fun _ hK => bounded M hK⟩
  · intro conversion F _ _ _ _ _ X Y A P Q _ _ _ s t M f
    have eqs := (conversion X.G Y.H Y.J X.α Y.θ Y.φ A.N X.D Y.E Y.S A.A
      A.measures).2.2 X.d Y.s (fun p => NormData.consistent (A.reps p))
    constructor
    · rintro ⟨g, hg⟩ r
      exact ⟨g, Eventually.of_forall ((eqs.2.1 f g).mp hg)⟩
    intro germs
    let label := fun δ : A.N.rows Y.E => t.value (Y.E.project δ.val.val)
    obtain ⟨K, hK, bound⟩ := s.support X.d (X.tests.classOf f)
    have compact : ∃ L : Set Q, IsCompact L ∧ ∀ p ∈ K, fiber A.N s.value t.value p ⊆ L := by
      let := Langlands.LocalGalois.localNormedField F
      let : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
      exact bounded M hK
    obtain ⟨L, hL, h⟩ := compact
    have hsupport : ∀ δ : A.N.rows Y.E, A.rows.row δ f ≠ 0 → label δ ∈ L := by
      intro δ hd
      by_contra hn
      apply hd
      apply A.row_zero
      intro i hi
      by_contra he
      exact hn (h _ (bound i he) ⟨_, _, rfl, rfl, hi.2.2⟩)
    suffices ∃ g : Y.tests.Test, ∀ δ : A.N.rows Y.E, Y.tests.orbital δ.val g = A.rows.row δ f by
      obtain ⟨g, hg⟩ := this
      exact ⟨g, (eqs.2.1 f g).mpr hg⟩
    refine glueEvaluations label (fun δ => Y.tests.orbital δ.val)
      (fun {_} hU g => t.cut (S := Y.S) hU g) ?_ (fun δ => A.rows.row δ f)
      ⟨L, hL, hsupport⟩ ?_
    · intro U hU g δ dec
      let _ : Decidable (t.value (Y.E.project δ.val.val) ∈ U) := dec
      exact t.orbital Y.s hU g δ.val
    · intro r
      obtain ⟨g, hg⟩ := germs r
      obtain ⟨U, hU, ho, hr⟩ := eventually_nhds_iff.mp (eventually_comap.mp hg)
      exact ⟨U, hr, ho, g, fun δ hδ => hU (label δ) hδ δ rfl⟩
  · intro F _ G H J _ _ _ _ _ _ _ _ _ α θ φ N E V W _ _ _ _ _ _ P Q _ _ _ _ C M K hK
    obtain ⟨L, hL, h⟩ := bounded M hK
    exact ⟨L, hL, fun δ p hp hk => h _ hk ⟨_, _, rfl, rfl, hp.2.2⟩⟩

end Langlands.Endoscopy.Transfer.OrbitPolynomial
