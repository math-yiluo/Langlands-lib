import Langlands.Endoscopy.GenericIntertwining.ClassicalPinned
import Langlands.Endoscopy.GenericIntertwining.ClassicalOrbitFibreProof
import Langlands.Endoscopy.GenericIntertwining.SignedOrbitClassProof

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits LiftScalar ClassicalWeight ClassicalFold VirtualRepresentation
open scoped Classical Pointwise

universe u v

namespace ClassicalPinned

variable {k : Kind} {n : ℕ} {L : Levi k n}
  {G : Type u} [Group G] [TopologicalSpace G] {η : G →ₜ* ℂˣ}

private theorem invol (hf : Form L) (α : Lattice n) :
    L.galois.act (L.galois.act α) = α := by
  rcases hf with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [h, h]
  · funext i
    simp only [h]
    split <;> simp
  · funext i
    simp [h]

/-- Choose opposite signs on exchanged lines. At a fixed line the
sign is determined by the diagram action on the pinned Lie algebra. -/
private def marked (L : Levi k n) (α : Lattice n) : Bool :=
  if L.galois.act α = α then decide (OddUnitary L)
  else decide (WellOrderingRel α (L.galois.act α))

private theorem marked_move (hf : Form L) {α : Lattice n} (h : L.galois.act α ≠ α) :
    marked L (L.galois.act α) = !(marked L α) := by
  rw [marked, marked, invol hf, ite_eq_right h.symm, ite_eq_right h]
  rcases trichotomous_of WellOrderingRel α (L.galois.act α) with hr | hr | hr
  · have hn : ¬WellOrderingRel (L.galois.act α) α := asymm hr
    simp [hr, hn]
  · exact (h hr.symm).elim
  · have hn : ¬WellOrderingRel α (L.galois.act α) := asymm hr
    simp [hr, hn]

private def line (L : Levi k n) (η : G →ₜ* ℂˣ) (α : Lattice n) : Classes.{u,v} G :=
  ExactGrothendieckGroup.characterClass (SignedOrbit.character η (marked L α))

private theorem row (hf : Form L) (hη : η ^ 2 = 1) {β : Weight n}
    {V : FiniteRepresentation.{0,u,v} ℂ G} (hV : V.IsContinuous) (hb : RootBasis L η β V) :
    ExactGrothendieckGroup.ofRepresentation
      (fun W : FiniteRepresentation.{0,u,v} ℂ G => W.IsContinuous) ⟨V,hV⟩ =
      ∑ α ∈ lines L β, line L η α := by
  obtain ⟨σ, B, c, hs, hc, hfix, ha⟩ := hb
  let s : ↥(lines L β) → Bool := fun j => marked L j.val
  have hmono : SignedOrbit.Monomial V η σ s B c := by
    refine ⟨?_, ?_, hc, ?_, ha⟩
    · intro j
      exact Subtype.ext (by rw [hs, hs, invol hf])
    · intro j hj
      dsimp only [s]
      rw [hs]
      exact marked_move hf (fun h => hj (Subtype.ext ((hs j).trans h)))
    · intro j hj
      have hj' : L.galois.act j.val = j.val := (hs j).symm.trans (congrArg Subtype.val hj)
      rw [hfix j hj]
      simp [s, marked, hj', SignedOrbit.sign]
  rw [signedOrbitClass V hV η hη σ s B c hmono]
  exact Finset.sum_attach (lines L β) (line L η)

private theorem pair_sum (hf : Form L) (η : G →ₜ* ℂˣ) {α : Lattice n}
    (hm : L.galois.act α ≠ α) :
    line.{u,v} L η α + line L η (L.galois.act α) = Shape.pinned η .pair := by
  rw [line, line, marked_move hf hm, Shape.pinned]
  cases marked L α <;> simp [SignedOrbit.character, add_comm]

private theorem column (hL : L.Standard) (hf : Form L) (η : G →ₜ* ℂˣ)
    {z : Lattice n} (hz : z ∈ labels L) :
    Shape.pinned.{u,v} η (shape L z) = ∑ α ∈ fibre L z, line L η α := by
  obtain ⟨he, ⟨hu, hp, hfib⟩ | ⟨α, _, hm, _, h⟩⟩ := classicalOrbitFibre k n L hL hf z hz
  · simp [shape, hz, hu, hp, hfib, line, marked, he, SignedOrbit.character, Shape.pinned]
  · have hn : α ∉ ({L.galois.act α} : Finset _) := by simpa using hm.symm
    rcases h with ⟨hp, hfib⟩ | ⟨hu, hp, hfib⟩
    · rw [hfib, Finset.sum_insert hn, Finset.sum_singleton, pair_sum hf η hm]
      simp [shape, hz, hp]
    · have hza : z ≠ α := fun e => hm (e ▸ he)
      have hzs : z ≠ L.galois.act α := by
        intro h'
        rw [h', invol hf] at he
        exact hm he.symm
      have hn' : z ∉ ({α, L.galois.act α} : Finset _) := by simp [hza, hzs]
      rw [hfib, Finset.sum_insert hn', Finset.sum_insert hn, Finset.sum_singleton,
        pair_sum hf η hm]
      simp only [shape, ite_eq_left hz, ite_eq_left hp, ite_eq_left hu, Shape.pinned,
        line, marked, ite_eq_left he, decide_eq_true hu, SignedOrbit.character,
        ite_true]
      abel

theorem shape_neg {z : Lattice n} (h : Disjoint (labels L) (-labels L))
    (hz : z ∈ labels L) : shape L (-z) = shape L z := by
  have hn : -z ∉ labels L := fun e => Finset.disjoint_left.mp h hz
    (Finset.mem_neg.mpr ⟨-z, e, neg_neg z⟩)
  simp [shape, hz, hn]

end ClassicalPinned

open ClassicalPinned

theorem classicalPinned : ClassicalPinnedStatement := by
  intro G _ _ η hη k n L M N hL hf a b P x c A R hP hR V hV hb
  let S := returning k a b
  have zmem {z} (hz : z ∈ R.returning) : z ∈ labels L := by
    rw [← hR.rel₁]
    exact (Finset.mem_filter.mp hz).2.1
  have maps₁ (α : Lattice n) (h : α ∈ S) : restrict L α ∈ P.returning := by
    rw [← hP.image]
    exact Finset.mem_image_of_mem _ h
  have maps₂ (α : Lattice n) (h : α ∈ S) : fold L α ∈ R.returning := by
    rw [hR.image]
    exact Finset.mem_image_of_mem _ h
  refine ⟨fun β z => ∑ α ∈ (S.filter fun α => restrict L α = β).filter
    (fun α => fold L α = z), line L η α, ?_, ?_, ?_⟩
  · intro β hβ
    rw [row hf hη (hV β) (hb β hβ), lines, ← hP.full β hβ]
    exact (Finset.sum_fiberwise_of_maps_to
      (fun α h => maps₂ α (Finset.mem_filter.mp h).1) (line L η)).symm
  · intro z hz
    rw [column hL hf η (zmem hz), fibre, ← hR.full z hz]
    rw [← Finset.sum_fiberwise_of_maps_to (s := S.filter fun α => fold L α = z)
      (fun α h => maps₁ α (Finset.mem_filter.mp h).1) (line L η)]
    exact Finset.sum_congr rfl fun β _ => by
      simp only [Finset.filter_filter, and_comm]
  · intro z hz
    exact shape_neg (by rw [← hR.rel₁]; exact R.disj₁) (zmem hz)

end Langlands.Endoscopy.GenericIntertwining
