import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviTrace
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFinePositions

/-! # Absolute lines crossed by a relative Weyl element -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive ClassicalTits ClassicalWeight LiftScalar ClassicalPinned ClassicalAdjoint
open SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped _root_.Matrix Classical Pointwise

variable {n : ℕ} {κ : Kind} {L M N : Levi κ n} {p q : Signed n}

/-- Positive absolute coroots sent to negative ones. -/
def crossedLines (κ : Kind) (p : Signed n) : Finset (Lattice n) :=
  (positive κ n).filter fun α => -p.act α ∈ positive κ n

section Grading

variable {𝔸 G : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} {S : ParabolicPair R}
  {j k : CompactLabel S} (H : PinnedPath.Paths L M N p q)
  (D : RelativeGrading j k H.P) (hL : L.Standard) (hp : L.Relative M p)

include H in
private theorem transport_ne {α : Lattice n} (hne : restrict L α ≠ 0) :
    restrict M (p.act α) ≠ 0 := by
  rw [H.weights.step₁.comm]
  intro he
  apply hne
  funext y
  rw [← H.weights.step₁.eval (restrict L α) y, he]
  rfl

include hL hp

theorem RelativeGrading.mem_crossedLines {α : Lattice n} (hα : α ∈ positive κ n) :
    α ∈ crossedLines κ p ↔ restrict L α ∈ H.P.P₁ ∧
      D.weights.dir (restrict L α) ∈ (labeling S).crossings (baseLabel S) j := by
  have ha : p.act α ∈ positive κ n ∪ -positive κ n := by
    rw [← H.folded.act₁, ← H.folded.abs₂]
    exact H.A.maps₁ α (Finset.mem_union_left _ (H.folded.abs₁.symm ▸ hα))
  have hd : Disjoint (positive κ n) (-positive κ n) := by
    rw [← H.folded.abs₁]
    exact H.A.disj₁
  rw [crossedLines, Finset.mem_filter, and_iff_right hα, RootArrangement.Labeling.mem_crossings]
  constructor
  · intro hn
    have hne : restrict L α ≠ 0 := fun he => Finset.disjoint_left.mp hd
      (ClassicalWeight.based hL hp α hα he) (Finset.mem_neg'.mpr hn)
    have hβ : restrict L α ∈ H.P.P₁ := by
      rw [H.weights.first]
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ hα⟩
    have hs : restrict L α ∈ H.P.support := Finset.mem_union_left _ hβ
    refine ⟨hβ, (D.weights.start _ hs).mp hβ, fun hj =>
      Finset.disjoint_left.mp H.P.disj₂ ((D.weights.middle _ hs).mpr hj) ?_⟩
    rw [Finset.mem_neg', H.weights.middle, ← H.weights.step₁.comm, ← map_neg]
    exact Finset.mem_erase.mpr ⟨by rw [map_neg, neg_ne_zero]; exact transport_ne H hne,
      Finset.mem_image_of_mem _ hn⟩
  · rintro ⟨hβ, _, hn⟩
    rcases Finset.mem_union.mp ha with ha|ha
    · exfalso
      apply hn
      apply (D.weights.middle _ (Finset.mem_union_left _ hβ)).mp
      rw [H.weights.first] at hβ
      rw [H.weights.middle, ← H.weights.step₁.comm]
      exact Finset.mem_erase.mpr ⟨transport_ne H (Finset.mem_erase.mp hβ).1,
        Finset.mem_image_of_mem _ ha⟩
    · exact Finset.mem_neg'.mp ha

variable {δ : Module.Dual ℝ S.splitPart}
  (hc : (labeling S).crossings (baseLabel S) j = {δ})

include hc in
theorem RelativeGrading.crossedLines_fibre {α : Lattice n} (hα : α ∈ positive κ n) :
    α ∈ crossedLines κ p ↔ restrict L α ∈ D.weights.fibre δ := by
  have hδ := ((labeling S).mem_crossings (baseLabel S) j).mp
    (show δ ∈ (labeling S).crossings (baseLabel S) j by rw [hc]; exact Finset.mem_singleton_self _)
  rw [D.mem_crossedLines H hL hp hα, hc, Finset.mem_singleton, Path.Rays.fibre, Finset.mem_filter]
  exact ⟨fun ⟨h, he⟩ => ⟨Finset.mem_union_left _ h, he⟩,
    fun ⟨h, he⟩ => ⟨(D.weights.start _ h).mpr (he.symm ▸ hδ.1), he⟩⟩

include hc in
theorem RelativeGrading.diagonalTrace_crossed (t : ℝ) (d : Fin n → ℂˣ) :
    D.diagonalTrace L δ t d = ∑ α ∈ crossedLines κ p,
      (t : ℂ) ^ (D.degree (restrict L α)).val * ((torusOf d α).toMul : ℂ) := by
  have hmap : ∀ α ∈ crossedLines κ p, restrict L α ∈ D.weights.fibre δ :=
    fun _ ha => (D.crossedLines_fibre H hL hp hc (Finset.mem_filter.mp ha).1).mp ha
  rw [← Finset.sum_fiberwise_of_maps_to hmap, diagonalTrace]
  apply Finset.sum_congr rfl
  intro β hβ
  have he : (crossedLines κ p).filter (fun α => restrict L α = β) = lines L β := by
    ext α
    rw [lines, Finset.mem_filter, Finset.mem_filter]
    exact ⟨fun ⟨ha, e⟩ => ⟨(Finset.mem_filter.mp ha).1, e⟩,
      fun ⟨ha, e⟩ => ⟨(D.crossedLines_fibre H hL hp hc ha).mpr (e.symm ▸ hβ), e⟩⟩
  rw [he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α ha
  rw [(Finset.mem_filter.mp ha).2]

end Grading

namespace PinnedPath

variable {K E : Type*} [RCLike K] [RCLike E]
  [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {S U V : ParabolicPair R} {F : Frame κ n E G}
  {a : WeylLift S U} {b : WeylLift U V} {w : WeylLift S V}
  (Z : PinnedPath L M N p q F a b w) (H : Paths L M N p q) (e : ℝˣ)
  {Γ : Finset (Module.Dual ℝ S.splitPart)} {ι : Module.Dual ℝ S.splitPart → Lattice n}

local notation "D" => Z.grading H e

/-- A choice of positive absolute line in each of the specified directions. -/
def LineIndex (Γ : Finset (Module.Dual ℝ S.splitPart))
    (ι : Module.Dual ℝ S.splitPart → Lattice n) : Prop :=
  ∀ γ ∈ Γ, ι γ ∈ positive κ n ∧ restrict L (ι γ) ∈ H.P.P₁ ∧
    (D).weights.dir (restrict L (ι γ)) = γ

theorem exists_lineIndex (hd : RootModel.EvenEntries L R)
    (hΓ : ∀ γ ∈ Γ, γ ∈ (labeling S).pos (baseLabel S)) :
    ∃ ι, Z.LineIndex H e Γ ι := by
  have h : ∀ γ ∈ Γ, ∃ α ∈ positive κ n, restrict L α ∈ H.P.P₁ ∧
      (D).weights.dir (restrict L α) = γ := by
    intro γ hγ
    rw [H.weights.first]
    exact Z.root.positive_direction Z.hL Z.shape hd (hΓ _ hγ)
  choose! ι ha hb hc using h
  exact ⟨ι, fun γ hγ => ⟨ha γ hγ, hb γ hγ, hc γ hγ⟩⟩

variable (hs : L.splitCenter = ⊤) (hi : Z.LineIndex H e Γ ι)

include hs hi

theorem lineIndex_unique {γ : Module.Dual ℝ S.splitPart} (hγ : γ ∈ Γ)
    {α : Lattice n} (hβ : restrict L α ∈ H.P.P₁)
    (he : (D).weights.dir (restrict L α) = γ) : ι γ = α := by
  apply restrict_injective hs
  obtain ⟨_, hi', he'⟩ := hi γ hγ
  rw [H.weights.first] at hβ hi'
  exact Z.root.readsRoots.ray_injective Z.hL (Z.root.regular Z.hL) hs hi' hβ (he'.trans he.symm)

theorem sum_crossedLines (hΓ : Γ = (labeling S).crossings (baseLabel S) (atLift a Z.ha))
    {T : Type*} [AddCommMonoid T] (f : Lattice n → T) :
    ∑ α ∈ crossedLines κ p, f α = ∑ γ ∈ Γ, f (ι γ) := by
  symm
  apply Finset.sum_bij (fun γ _ => ι γ)
  · intro γ hγ
    obtain ⟨ha, hb, hc⟩ := hi γ hγ
    rw [(D).mem_crossedLines H Z.hL Z.hp ha, hc, ← hΓ]
    exact ⟨hb, hγ⟩
  · intro γ hγ γ' hγ' he
    have hc := (hi γ hγ).2.2
    rw [he, (hi γ' hγ').2.2] at hc
    exact hc.symm
  · intro α hα
    obtain ⟨hb, hc⟩ := ((D).mem_crossedLines H Z.hL Z.hp (Finset.mem_filter.mp hα).1).mp hα
    rw [← hΓ] at hc
    exact ⟨_, hc, Z.lineIndex_unique H e hs hi hc hb rfl⟩
  · intro γ _
    rfl

end PinnedPath

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
