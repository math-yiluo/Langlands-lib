import Langlands.Covering.KazhdanPatterson.KPLeviL2Product
import Langlands.Representation.Unitary.DiscretePartCriteria

/-! # Detecting an equivariant block map by discrete coordinate slices -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Function Filter Langlands.Analysis
open scoped _root_.InnerProductSpace

variable {k : ℕ} {X : Fin k → Type} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} {G : Fin k → Type} [∀ i, Group (G i)]
  {ρ : ∀ i, Representation ℂ (G i) (Lp ℂ 2 (μ i))}

/-- Almost every slice in each variable represents an element of the
corresponding discrete part. The reference points are full product tuples. -/
def HasDiscreteBlockSlices (ρ : ∀ i, Representation ℂ (G i) (Lp ℂ 2 (μ i)))
    (f : Lp ℂ 2 (Measure.pi μ)) : Prop :=
  ∀ i, ∀ᵐ x ∂Measure.pi μ, ∃ w ∈ discretePart (ρ i),
    (fun t => f (update x i t)) =ᵐ[μ i] ⇑w

variable [∀ i, SigmaFinite (μ i)]

theorem HasDiscreteBlockSlices.pairing (hk : 0 < k) (hμ : ∀ i, μ i ≠ 0)
    {f : Lp ℂ 2 (Measure.pi μ)} (h : HasDiscreteBlockSlices ρ f) (hne : f ≠ 0) :
    ∃ (W : ∀ i, Submodule ℂ (Lp ℂ 2 (μ i))) (v : ∀ i, Lp ℂ 2 (μ i)),
      (∀ i, IsIrreducibleSubrepresentation (ρ i) (W i)) ∧ (∀ i, v i ∈ W i) ∧
      ⟪f, l2SeparatedProduct μ v⟫_ℂ ≠ 0 := by
  cases k with
  | zero => exact False.elim ((lt_irrefl 0) hk)
  | succ n =>
    let S (i : Fin (n+1)) := {w : Lp ℂ 2 (μ i) |
      ∃ W, IsIrreducibleSubrepresentation (ρ i) W ∧ w ∈ W}
    have hs (i : Fin (n+1)) : discretePart (ρ i) ≤ (Submodule.span ℂ (S i)).topologicalClosure :=
      discretePart_le_of_forall_le _ (Submodule.isClosed_topologicalClosure _)
        (fun W hw x hx => Submodule.le_topologicalClosure _
          (Submodule.subset_span (show x ∈ S i from ⟨W,hw,hx⟩)))
    by_contra h0
    apply hne
    apply finiteProductL2SliceSeparation μ S f
    · intro i
      let : NeZero (μ i) := ⟨hμ i⟩
      have ha := (measurePreserving_piFinSuccAbove μ i).symm.quasiMeasurePreserving.ae (h i)
      obtain ⟨a,ha⟩ := (Measure.ae_ae_of_ae_prod ha).exists
      filter_upwards [ha] with y hy
      obtain ⟨w, hw, he⟩ := hy
      refine ⟨⟨w, hs i hw⟩, ?_⟩
      change (fun t => f (update (i.insertNth a y) i t)) =ᵐ[μ i] ⇑w at he
      simp only [Fin.update_insertNth] at he
      exact he
    · intro v hv
      choose W hW hvW using hv
      exact Classical.byContradiction fun hne' => h0 ⟨W,v,hW,hvW,hne'⟩

/-- A nonzero image with discrete slices selects irreducible block
summands on which the adjoint construction is nonzero. -/
theorem HasDiscreteBlockSlices.blockMap (hk : 0 < k) (hμ : ∀ i, μ i ≠ 0)
    {R M P : Type} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [Group M] [Group P]
    {σ : Representation ℂ M R} {Z : Submodule ℂ R} [CompleteSpace Z]
    {α : P →* M} {β : P →* ∀ i, G i} {t : P → ∀ i, X i → X i}
    (ht : ∀ p i, MeasurePreserving (t p i) (μ i) (μ i))
    (hρ : ∀ p i v, ρ i (β p i) v = Lp.compMeasurePreserving _ (ht p i) v)
    (hu : ∀ p x y, ⟪σ (α p) x, σ (α p) y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hZ : ∀ g x, x ∈ Z → σ g x ∈ Z) (J : Z →L[ℂ] Lp ℂ 2 (Measure.pi μ))
    (he : ∀ p (z : Z), J ⟨σ (α p) z, hZ _ _ z.property⟩ = blockL2Transport (ht p) (J z))
    {z : Z} (h : HasDiscreteBlockSlices ρ (J z)) (hne : J z ≠ 0) :
    ∃ W : ∀ i, Submodule ℂ (Lp ℂ 2 (μ i)),
      (∀ i, IsIrreducibleSubrepresentation (ρ i) (W i)) ∧ HasEquivariantBlockMap ρ W σ Z α β := by
  obtain ⟨W,v,hW,hv,hn⟩ := h.pairing hk hμ hne
  exact ⟨W,hW,HasEquivariantBlockMap.of_l2Pairing ht hρ hu hZ J he ⟨z,v,hv,hn⟩⟩

end Langlands.KazhdanPatterson
