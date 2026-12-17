import Langlands.Covering.KazhdanPatterson.KPLeviDiscreteSlices
import Langlands.Representation.Unitary.DiscretePartHilbertSum

/-! # Central characters of summands detected by the block map -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Function Langlands.Analysis Global
open scoped _root_.InnerProductSpace

variable {R M P : Type} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [Group M] [Group P]
  {σ : Representation ℂ M R} {Z : Submodule ℂ R}

private theorem scalar_of_detected {H F : Type} [Group H] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {π : Representation ℂ H F} {V : Submodule ℂ F}
    (hV : IsIrreducibleSubrepresentation π V) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
    (L : F →L[ℂ] R) {x : F} (hx : x ∈ V) (hne : L x ≠ 0) {a : H} (ha : a ∈ Subgroup.center H)
    {c : ℂ} (he : ∀ y ∈ V, L (π a y) = c • L y) (y : F) (hy : y ∈ V) : π a y = c • y := by
  let U := ⨅ g : H, (L.comp (boundedAction π hn g)).ker
  have hu (z : F) : z ∈ U ↔ ∀ g, L (π g z) = 0 := by
    simp only [U, Submodule.mem_iInf]
    rfl
  have hcl : IsClosed (U : Set F) := by
    rw [show (U : Set F) = _ from Submodule.coe_iInf _]
    exact isClosed_iInter fun g => (L.comp (boundedAction π hn g)).isClosed_ker
  have hi : ∀ g, ∀ z ∈ V ⊓ U, π g z ∈ V ⊓ U := by
    intro g z hz
    refine ⟨hV.2.2.1 _ _ hz.1,(hu _).mpr fun b => ?_⟩
    rw [← Module.End.mul_apply, ← map_mul]
    exact (hu _).mp hz.2 _
  have hb : V ⊓ U = ⊥ := (hV.2.2.2 _ inf_le_left (hV.1.inter hcl) hi).resolve_right (by
    intro h
    have hxu := (inf_eq_left.mp h) hx
    exact hne (by simpa using (hu x).mp hxu 1))
  have h : π a y - c • y ∈ V ⊓ U := by
    refine ⟨V.sub_mem (hV.2.2.1 _ _ hy) (V.smul_mem _ hy), (hu _).mpr fun g => ?_⟩
    rw [map_sub, map_smul, ← Module.End.mul_apply, ← map_mul,
      Subgroup.mem_center_iff.mp ha g, map_mul, Module.End.mul_apply,
      map_sub, map_smul, he _ (hV.2.2.1 _ _ hy), sub_self]
  rwa [hb, Submodule.mem_bot, sub_eq_zero] at h

/-- A single central coordinate acting through a scalar on the target has
that same scalar on the irreducible summand detected in this coordinate. -/
theorem HasEquivariantBlockMap.scalar {I : Type} [Fintype I] [DecidableEq I]
    {G E : I → Type} [∀ i, Group (G i)] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] {ρ : ∀ i, Representation ℂ (G i) (E i)}
    {W : ∀ i, Submodule ℂ (E i)} {α : P →* M} {β : P →* ∀ i, G i}
    (h : HasEquivariantBlockMap ρ W σ Z α β) (i : I)
    (hi : IsIrreducibleSubrepresentation (ρ i) (W i)) (hn : ∀ g x, ‖ρ i g x‖ = ‖x‖)
    {a : G i} (ha : a ∈ Subgroup.center (G i)) (p : P) (hp : β p = Pi.mulSingle i a)
    {c : ℂ} (hc : ∀ z ∈ Z, σ (α p) z = c • z) (y : E i) (hy : y ∈ W i) : ρ i a y = c • y := by
  obtain ⟨T,⟨x,hx,hne⟩,hT⟩ := h
  refine scalar_of_detected hi hn (T.toContinuousLinearMap x i) (hx i) ?_ ha ?_ y hy
  · change T (update x i (x i)) ≠ 0
    rwa [update_eq_self]
  intro u hu
  have hv : ∀ j, update x i u j ∈ W j := by
    intro j
    by_cases hji : j = i
    · subst j; rwa [update_self]
    rw [update_of_ne hji]
    exact hx j
  have he : (fun j => ρ j (β p j) (update x i u j)) = update x i (ρ i a u) := by
    rw [hp]
    funext j
    by_cases hji : j = i
    · subst j; rw [Pi.mulSingle_eq_same, update_self, update_self]
    rw [update_of_ne hji, update_of_ne hji, Pi.mulSingle_eq_of_ne hji, map_one]
    rfl
  change T (update x i (ρ i a u)) = c • T (update x i u)
  rw [← he, (hT _ hv).2 p, hc _ (hT _ hv).1]

/-- Finite nonzero invariant measure for the right regular block action. -/
structure BlockQuotientMeasure {H : Type} [Group H] (Δ : Subgroup H)
    [MeasurableSpace (LeftCosetSpace Δ)] where
  ν : Measure (LeftCosetSpace Δ)
  hν : ∀ h, MeasurePreserving (LeftCosetSpace.rightTranslate Δ h) ν ν
  hfin : IsFiniteMeasure ν
  hne : ν ≠ 0

namespace BlockQuotientMeasure

variable {k : ℕ} {G : Fin k → Type} [∀ i, Group (G i)] {Δ : ∀ i, Subgroup (G i)}
  [∀ i, MeasurableSpace (LeftCosetSpace (Δ i))] (D : ∀ i, BlockQuotientMeasure (Δ i))

/-- Precomposition by a tuple of right translations. -/
def translate (g : ∀ i, G i) :
    Lp ℂ 2 (Measure.pi (fun i => (D i).ν)) →ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi (fun i => (D i).ν)) := by
  let : ∀ i, IsFiniteMeasure (D i).ν := fun i => (D i).hfin
  exact blockL2Transport (μ := fun i => (D i).ν) (fun i => (D i).hν (g i))

/-- Discrete slices for a genuine target select genuine discrete summands
when the coefficient group can act in each separate block. -/
theorem genuineBlockMap [CompleteSpace Z] (hk : 0 < k) {A : Type} [Group A]
    (ι : ∀ i, A →* G i) (ε : A →* ℂˣ) (α : P →* M) (β : P →* ∀ i, G i)
    (hc : ∀ i a, ι i a ∈ Subgroup.center (G i))
    (hp : ∀ i a, ∃ p, β p = Pi.mulSingle i (ι i a) ∧ ∀ z ∈ Z, σ (α p) z = (ε a : ℂ) • z)
    (hu : ∀ p x y, ⟪σ (α p) x, σ (α p) y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hZ : ∀ g x, x ∈ Z → σ g x ∈ Z)
    (J : Z →L[ℂ] Lp ℂ 2 (Measure.pi fun i => (D i).ν))
    (he : ∀ p (z : Z), J ⟨σ (α p) z, hZ _ _ z.property⟩ = translate D (β p) (J z))
    {z : Z} (hs : HasDiscreteBlockSlices (fun i => blockQuotientL2Action (D i).ν (D i).hν) (J z))
    (hne : J z ≠ 0) :
    ∃ S : ∀ i, GenuineBlockSummand (Δ i) (ι i) ε,
      HasEquivariantBlockMap (fun i => blockQuotientL2Action (S i).ν (S i).hν) (fun i => (S i).W)
        σ Z α β := by
  let : ∀ i, IsFiniteMeasure (D i).ν := fun i => (D i).hfin
  obtain ⟨W,hW,h⟩ := hs.blockMap hk (fun i => (D i).hne) (α := α) (β := β)
    (fun p i => (D i).hν (β p i)) (fun _ _ _ => rfl) hu hZ J he hne
  have hgen (i) (x) (hx : x ∈ W i) (a) :
      blockQuotientL2Action (D i).ν (D i).hν (ι i a) x = (ε a : ℂ) • x := by
    obtain ⟨p,hp',ha⟩ := hp i a
    exact h.scalar i (hW i) (fun g v => Lp.norm_compMeasurePreserving v ((D i).hν g))
      (hc i a) p hp' ha x hx
  exact ⟨fun i => ⟨(D i).ν,(D i).hν,(D i).hfin,(D i).hne,W i,hgen i,hW i⟩,h⟩

end BlockQuotientMeasure
end Langlands.KazhdanPatterson
