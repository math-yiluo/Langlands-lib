import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Smooth.Contragredient.AdmissibleDualityProof
import Langlands.Representation.Smooth.Contragredient.LawsProof
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Pi

/-! # Invariant pairings for finite sums of inequivalent irreducibles -/

noncomputable section

namespace Langlands

universe uG uI uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {ι : Type uI} {V : ι → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (ρ : ∀ i, Representation ℂ G (V i))

/-- On a finite product of pairwise inequivalent irreducible admissible representations and
its product of smooth duals, every invariant bilinear pairing is a sum of scalar evaluations. -/
def MultiplicityFreeInvariantPairingStatement [IsTopologicalGroup G] [Fintype ι] : Prop :=
  (∀ K : OpenSubgroup G, ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ L ≤ K) →
  (∀ i, IsAdmissible (ρ i)) → (∀ i, (ρ i).IsIrreducible) →
  (∀ i j, i ≠ j → IsEmpty ((ρ i).Equiv (ρ j))) →
  ∀ B : ((i : ι) → V i) →ₗ[ℂ] ((i : ι) → SmoothDual (ρ i)) →ₗ[ℂ] ℂ,
    (∀ (g : G) (v : ∀ i, V i) (ℓ : ∀ i, SmoothDual (ρ i)),
      B (fun i => ρ i g (v i)) (fun i => smoothContragredient (ρ i) g (ℓ i)) = B v ℓ) →
    ∃ c : ι → ℂ, ∀ v ℓ, B v ℓ = ∑ i, c i * (ℓ i).val (v i)

private theorem pairingBlock_eq_eval [IsTopologicalGroup G]
    (hcofinal : ∀ K : OpenSubgroup G, ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ L ≤ K)
    (hρ : ∀ i, IsAdmissible (ρ i)) (i j : ι)
    (B : V i →ₗ[ℂ] SmoothDual (ρ j) →ₗ[ℂ] ℂ)
    (hB : ∀ (g : G) (v : V i) (ℓ : SmoothDual (ρ j)),
      B (ρ i g v) (smoothContragredient (ρ j) g ℓ) = B v ℓ) :
    ∃ F : (ρ i).IntertwiningMap (ρ j), ∀ v ℓ, B v ℓ = ℓ.val (F v) := by
  let E := (smoothBidual (hρ j).1).ofBijective
    ⟨smoothBidual_injective_of_compact_cofinal hcofinal (ρ j) (hρ j).1,
      smoothBidual_surjective_of_compact_cofinal hcofinal (ρ j) (hρ j)⟩
  let F₀ : (ρ i).IntertwiningMap (smoothContragredient (ρ j)).dual :=
    { toLinearMap := B
      isIntertwining' := by
        intro g
        ext v ℓ
        change B (ρ i g v) ℓ = B v (smoothContragredient (ρ j) g⁻¹ ℓ)
        simpa only [(smoothContragredient (ρ j)).self_inv_apply] using
          hB g v (smoothContragredient (ρ j) g⁻¹ ℓ) }
  let F := smoothLift (hρ i).1 F₀
  refine ⟨E.symm.toIntertwiningMap.comp F, fun v ℓ => ?_⟩
  change (F v).val ℓ = (E (E.symm (F v))).val ℓ
  rw [E.apply_symm_apply]

/-- Smooth biduality converts each block into an intertwiner, to which Schur's lemma applies. -/
theorem multiplicityFreeInvariantPairing [IsTopologicalGroup G] [Fintype ι] :
    MultiplicityFreeInvariantPairingStatement ρ := by
  classical
  intro hcofinal hρ hirr hne B hB
  let ins (i : ι) := LinearMap.single ℂ V i
  let insDual (i : ι) := LinearMap.single ℂ (fun j => SmoothDual (ρ j)) i
  let block (i j : ι) := (B.comp (ins i)).compl₂ (insDual j)
  have hblock (i j : ι) : ∃ F : (ρ i).IntertwiningMap (ρ j),
      ∀ v ℓ, B (ins i v) (insDual j ℓ) = ℓ.val (F v) := by
    apply pairingBlock_eq_eval ρ hcofinal hρ i j (block i j)
    intro g v ℓ
    change B (Pi.single i (ρ i g v)) (Pi.single j (smoothContragredient (ρ j) g ℓ)) =
      B (Pi.single i v) (Pi.single j ℓ)
    have hv : (fun k => ρ k g (Pi.single i v k)) = Pi.single i (ρ i g v) := by
      funext k
      exact Pi.apply_single (fun a (x : V a) => ρ a g x) (fun a => map_zero (ρ a g)) i v k
    have hℓ : (fun k => smoothContragredient (ρ k) g
        (Pi.single (M := fun a => SmoothDual (ρ a)) j ℓ k)) =
        Pi.single (M := fun a => SmoothDual (ρ a)) j (smoothContragredient (ρ j) g ℓ) := by
      funext k
      exact Pi.apply_single (fun a (x : SmoothDual (ρ a)) => smoothContragredient (ρ a) g x)
        (fun a => map_zero (smoothContragredient (ρ a) g)) j ℓ k
    rw [← hv, ← hℓ]
    exact hB g (Pi.single i v) (Pi.single j ℓ)
  choose F hF using hblock
  choose c hc using fun i => (admissibleSchur_scalarEndomorphism (ρ i) (hρ i) (hirr i) (F i i)).exists
  have hdiag (i : ι) (v : V i) (ℓ : SmoothDual (ρ i)) :
      B (ins i v) (insDual i ℓ) = c i * ℓ.val v := by
    rw [hF, hc]
    simp
  have hzero (i j : ι) (hij : i ≠ j) (v : V i) (ℓ : SmoothDual (ρ j)) :
      B (ins i v) (insDual j ℓ) = 0 := by
    have := hirr i
    have := hirr j
    have hFzero := (Representation.IsIrreducible.bijective_or_eq_zero (F i j)).resolve_left
      fun hb => (hne i j hij).false ((F i j).ofBijective hb)
    rw [hF, hFzero]
    simp
  refine ⟨c, fun v ℓ => ?_⟩
  calc
    B v ℓ = B (∑ i, ins i (v i)) (∑ j, insDual j (ℓ j)) := by
      rw [show (∑ i, ins i (v i)) = v from LinearMap.sum_single_apply V v,
        show (∑ j, insDual j (ℓ j)) = ℓ from
          LinearMap.sum_single_apply (fun j => SmoothDual (ρ j)) ℓ]
    _ = ∑ i, ∑ j, B (ins i (v i)) (insDual j (ℓ j)) := by
      simp only [map_sum, LinearMap.sum_apply]
      exact Finset.sum_comm
    _ = ∑ i, c i * (ℓ i).val (v i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i (fun j _ hji => hzero i j hji.symm _ _)
        (fun hi => (hi (Finset.mem_univ i)).elim)]
      exact hdiag i (v i) (ℓ i)

end Langlands
