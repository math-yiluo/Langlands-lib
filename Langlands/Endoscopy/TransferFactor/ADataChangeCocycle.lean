import Langlands.Endoscopy.TransferFactor.ADataChangeLattice
import Langlands.Endoscopy.LocalDuality.AbelianH1

/-! # The change cocycle attached to a choice of positive roots -/

noncomputable section

open Classical Representation

namespace Langlands.Endoscopy.TransferFactor.ADataChange.Gauge

open TwistedConjugacy LocalDuality

universe u

variable {F K X : Type u} [Field F] [Field K] [Algebra F K] [AddCommGroup X]
  {ρ : Representation ℤ (K ≃ₐ[F] K) X} {R : Finset X} (g : Gauge ρ R)

/-- Transport a pair of opposite roots and take its positive member. -/
def move (σ : K ≃ₐ[F] K) (x : X) : X :=
  if g.pos (ρ σ x) then ρ σ x else -(ρ σ x)

theorem move_mem (σ : K ≃ₐ[F] K) (x : X) (hx : x ∈ R.filter g.pos) :
    g.move σ x ∈ R.filter g.pos := by
  have hm := g.roots.galois_mem σ x (Finset.mem_filter.mp hx).1
  unfold move
  split
  · exact Finset.mem_filter.mpr ⟨hm, by assumption⟩
  · exact Finset.mem_filter.mpr ⟨g.roots.neg_mem _ hm, (g.flip _ hm).mpr (by assumption)⟩

theorem move_inv (σ : K ≃ₐ[F] K) (x : X) (hx : x ∈ R.filter g.pos) :
    g.move σ⁻¹ (g.move σ x) = x := by
  obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hx
  by_cases h : g.pos (ρ σ x) <;> simp [move, h, inv_self_apply, g.flip x hm, hp]

variable {G : Type*} [CommGroup G] [MulDistribMulAction (K ≃ₐ[F] K) G]

theorem smul_pos_prod (σ : K ≃ₐ[F] K) (f : X → G) :
    σ • (∏ x ∈ R.filter g.pos, f x) =
      ∏ x ∈ R.filter g.pos, σ • f (g.move σ⁻¹ x) := by
  rw [Finset.smul_prod']
  symm
  refine Finset.prod_bij' (fun x _ => g.move σ⁻¹ x) (fun x _ => g.move σ x)
    (g.move_mem _) (g.move_mem _) ?_ (g.move_inv _) (fun _ _ => rfl)
  simpa only [inv_inv] using g.move_inv σ⁻¹

/-- For a family of values on the roots, multiply over positive roots
whose inverse images are negative. -/
def delta (b : X → G) (σ : K ≃ₐ[F] K) : G :=
  ∏ x ∈ R.filter g.pos, if g.pos (ρ σ⁻¹ x) then 1 else b x

omit [MulDistribMulAction (K ≃ₐ[F] K) G] in
theorem delta_lc (ho : IsOpen (ρ.asGroupHom.ker : Set (K ≃ₐ[F] K))) (b : X → G) :
    IsLocallyConstant (g.delta b) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have h : IsOpen {τ : K ≃ₐ[F] K | σ * τ⁻¹ ∈ ρ.asGroupHom.ker} :=
    ho.preimage (continuous_const.mul continuous_inv)
  filter_upwards [h.mem_nhds (show σ * σ⁻¹ ∈ ρ.asGroupHom.ker by simp)] with τ hτ
  have ht : ρ (σ * τ⁻¹) = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hτ)
  have he : ρ τ⁻¹ = ρ σ⁻¹ := by
    calc
      _ = ρ (σ⁻¹ * (σ * τ⁻¹)) := by rw [inv_mul_cancel_left]
      _ = _ := by rw [map_mul, ht, mul_one]
  simp only [delta, he]

variable {b : X → G}

theorem delta_mul (hn : ∀ x ∈ R, b (-x) = (b x)⁻¹)
    (hb : ∀ σ, ∀ x ∈ R, b (ρ σ x) = σ • b x) (σ τ : K ≃ₐ[F] K) :
    g.delta b (σ * τ) = g.delta b σ * σ • g.delta b τ := by
  unfold delta
  rw [g.smul_pos_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x hx => ?_
  have hm := (Finset.mem_filter.mp hx).1
  have ht := g.roots.galois_mem σ⁻¹ x hm
  have he : σ • b (ρ σ⁻¹ x) = b x := by rw [← hb σ _ ht, self_inv_apply]
  rw [mul_inv_rev, map_mul, Module.End.mul_apply]
  by_cases hs : g.pos (ρ σ⁻¹ x)
  · simp only [move, ite_eq_left hs, one_mul]
    split <;> simp [he]
  · simp only [move, ite_eq_right hs, map_neg, g.flip _ (g.roots.galois_mem τ⁻¹ _ ht), hn _ ht]
    by_cases hτ : g.pos (ρ τ⁻¹ (ρ σ⁻¹ x)) <;> simp [hτ, smul_inv', he]

/-- A cocycle in the left convention for Galois cohomology. -/
def cocycle (hn : ∀ x ∈ R, b (-x) = (b x)⁻¹)
    (hb : ∀ σ, ∀ x ∈ R, b (ρ σ x) = σ • b x) :
    Cocycle (K ≃ₐ[F] K) G := ⟨g.delta b, g.delta_mul hn hb⟩

/-- Splitting the family as a quotient of opposite values in an equivariant
family gives a coboundary. -/
theorem delta_boundary {d : X → G} (hd : ∀ σ, ∀ x ∈ R, d (ρ σ x) = σ • d x)
    (h : ∀ x ∈ R, b x = d x / d (-x)) (σ : K ≃ₐ[F] K) :
    g.delta b σ = (∏ x ∈ R.filter g.pos, d x) / σ • (∏ x ∈ R.filter g.pos, d x) := by
  rw [g.smul_pos_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun x hx => ?_
  have hm := (Finset.mem_filter.mp hx).1
  have ht := g.roots.galois_mem σ⁻¹ x hm
  unfold move
  split
  · rw [← hd σ _ ht, self_inv_apply, div_self']
  · rw [← hd σ _ (g.roots.neg_mem _ ht), map_neg, self_inv_apply, h x hm]

end Langlands.Endoscopy.TransferFactor.ADataChange.Gauge
