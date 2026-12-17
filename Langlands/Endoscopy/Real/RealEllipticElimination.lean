import Langlands.Endoscopy.Real.RealEllipticTrace

/-! # Elimination of a raising vector action by paired Clifford shears -/

noncomputable section

namespace Langlands.Endoscopy.Real.EllipticClifford

open EvenOrthogonal EllipticFiltration Langlands.QuadraticForm

variable {m : ℕ} {d : Index m → ℤ} {A : Mat m} {i j : Index m}

/-- A raising vector action with the trace of the identity in the regular representation. -/
def RaisingLift (d : Index m → ℤ) (g : Spin m) : Prop :=
  Raises d (vector m g) ∧ regularTrace m (CliffordSpinLift.unit (quad m) g) = regularTrace m 1

/-- The first potentially nonzero degree of the increment is skew for the pairing. -/
theorem leading_skew (hs : ∀ k, d k.swap = -d k) (ho : EllipticFiltration.Isometry A)
    (hp : d j < d i) (ha : AtLeast d (d i - d j) (A - 1)) :
    A i j + A j.swap i.swap = 0 := by
  have diag (l : Index m) : A l l = 1 := by
    have h := ha l l (by omega)
    simpa using sub_eq_zero.mp (show A l l - (1 : Mat m) l l = 0 from h)
  have off {k l : Index m} (h : k ≠ l) (hl : d k - d l < d i - d j) : A k l = 0 := by
    simpa [Matrix.one_apply_ne h] using ha k l hl
  have hij : i ≠ j := by rintro rfl; omega
  have hij' : i.swap ≠ j.swap := by
    intro e
    exact hij (by simpa using congrArg Sum.swap e)
  have he := ho i.swap j
  rw [Finset.sum_eq_add_of_mem i.swap j.swap (Finset.mem_univ _) (Finset.mem_univ _) hij'] at he
  · simpa [diag, hij] using he
  rintro k _ ⟨h₁,h₂⟩
  by_cases hk : d k - d i.swap < d i - d j
  · rw [off h₁ hk, zero_mul]
  have hne : k.swap ≠ j := by
    intro e
    exact h₂ (by simpa using congrArg Sum.swap e)
  rw [off hne (by rw [hs]; rw [hs] at hk; omega), mul_zero]

/-- At or below the chosen degree a shear clears the pivot and its mirror,
leaving all other entries unchanged. -/
theorem shear_clear (hs : ∀ k, d k.swap = -d k) (ho : EllipticFiltration.Isometry A)
    (hp : d j < d i) (ha : AtLeast d (d i - d j) (A - 1))
    (k l : Index m) (hl : d k - d l ≤ d i - d j) :
    (shearMatrix i j (-A i j) * A - 1) k l =
      if (i = k ∧ j = l) ∨ (j.swap = k ∧ i.swap = l) then 0 else (A - 1) k l := by
  have hij : i ≠ j := by rintro rfl; omega
  have hsk := leading_skew hs ho hp ha
  let B := shearMatrix i j (-A i j)
  have hz := (shear_degree hs i j (-A i j)).mul ha k l (by omega)
  rw [show shearMatrix i j (-A i j) * A - 1 =
      (B - 1) * (A - 1) + (B - 1) + (A - 1) by unfold B; noncomm_ring,
    Matrix.add_apply, Matrix.add_apply, hz, zero_add]
  by_cases h : i = k ∧ j = l
  · obtain ⟨rfl,rfl⟩ := h
    by_cases he : j.swap = i ∧ i.swap = j
    · rw [he.1, he.2] at hsk
      have ha0 : A i j = 0 := by linear_combination hsk / 2
      simp [B, shearMatrix, Matrix.single, ha0, Matrix.one_apply_ne hij]
    simp [B, shearMatrix, Matrix.single, he, Matrix.one_apply_ne hij]
  by_cases h' : j.swap = k ∧ i.swap = l
  · obtain ⟨rfl,rfl⟩ := h'
    have hne : j.swap ≠ i.swap := by
      intro e
      exact hij.symm (by simpa using congrArg Sum.swap e)
    simpa [B, shearMatrix, Matrix.single, h, Matrix.one_apply_ne hne] using hsk
  simp [B, shearMatrix, Matrix.single, h, h']

/-- Eliminate entries of a raising vector action, taking the least allowed
positive degree at each step. The set of allowed positions contains every
position of strictly higher degree than any of its members. -/
private theorem eliminate_on (hs : ∀ k, d k.swap = -d k)
    (s : Finset (Index m × Index m))
    (pos : ∀ x ∈ s, d x.2 < d x.1)
    (upper : ∀ x ∈ s, ∀ y : Index m × Index m,
      d x.1 - d x.2 < d y.1 - d y.2 → y ∈ s)
    (g : Spin m) (supp : ∀ k l, (k,l) ∉ s → (vector m g - 1) k l = 0) :
    ∃ a ∈ radical d, vector m a = vector m g := by
  induction s using Finset.strongInductionOn generalizing g with | _ s ih
  by_cases hn : s.Nonempty
  · obtain ⟨⟨i,j⟩,hij,hmin⟩ := Finset.exists_min_image s (fun x => d x.1 - d x.2) hn
    have hp : d j < d i := pos _ hij
    have he : i ≠ j := by rintro rfl; omega
    have ha : AtLeast d (d i - d j) (vector m g - 1) := by
      intro k l hkl
      exact supp k l (fun h => (not_le.mpr hkl) (hmin (k,l) h))
    let a := shear he (-(vector m g) i j)
    have hmem : a ∈ radical d := shear_mem he hp _
    have hup : ∀ x ∈ s.erase (i,j), ∀ y : Index m × Index m,
        d x.1 - d x.2 < d y.1 - d y.2 → y ∈ s.erase (i,j) := by
      intro x hx y hy
      have hx' := Finset.mem_of_mem_erase hx
      exact Finset.mem_erase.mpr ⟨by rintro rfl; exact (not_le.mpr hy) (hmin _ hx'),
        upper x hx' y hy⟩
    have hz : ∀ k l, (k,l) ∉ s.erase (i,j) → (vector m (a * g) - 1) k l = 0 := by
      intro k l hkl
      have hle : d k - d l ≤ d i - d j := by
        by_contra! h
        have e : (k,l) ≠ (i,j) := by rintro ⟨⟩; omega
        exact hkl (Finset.mem_erase.mpr ⟨e, upper _ hij (k,l) h⟩)
      rw [map_mul, show vector m a = _ from vector_shear he (-(vector m g) i j),
        shear_clear hs (isometry g) hp ha k l hle]
      split
      · rfl
      next h =>
        apply supp
        intro hk
        exact hkl (Finset.mem_erase.mpr ⟨fun e => h (Or.inl (Prod.mk.inj e.symm)), hk⟩)
    obtain ⟨b,hb,hb'⟩ := ih _ (Finset.erase_ssubset hij) (g := a * g)
      (fun x hx => pos x (Finset.mem_of_mem_erase hx)) hup hz
    exact ⟨a⁻¹ * b, (radical d).mul_mem ((radical d).inv_mem hmem) hb,
      by rw [map_mul, hb', ← map_mul, inv_mul_cancel_left]⟩
  · have h : vector m g - 1 = 0 := by
      ext k l
      exact supp k l (fun h => hn ⟨_,h⟩)
    exact ⟨1, (radical d).one_mem, (map_one _).trans (sub_eq_zero.mp h).symm⟩

theorem lift_raising (hs : ∀ k, d k.swap = -d k) {g : Spin m} (ha : Raises d (vector m g)) :
    ∃ a ∈ radical d, vector m a = vector m g := by
  refine eliminate_on hs (Finset.univ.filter (fun x => d x.2 < d x.1)) ?_ ?_ g ?_
  · exact fun _ hx => (Finset.mem_filter.mp hx).2
  · intro x hx y h
    have := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  · intro k l h
    have h' : ¬ d l < d k := fun he => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    exact ha k l (by omega)

theorem mem_radical_iff (hs : ∀ k, d k.swap = -d k) (g : Spin m) :
    g ∈ radical d ↔ RaisingLift d g := by
  refine ⟨fun hg => ⟨radical_raises hs hg, regularTrace_radical hs hg⟩, ?_⟩
  rintro ⟨ha,ht⟩
  obtain ⟨a,hmem,he⟩ := lift_raising hs ha
  exact trace_lift_unique he (regularTrace_radical hs hmem) ht ▸ hmem

theorem detects (hs : ∀ k, d k.swap = -d k) (v g : Spin m) (hv : v ∈ radical d)
    (ha : Raises d (vector m (g⁻¹ * v * g))) : g⁻¹ * v * g ∈ radical d :=
  (mem_radical_iff hs _).mpr ⟨ha, (regularTrace_conj v g).trans (regularTrace_radical hs hv)⟩

end Langlands.Endoscopy.Real.EllipticClifford
