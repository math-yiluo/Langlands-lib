import Langlands.Global.HermitianFrameAxisHaar

/-! # Frame filtrations from a scalar and a projected lattice -/
noncomputable section
set_option autoImplicit false

open Langlands.Shimura Set Filter Topology

namespace Langlands.Global.WeilSiegel

variable {R D : Type} [CommRing R] [Ring D] [Algebra R D]

/-- The two half products take values in the scalar multiple of the lattice. -/
structure IsFrameOrderLevel (σ : AlgebraInvolution R D) (a : Dˣ) (c N : R)
    (I : AddSubgroup D) : Prop where
  symm : σ a.val = a.val
  half : c+c = 1
  stable : ∀ {x}, x ∈ I → σ x ∈ I
  scale : ∀ {x}, x ∈ I → N • x ∈ I
  prod : ∀ {x y}, x ∈ I → y ∈ I → ∃ z ∈ I, N • z = c • (x*y)
  weighted : ∀ {x y}, x ∈ I → y ∈ I → ∃ z ∈ I, N • z = c • (x*(↑a⁻¹ : D)*y)

/-- Powers of `N` applied to the summand cut out by `e`. -/
def framePowerFiltration (N e : R) (I : AddSubgroup D) (n : ℕ) : AddSubgroup D :=
  I.map (smulAddHom R D (e * N^n))

variable {σ : AlgebraInvolution R D} {a : Dˣ} {c N e : R} {I : AddSubgroup D}

theorem mem_framePowerFiltration {n : ℕ} {x : D} :
    x ∈ framePowerFiltration N e I n ↔ ∃ y ∈ I, (e * N^n) • y = x := Iff.rfl

namespace IsFrameOrderLevel

variable (h : IsFrameOrderLevel σ a c N I)
include h

theorem half_mul {x y : D} (hx : x ∈ I) (hy : a.val * y ∈ I) : c • (x*y) ∈ I := by
  obtain ⟨z,hz,he⟩ := h.weighted hx hy
  rw [mul_assoc x, ← mul_assoc (↑a⁻¹ : D), a.inv_mul, one_mul] at he
  exact he ▸ h.scale hz

theorem level : IsFrameCongruenceLevel σ a.val I where
  symm := h.symm
  stable := h.stable
  mul hx hy := by
    obtain ⟨z,hz,he⟩ := h.prod hx hy
    have ht := h.scale hz
    rw [he] at ht
    simpa only [← add_smul,h.half,one_smul] using I.add_mem ht ht
  weighted hx hy := by
    have ht := h.half_mul hx hy
    simpa only [← add_smul,h.half,one_smul] using I.add_mem ht ht

omit h in
private theorem gain {n m : ℕ} (he : e*e = e) {z v : D} (hz : z ∈ I)
    (hv : N • z = c • v) :
    c • ((e * N^n) • ((e * N^m) • v)) ∈ framePowerFiltration N e I (n+m+1) := by
  refine mem_framePowerFiltration.mpr ⟨z,hz,?_⟩
  rw [pow_succ, ← mul_assoc, mul_smul, hv, smul_comm _ c, pow_add,
    smul_smul (e * N^n), mul_mul_mul_comm e (N^n) e, he]

variable [TopologicalSpace R] [TopologicalSpace D] [ContinuousSMul R D] [T1Space D]

/-- Contraction of the projected scalars suffices for separation, by compactness. -/
theorem filtration (he : e*e = e) (hp : ∀ {x}, x ∈ I → e • x ∈ I)
    (hc : IsCompact (I : Set D)) (ht : Tendsto (fun n : ℕ => e * N^n) atTop (𝓝 0)) :
    IsFrameFiltrationAt σ a c e I (framePowerFiltration N e I) where
  compact n := hc.image (continuous_const_smul (e * N^n))
  step n x hx := by
    obtain ⟨y,hy,rfl⟩ := mem_framePowerFiltration.mp hx
    exact mem_framePowerFiltration.mpr ⟨N • y,h.scale hy,by rw [pow_succ,← mul_assoc,mul_smul (e * N^n)]⟩
  separated x hx := by
    by_contra hne
    have hopen : IsOpen {p : R × D | p.1 • p.2 ≠ x} :=
      isClosed_singleton.isOpen_compl.preimage (continuous_fst.smul continuous_snd)
    have hsub : ({0} : Set R) ×ˢ (I : Set D) ⊆ {p : R × D | p.1 • p.2 ≠ x} := by
      rintro ⟨r,y⟩ ⟨hr,_⟩
      change r = 0 at hr
      exact show r • y ≠ x by rw [hr,zero_smul]; exact Ne.symm hne
    obtain ⟨U,V,hU,_,hu,hv,hUV⟩ := generalized_tube_lemma isCompact_singleton hc hopen hsub
    obtain ⟨n,hn⟩ := (ht.eventually (hU.mem_nhds (hu (mem_singleton 0)))).exists
    obtain ⟨y,hy,hyx⟩ := mem_framePowerFiltration.mp (hx n)
    exact hUV (show (e * N^n,y) ∈ U ×ˢ V from ⟨hn,hv hy⟩) hyx
  symm := h.symm
  half := h.half
  stable {n x} hx := by
    obtain ⟨y,hy,rfl⟩ := mem_framePowerFiltration.mp hx
    exact mem_framePowerFiltration.mpr ⟨σ y,h.stable hy,(σ.apply_smul _ _).symm⟩
  prod {n m x y} hx hy := by
    obtain ⟨u,hu,rfl⟩ := mem_framePowerFiltration.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_framePowerFiltration.mp hy
    obtain ⟨z,hz,hz'⟩ := h.prod hu hv
    rw [smul_mul_assoc,mul_smul_comm]
    exact gain he hz hz'
  weighted {n m x y} hx hy := by
    obtain ⟨u,hu,rfl⟩ := mem_framePowerFiltration.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_framePowerFiltration.mp hy
    obtain ⟨z,hz,hz'⟩ := h.weighted hu hv
    rw [smul_mul_assoc,smul_mul_assoc,mul_smul_comm]
    exact gain he hz hz'
  idem := he
  le x hx := by
    obtain ⟨y,hy,rfl⟩ := mem_framePowerFiltration.mp hx
    simpa using hp hy
  project {x} hx := mem_framePowerFiltration.mpr ⟨x,hx,by simp⟩
  fixed {x} hx := by
    obtain ⟨y,hy,rfl⟩ := mem_framePowerFiltration.mp hx
    simp only [pow_zero,mul_one,smul_smul,he]

end IsFrameOrderLevel
end Langlands.Global.WeilSiegel
