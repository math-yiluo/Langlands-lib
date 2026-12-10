import Langlands.Representation.KFiniteDual

/-! # Finite orbits and continuous coefficients under tensor products -/

open Function Langlands.FiniteVectors
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Representation

variable {G V W : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Every orbit spans a finite-dimensional subspace, and all algebraic
linear functionals give continuous orbit coefficients. -/
def HasContinuousFiniteOrbits (ρ : _root_.Representation ℂ G V) : Prop :=
  (∀ v, IsFiniteVector ρ v) ∧
    ∀ (v : V) (l : V →ₗ[ℂ] ℂ), Continuous fun g ↦ l (ρ g v)

variable {ρ : _root_.Representation ℂ G V} {σ : _root_.Representation ℂ G W}

omit [TopologicalSpace G] in
/-- A finite orbit span gives a finite expansion with algebraic coefficient functionals. -/
theorem exists_orbit_expansion (v : V) (hv : IsFiniteVector ρ v) :
    ∃ (n : ℕ) (u : Fin n → V) (l : Fin n → V →ₗ[ℂ] ℂ),
      ∀ g, ρ g v = ∑ i, l i (ρ g v) • u i := by
  let U := orbitSpan ρ v
  let : FiniteDimensional ℂ U := hv
  let b := Module.finBasis ℂ U
  obtain ⟨p, hp⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  have hp' (x : U) : p x = x := DFunLike.congr_fun hp x
  refine ⟨Module.finrank ℂ U, fun i ↦ (b i : V), fun i ↦ (b.coord i).comp p, ?_⟩
  intro g
  let w : U := ⟨ρ g v, action_mem_orbitSpan ρ g v⟩
  change (w : V) = ∑ i, b.coord i (p w) • (b i : V)
  rw [hp' w]
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Module.Basis.coord_apply] using
    congrArg (fun z : U ↦ (z : V)) (b.sum_repr w).symm

omit [TopologicalSpace G] in
private theorem tprod_orbit_expansion (v : V) (w : W)
    {n m : ℕ} (u : Fin n → V) (z : Fin m → W)
    (l : Fin n → V →ₗ[ℂ] ℂ) (r : Fin m → W →ₗ[ℂ] ℂ)
    (hv : ∀ g, ρ g v = ∑ i, l i (ρ g v) • u i)
    (hw : ∀ g, σ g w = ∑ j, r j (σ g w) • z j) (g : G) :
    ρ.tprod σ g (v ⊗ₜ[ℂ] w) =
      ∑ ij : Fin n × Fin m, (l ij.1 (ρ g v) * r ij.2 (σ g w)) • (u ij.1 ⊗ₜ[ℂ] z ij.2) := by
  rw [_root_.Representation.tprod_apply, TensorProduct.map_tmul, Fintype.sum_prod_type]
  conv_lhs => rw [hv g, hw g]
  simp_rw [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul,
    TensorProduct.tmul_smul, smul_smul]

theorem HasContinuousFiniteOrbits.tprod (hρ : HasContinuousFiniteOrbits ρ)
    (hσ : HasContinuousFiniteOrbits σ) : HasContinuousFiniteOrbits (ρ.tprod σ) := by
  have hf (v : V) (w : W) : IsFiniteVector (ρ.tprod σ) (v ⊗ₜ[ℂ] w) := by
    obtain ⟨n, u, l, hu⟩ := exists_orbit_expansion v (hρ.1 v)
    obtain ⟨m, z, r, hz⟩ := exists_orbit_expansion w (hσ.1 w)
    let f (ij : Fin n × Fin m) := u ij.1 ⊗ₜ[ℂ] z ij.2
    let U := Submodule.span ℂ (Set.range f)
    have : FiniteDimensional ℂ U := .span_of_finite ℂ (Set.finite_range f)
    have h : orbitSpan (ρ.tprod σ) (v ⊗ₜ[ℂ] w) ≤ U := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g, rfl⟩
      change ρ.tprod σ g (v ⊗ₜ[ℂ] w) ∈ U
      rw [tprod_orbit_expansion v w u z l r hu hz g]
      exact U.sum_mem fun ij _ ↦ U.smul_mem _ (Submodule.subset_span (Set.mem_range_self ij))
    exact FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)
  constructor
  · intro t
    induction t using TensorProduct.inductionOn with
    | tmul v w => exact hf v w
    | add a b ha hb => exact ha.add hb
  · intro t h
    induction t using TensorProduct.inductionOn with
    | tmul v w =>
      obtain ⟨n, u, l, hu⟩ := exists_orbit_expansion v (hρ.1 v)
      obtain ⟨m, z, r, hz⟩ := exists_orbit_expansion w (hσ.1 w)
      simp only [tprod_orbit_expansion v w u z l r hu hz, map_sum, map_smul, smul_eq_mul]
      exact continuous_finsetSum _ fun ij _ ↦
        ((hρ.2 v (l ij.1)).mul (hσ.2 w (r ij.2))).mul continuous_const
    | add a b ha hb =>
      simp only [map_add]
      exact ha.add hb

theorem HasContinuousFiniteOrbits.of_equiv (hρ : HasContinuousFiniteOrbits ρ)
    (e : ρ.Equiv σ) : HasContinuousFiniteOrbits σ := by
  have he (g : G) (v : V) : e (ρ g v) = σ g (e v) :=
    _root_.Representation.IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap g v
  constructor
  · intro w
    obtain ⟨v, rfl⟩ := e.toLinearEquiv.surjective w
    exact (hρ.1 v).map e.toIntertwiningMap
  · intro w l
    obtain ⟨v, rfl⟩ := e.toLinearEquiv.surjective w
    have h := hρ.2 v (l.comp e.toLinearEquiv.toLinearMap)
    change Continuous (fun g ↦ l (e (ρ g v))) at h
    change Continuous (fun g ↦ l (σ g (e v)))
    simpa only [he] using h

variable [IsTopologicalGroup G] [CompactSpace G]

theorem HasContinuousFiniteOrbits.isSemisimple (hρ : HasContinuousFiniteOrbits ρ) :
    ρ.IsSemisimpleRepresentation :=
  (_root_.Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mpr
    (KFiniteDual.isSemisimpleModule hρ.1 hρ.2)

end Langlands.Representation
