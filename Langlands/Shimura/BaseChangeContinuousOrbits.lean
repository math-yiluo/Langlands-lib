import Langlands.Shimura.LatticeGaloisRepresentation
import Langlands.Shimura.ContinuousOrbitGaloisAction

/-! # Continuous orbits after extension of scalars from an adic lattice

Let `O → L` be an algebra from a commutative ring to a topological field and `ℓ ∈ O` an element
whose powers `ℓ ^ r` map, uniformly over `O`, into any neighbourhood of zero of `L`. For a Galois
action `V` on a finite `O`-module, the Galois action on `L ⊗[O] V` has continuous orbits for the
module topology as soon as every orbit is locally constant modulo every `ℓ ^ r V`. See
`BaseChangeContinuousOrbits.md`.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory Filter Topology TensorProduct

namespace Langlands.Shimura.LatticeGaloisRepresentation

open Langlands.Shimura.ContinuousGaloisAction (HasContinuousOrbits)

variable {O : Type} [CommRing O] {L : Type} [Field L] [Algebra O L] [TopologicalSpace L]

/-- If `algebraMap O L (ℓ ^ r * c)` tends to zero as `r → ∞` uniformly in `c ∈ O`, then for a finite
`O`-module `M` the vectors `1 ⊗ ℓ ^ r m` of `L ⊗[O] M` tend to zero, for the module topology, as
`r → ∞` uniformly in `m ∈ M`. -/
theorem tendsto_one_tmul_pow_smul {M : Type} [AddCommGroup M] [Module O M] [Module.Finite O M]
    (ℓ : O)
    (hsmall : Tendsto (fun x : ℕ × O => algebraMap O L (ℓ ^ x.1 * x.2)) (atTop ×ˢ ⊤) (𝓝 0)) :
    letI : TopologicalSpace (L ⊗[O] M) := moduleTopology L (L ⊗[O] M)
    Tendsto (fun x : ℕ × M => (1 : L) ⊗ₜ[O] (ℓ ^ x.1 • x.2)) (atTop ×ˢ ⊤) (𝓝 0) := by
  let _ : TopologicalSpace (L ⊗[O] M) := moduleTopology L (L ⊗[O] M)
  have _ : IsModuleTopology L (L ⊗[O] M) := ⟨rfl⟩
  have _ : ContinuousAdd (L ⊗[O] M) := IsModuleTopology.toContinuousAdd L _
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' O M
  have hmap : Filter.map (Prod.map id f) (atTop ×ˢ (⊤ : Filter (Fin n → O))) =
      (atTop ×ˢ ⊤ : Filter (ℕ × M)) := by
    rw [← Filter.prod_map_map_eq', Filter.map_id, Filter.map_top, hf.range_eq,
      Filter.principal_univ]
  rw [← hmap, Filter.tendsto_map'_iff]
  let e : Fin n → L ⊗[O] M := fun i => (1 : L) ⊗ₜ[O] f fun j => if i = j then 1 else 0
  have key : ∀ x : ℕ × (Fin n → O), (1 : L) ⊗ₜ[O] (ℓ ^ x.1 • f x.2) =
      ∑ i, algebraMap O L (ℓ ^ x.1 * x.2 i) • e i := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ f x.2, Finset.smul_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, TensorProduct.tmul_smul, algebraMap_smul]
  have hterm : ∀ i : Fin n,
      Tendsto (fun x : ℕ × (Fin n → O) => algebraMap O L (ℓ ^ x.1 * x.2 i) • e i)
        (atTop ×ˢ ⊤) (𝓝 0) := by
    intro i
    have h1 : Tendsto (fun x : ℕ × (Fin n → O) => (x.1, x.2 i)) (atTop ×ˢ ⊤) (atTop ×ˢ ⊤) :=
      tendsto_id.prodMap (tendsto_top (f := fun c : Fin n → O => c i))
    have h2 := (hsmall.comp h1).smul_const (e i)
    simpa only [zero_smul, Function.comp_def] using h2
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => hterm i
  simp only [Finset.sum_const_zero] at hsum
  refine hsum.congr fun x => ?_
  exact (key x).symm

variable {K : Type} [Field K] (V : Action (ModuleCat.{0} O) (Field.absoluteGaloisGroup K))

/-- Extension of scalars of a Galois action on a finite `O`-module has continuous orbits if
`algebraMap O L (ℓ ^ r * c)` tends to zero uniformly in `c` and, for every vector `m` and every
`r`, an open subgroup moves `m` only within `m + ℓ ^ r V`. -/
theorem hasContinuousOrbits_baseChangeAction [Module.Finite O V.V] (ℓ : O)
    (hsmall : Tendsto (fun x : ℕ × O => algebraMap O L (ℓ ^ x.1 * x.2)) (atTop ×ˢ ⊤) (𝓝 0))
    (hloc : ∀ (m : V.V) (r : ℕ), ∃ H : OpenSubgroup (Field.absoluteGaloisGroup K),
      ∀ h ∈ H, ∃ m' : V.V, (V.ρ h).asHom.hom m - m = ℓ ^ r • m') :
    HasContinuousOrbits (baseChangeAction (L := L) V) := by
  let _ : TopologicalSpace (L ⊗[O] V.V) := moduleTopology L (L ⊗[O] V.V)
  have _ : IsModuleTopology L (L ⊗[O] V.V) := ⟨rfl⟩
  have _ : ContinuousAdd (L ⊗[O] V.V) := IsModuleTopology.toContinuousAdd L _
  have _ : IsTopologicalAddGroup (L ⊗[O] V.V) := IsModuleTopology.isTopologicalAddGroup L _
  have hT := tendsto_one_tmul_pow_smul (L := L) (M := V.V) ℓ hsmall
  -- Orbits of the vectors `1 ⊗ m` are continuous.
  have hone : ∀ m : V.V,
      Continuous fun g : Field.absoluteGaloisGroup K => (1 : L) ⊗ₜ[O] (V.ρ g).asHom.hom m := by
    intro m
    refine continuous_iff_continuousAt.mpr fun g₀ => ?_
    have hdiff : Tendsto (fun g : Field.absoluteGaloisGroup K =>
        (1 : L) ⊗ₜ[O] ((V.ρ g).asHom.hom m - (V.ρ g₀).asHom.hom m)) (𝓝 g₀) (𝓝 0) := by
      intro N hN
      obtain ⟨r, hr⟩ := Filter.eventually_atTop.mp (Filter.mem_prod_top.mp (hT hN))
      obtain ⟨H, hH⟩ := hloc m r
      have hmem : (fun g => g₀⁻¹ * g) ⁻¹' (H : Set (Field.absoluteGaloisGroup K)) ∈ 𝓝 g₀ := by
        refine (H.isOpen.preimage ((continuous_const.mul continuous_id :
          Continuous fun g : Field.absoluteGaloisGroup K => g₀⁻¹ * g))).mem_nhds ?_
        change g₀⁻¹ * g₀ ∈ H
        rw [inv_mul_cancel]
        exact H.one_mem
      refine Filter.mem_map.mpr (Filter.mem_of_superset hmem fun g hg => ?_)
      obtain ⟨m', hm'⟩ := hH _ hg
      have hgm : (V.ρ g).asHom.hom m - (V.ρ g₀).asHom.hom m =
          ℓ ^ r • (V.ρ g₀).asHom.hom m' := by
        have hg' : g = g₀ * (g₀⁻¹ * g) := by group
        rw [hg', map_mul]
        change (V.ρ g₀).asHom.hom ((V.ρ (g₀⁻¹ * g)).asHom.hom m) - (V.ρ g₀).asHom.hom m = _
        rw [← map_sub, hm', map_smul]
      rw [Set.mem_preimage, hgm]
      exact hr r le_rfl ((V.ρ g₀).asHom.hom m')
    rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
    simpa only [TensorProduct.tmul_sub] using hdiff
  change ∀ x : L ⊗[O] V.V,
    Continuous fun g : Field.absoluteGaloisGroup K => ((V.ρ g).asHom.hom.baseChange L) x
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    have h : ∀ g : Field.absoluteGaloisGroup K, ((V.ρ g).asHom.hom.baseChange L) (a ⊗ₜ[O] m) =
        a • ((1 : L) ⊗ₜ[O] (V.ρ g).asHom.hom m) := by
      intro g
      rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp_rw [h]
    exact (hone m).const_smul a
  | add x y hx hy => simp only [map_add]; exact hx.add hy

end Langlands.Shimura.LatticeGaloisRepresentation
