import Langlands.Endoscopy.EllipticSL2.RealProductGlobalRows

/-! Regular global samples near arbitrary finite norm-one tuples. -/

noncomputable section
open scoped QuadraticAlgebra Topology
open Filter Langlands.Global

namespace Langlands.Endoscopy.EllipticSL2
set_option autoImplicit false

/-- In coordinates, regular points accumulate at the central points even for
the split quadratic algebra. -/
theorem Cayley.exists_regular_coords {F : Type} [NontriviallyNormedField F] [CharZero F]
    {d : F} (z : Torus d) {U : Set (F × F)} (hU : U ∈ 𝓝 (coords z)) :
    ∃ w : Torus d, w.val.val.im ≠ 0 ∧ coords w ∈ U := by
  by_cases hz : z.val.val.im ≠ 0
  · exact ⟨z, hz, mem_of_mem_nhds hU⟩
  replace hz := not_ne_iff.mp hz
  have hr : z.val.val.re ≠ 0 := by
    intro he
    have hn := norm_one z
    simp [QuadraticAlgebra.norm_def, he, hz] at hn
  let f := fun x : F => (z.val.val.re * (formula d x).1, z.val.val.re * (formula d x).2)
  have hc := continuousAt_formula (d := d) (x := (0 : F)) (by simp)
  have hf : ContinuousAt f 0 :=
    (continuousAt_const.mul hc.fst).prodMk_nhds (continuousAt_const.mul hc.snd)
  have h0 : f 0 = coords z := by simp [f, formula, coords, hz]
  have hd : ∀ᶠ x : F in 𝓝 0, 1 - d * x ^ 2 ≠ 0 :=
    (show Continuous (fun x : F => 1 - d * x ^ 2) by fun_prop).continuousAt.eventually_ne
      (by simp)
  have he : ∀ᶠ x : F in 𝓝[≠] 0, x ≠ 0 ∧ 1 - d * x ^ 2 ≠ 0 ∧ f x ∈ U := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hd,
      mem_nhdsWithin_of_mem_nhds (hf.preimage_mem_nhds (h0 ▸ hU))] with x hx ha hb
    exact ⟨hx, ha, hb⟩
  obtain ⟨x, hx, ha, hb⟩ := he.exists
  refine ⟨z * point d x ha, ?_, ?_⟩
  · change (z.val.val * (point d x ha).val.val).im ≠ 0
    simpa [hz] using mul_ne_zero hr ((im_point ha).mpr hx)
  · have h : coords (z * point d x ha) = f x := by
      unfold f
      rw [← coords_point ha]
      simp [coords, hz]
    exact h.symm ▸ hb

namespace RealSheets.ProductRows.Arithmetic
attribute [local instance high] torusTopology

variable {K : Type} [Field K] [NumberField K] {I : Type*} (r : I ↪ RealPlace K)
  {S : Finset (FinitePlace K)} {d : K} {W : Set (Coordinates S)}

/-- Coordinates of a tuple of norm-one points at the selected finite places. -/
def localCoords (w : FinitePoints d S) : Coordinates S := fun v => Cayley.coords (w v)

theorem regular_finite_nhds (w : FinitePoints d S) (hW : W ∈ 𝓝 (localCoords w)) :
    ∃ t : FinitePoints d S, (∀ v, (t v).val.val.im ≠ 0) ∧ W ∈ 𝓝 (localCoords t) := by
  obtain ⟨U, hU, ho, hu⟩ := mem_nhds_iff.mp hW
  have h := ho.mem_nhds hu
  rw [nhds_pi] at h
  obtain ⟨A, B, hB, hA⟩ := Filter.mem_pi'.mp h
  have he (v : S) : ∃ z : Torus (algebraMap K (FiniteCompletion K v.val) d),
      z.val.val.im ≠ 0 ∧ Cayley.coords z ∈ B v := by
    let : NontriviallyNormedField (FiniteCompletion K v.val) :=
      Valued.toNontriviallyNormedField (v.val.adicCompletion K) (WithZero (Multiplicative ℤ))
    let : CharZero (FiniteCompletion K v.val) :=
      charZero_of_injective_algebraMap (algebraMap K (FiniteCompletion K v.val)).injective
    exact Cayley.exists_regular_coords (w v) (hB v)
  choose t ht htB using he
  exact ⟨t, ht, mem_of_superset (ho.mem_nhds (hA (fun i _ => htB i))) hU⟩

variable [Fact (¬ IsSquare d)]

/-- Weak approximation with a regular global point, without any condition at infinity. -/
theorem exists_global_atFinite (w : FinitePoints d S) (hW : W ∈ 𝓝 (localCoords w)) :
    ∃ z : Torus d, z.val.val.im ≠ 0 ∧ atFinite S z ∈ W := by
  obtain ⟨t, ht, h⟩ := regular_finite_nhds w hW
  have hd : d ≠ 0 := by
    intro he
    exact (Fact.out : ¬ IsSquare d) ⟨0, by simp [he]⟩
  have : Nontrivial (∀ v : NumberField.InfinitePlace K, InfiniteCompletion K v) :=
    (inferInstance : Nonempty (NumberField.InfinitePlace K)).elim fun v => Pi.nontrivial_at v
  have h1 : {0}ᶜ ∈ 𝓝 (1 : ∀ v : NumberField.InfinitePlace K, InfiniteCompletion K v) :=
    isClosed_singleton.isOpen_compl.mem_nhds one_ne_zero
  have h2 := finite_nhds S hd t ht h
  obtain ⟨x, hx⟩ := (denseRange_numberFieldFiniteCompletionDiagonal K S).mem_nhds
    (prod_mem_nhds h1 h2)
  have hx0 : x ≠ 0 := by
    intro he
    subst x
    exact hx.1 (by rw [map_zero]; rfl)
  refine ⟨Cayley.point d x (Cayley.den_ne d x), (Cayley.im_point _).mpr hx0, ?_⟩
  rw [atFinite_point]
  exact hx.2

theorem finitePart_neBot (w : FinitePoints d S) (hW : W ∈ 𝓝 (localCoords w)) :
    NeBot (comap (finitePart (d := d) (W := W)) (𝓝 (localCoords w))) := by
  apply comap_neBot
  intro V hV
  obtain ⟨z, hz, hv, hw⟩ := exists_global_atFinite w (inter_mem hV hW)
  exact ⟨⟨z, hz, hw⟩, hv⟩

theorem dense_globalSamples_of_local [Finite I] [Nonempty I]
    [∀ i, Fact (¬ IsSquare (radicands r d i))]
    (w : FinitePoints d S) (hW : W ∈ 𝓝 (localCoords w)) :
    Dense (globalSamples r S d W) := by
  obtain ⟨t, ht, h⟩ := regular_finite_nhds w hW
  exact dense_globalSamples r S t ht h

end RealSheets.ProductRows.Arithmetic
end Langlands.Endoscopy.EllipticSL2
