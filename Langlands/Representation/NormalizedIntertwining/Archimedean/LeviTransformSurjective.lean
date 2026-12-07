import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransformOnto

/-!
# The Levi product transform maps the Borel induction onto the block induction

If the distribution transforms `T_i` of the blocks of a shape `B` map the `K_i`-finite principal
series of the characters `χ_{i,0}, …, χ_{i,N_i-1}` onto the `K_i`-finite functions of blocks
`π_i`, then every `K`-finite function `f` of `I(π, s)` is the Levi product transform of a
`K`-finite function of the Borel induction of characters `χt` of `GL_1(F)` restricting to the
`χ_{i,a}`, with the parameter `s ∘ coordinateBlock`. The preimage is the extension to `GL_N(F)`
of the grid average at `1` of the slices of `f`, which is continuous, `K`-finite and has the
covariance of the principal series of the characters `χ_{i,a} |·|^{s_i}` under the diagonal
unitary torus. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal
open MeasureTheory

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis BlockShape

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

section Onto

variable [∀ n : ℕ, MeasurableSpace (unitaryCompact F n)] [∀ n : ℕ, BorelSpace (unitaryCompact F n)]
  {r : Fin B.length → ℕ}
  (D : ∀ i, Fin (r i) → List (Matrix (Fin (B.size i)) (Fin (B.size i)) F))
  (c : ∀ i, Fin (r i) → ℂ) (ν : ∀ i, Fin (r i) → Measure (unitaryCompact F (B.size i)))
  {π : Blocks F B} {πt : Blocks F (singletons N)}
  (χt : ∀ p : Fin (singletons N).length, Langlands.GeneralLinear ((singletons N).size p) F →* ℂˣ)
  (χ : Fin B.length → ℕ → Fˣ → ℂ)

theorem exists_leviDistributionTransform_eq (hKext : KExtensionFor F)
    (hχ : ∀ i a, Continuous (χ i a) ∧ χ i a 1 = 1 ∧ ∀ x y, χ i a (x * y) = χ i a x * χ i a y)
    (hD : ∀ i j, ∀ X ∈ D i j, X.conjTranspose = -X)
    (hν : ∀ i j, IsFiniteMeasure (ν i j))
    (hT : ∀ i, ∀ f ∈ kFiniteFunctions (principalSeries F (B.size i) (χ i))
        (unitaryCompact F (B.size i)),
      distributionTransform F (D i) (c i) (ν i) f ∈ (π i).KFinite)
    (hsurj : ∀ i, ∀ f ∈ (π i).KFinite, ∃ f' ∈ kFiniteFunctions (principalSeries F (B.size i) (χ i))
        (unitaryCompact F (B.size i)), distributionTransform F (D i) (c i) (ν i) f' = f)
    (hχmem : ∀ p, (fun x => (χt p x : ℂ)) ∈ (πt p).space)
    (hχt : ∀ p (v : (πt p).KFinite) g, v.val g = (χt p g : ℂ) * v.val 1)
    (hχχ : ∀ l (c : Fin (B.size l)) (x : Fˣ),
      (χt (B.index l c) (GeneralLinear.scalar x) : ℂ) = χ l c x)
    (s : Fin B.length → ℂ) {f : Langlands.GeneralLinear N F → ℂ} (hf : f ∈ inducedKFinite π s) :
    ∃ f' ∈ inducedKFinite πt (fun p => s (B.coordinateBlock p)),
      leviDistributionTransform B D c ν f' = f := by
  classical
  have := fun n => compactSpace_unitaryCompact (F := F) n
  have := fun n => secondCountableTopology_unitaryCompact (F := F) n
  have hcov : f ∈ covariantFunctions π s := hf.1.2 []
  have hEfin : FiniteDimensional ℂ (sliceSpan B s f) := finiteDimensional_sliceSpan s hf.2
  have hE : sliceSpan B s f ≤ leviProduct π := sliceSpan_le_leviProduct hcov
  have : ∀ i, FiniteDimensional ℂ (partialSpan (sliceSpan B s f) i) :=
    fun i => finiteDimensional_partialSpan _ hE i
  have hWK : ∀ i, partialSpan (sliceSpan B s f) i ≤ (π i).KFinite := fun i =>
    partialSpan_le_KFinite _ hE i fun φ hφ k hk => mulSingle_mem_sliceSpan s f i hφ hk
  choose S e he hint using fun i => exists_finset_interpolation (partialSpan (sliceSpan B s f) i)
  choose et het hTet using fun i x => hsurj i (e i x) (hWK i (he i x))
  have hetPS : ∀ i x, et i x ∈ principalSeries F (B.size i) (χ i) := fun i x => (het i x).1
  have hetc : ∀ i x, Continuous (et i x) := fun i x => (hetPS i x).1.continuous
  let Et : ∀ i, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ) := fun i =>
    (S i).sup fun x => Submodule.span ℂ (Set.range fun k : unitaryCompact F (B.size i) =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (B.size i) F) (k : _) (et i x))
  have : ∀ i, FiniteDimensional ℂ (Et i) := fun i => by
    have : ∀ x, FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : unitaryCompact F (B.size i) =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (B.size i) F) (k : _) (et i x))) :=
      fun x => (het i x).2
    exact Submodule.finiteDimensional_finset_sup _ _
  have hEtPS : ∀ i, Et i ≤ principalSeries F (B.size i) (χ i) := fun i =>
    Finset.sup_le fun x _ => Submodule.span_le.mpr (by
      rintro _ ⟨k, rfl⟩
      exact rightTranslation_mem_principalSeries (χ i) (hetPS i x) _)
  have hmemEt : ∀ i, ∀ x ∈ S i, ∀ k : unitaryCompact F (B.size i),
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (B.size i) F) (k : _) (et i x) ∈ Et i :=
    fun i x hx k => Finset.le_sup (f := fun x => Submodule.span ℂ (Set.range
      fun k : unitaryCompact F (B.size i) =>
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (B.size i) F) (k : _) (et i x))) hx
      (Submodule.subset_span ⟨k, rfl⟩)
  choose S' ε hε hint' using fun i => exists_finset_interpolation (Et i)
  have hεs : ∀ i z, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ (ε i z) :=
    fun i z => (hEtPS i (hε i z)).1
  have hexp : ∀ i, ∀ x ∈ S i, ∀ (k : unitaryCompact F (B.size i)) y,
      et i x (y * (k : Langlands.GeneralLinear (B.size i) F)) =
        ∑ z ∈ S' i, et i x (z * (k : Langlands.GeneralLinear (B.size i) F)) * ε i z y :=
    fun i x hx k y => hint' i _ (hmemEt i x hx k) y
  have hTe : ∀ i, ∀ x ∈ S i, ∀ (k : unitaryCompact F (B.size i)) y,
      ∑ z ∈ S' i, et i x (z * (k : Langlands.GeneralLinear (B.size i) F)) *
        distributionTransform F (D i) (c i) (ν i) (ε i z) y =
        e i x (y * (k : Langlands.GeneralLinear (B.size i) F)) := by
    intro i x hx k y
    have h1 : Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (B.size i) F) (k : _) (et i x) =
        ∑ z ∈ S' i, et i x (z * (k : Langlands.GeneralLinear (B.size i) F)) • ε i z := by
      funext y'
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hint' i _ (hmemEt i x hx k) y'
    have h2 := congrFun (congrArg (distributionTransform F (D i) (c i) (ν i)) h1) y
    rw [distributionTransform_rightTranslation, hTet,
      distributionTransform_sum (D i) (c i) (ν i) (hν i) _ _ _ (hεs i)] at h2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
    exact h2.symm
  let μK : Measure (∀ i : Fin B.length, unitaryCompact F (B.size i)) := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μK := by
    constructor
    have h := Measure.haarMeasure_self (K₀ :=
      (⊤ : TopologicalSpace.PositiveCompacts (∀ i : Fin B.length, unitaryCompact F (B.size i))))
    simpa [μK] using h
  let φ : Matrix.unitaryGroup (Fin N) F → ℂ := fun κ =>
    gridAverage S et μK (slice B s f (Unitary.toUnits κ)) 1
  have hφc : Continuous φ := by
    have h := (continuous_gridAverage_slice S et μK s hf.1.1.continuous hetc).comp
      (continuous_matrixUnitaryToCompact F N)
    have hcoe : ∀ κ : Matrix.unitaryGroup (Fin N) F,
        ((matrixUnitaryToCompact F N κ : unitaryCompact F N) : Langlands.GeneralLinear N F) =
          Unitary.toUnits κ := fun κ => rfl
    refine h.congr fun κ => ?_
    simp only [Function.comp_apply, hcoe, φ]
  have hφfin := finiteDimensional_gridAverage_slice S et μK hetc hf
  have hφT : ∀ (a : Fin N → Fˣ) (t : Matrix.unitaryGroup (Fin N) F),
      (t : Matrix (Fin N) (Fin N) F) = Matrix.diagonal (fun i => (a i : F)) →
      ∀ κ, φ (t * κ) = principalSeriesCharacter F N (twistedCoordinateCharacter B χ s) a * φ κ := by
    intro a t ht κ
    have ha := norm_eq_one_of_diagonal_mem_unitaryGroup a t ht
    let e' : ∀ j, Fin (B.size j) → Fˣ := fun j c => a (B.index j c)
    have hae : a = fun p => e' (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2 := by
      funext p
      change a p = a (B.indexEquiv (B.indexEquiv.symm p))
      rw [Equiv.apply_symm_apply]
    have ht' : Unitary.toUnits t =
        B.leviEmbedding F (fun j => (Iwasawa.diagonalUnits (e' j) : Langlands.GeneralLinear _ F)) := by
      rw [Jacquet.leviEmbedding_diagonalUnits, ← hae]
      apply Units.ext
      rw [Iwasawa.diagonalUnits_val]
      exact ht
    have he' : ∀ j c, ‖(e' j c : F)‖ = 1 := fun j c => ha _
    change gridAverage S et μK (slice B s f (Unitary.toUnits (t * κ))) 1 =
      _ * gridAverage S et μK (slice B s f (Unitary.toUnits κ)) 1
    rw [map_mul, ht', gridAverage_slice_diagonal_mul S et μK χ hetPS s f e' he', hae,
      principalSeriesCharacter_twisted, inducingCharacter_diagonal_eq_one s e' he', one_mul]
  obtain ⟨f'', hf''K, hf''φ⟩ := hKext N (twistedCoordinateCharacter B χ s)
    (twistedCoordinateCharacter_spec hχ s) φ hφc hφfin hφT
  have hPS1 : principalSeriesCharacter F N (twistedCoordinateCharacter B χ s) 1 = 1 := by
    simp [principalSeriesCharacter, (twistedCoordinateCharacter_spec hχ s _).2.1]
  have hf'' : f'' ∈ inducedKFinite πt (fun p => s (B.coordinateBlock p)) := by
    refine mem_inducedKFinite_of_character_covariance χt hχmem hf''K.1.1
      ⟨fun u hu g => ?_, fun m g => ?_⟩ hf''K.2
    · rw [singletons_unipotentSubgroup] at hu
      have h := hf''K.1.2 1 ⟨u, hu⟩ g
      rwa [map_one, one_mul, hPS1, one_mul] at h
    · obtain ⟨t, rfl⟩ := exists_singletonLevi_eq m
      rw [leviEmbedding_singletonLevi, characterInducingMultiplier_singletonLevi_twisted χt χ hχχ]
      have h := hf''K.1.2 t 1 g
      simpa using h
  have hval : ∀ κ ∈ unitaryCompact F N, f'' κ = gridAverage S et μK (slice B s f κ) 1 := by
    intro κ hκ
    have hκ' : Unitary.toUnits (⟨(κ : Matrix (Fin N) (Fin N) F), hκ⟩ :
        Matrix.unitaryGroup (Fin N) F) = κ := Units.ext rfl
    have h := hf''φ ⟨(κ : Matrix (Fin N) (Fin N) F), hκ⟩
    rw [hκ'] at h
    rw [h]
    show gridAverage S et μK (slice B s f (Unitary.toUnits _)) 1 = _
    rw [hκ']
  have hslice : ∀ κ ∈ unitaryCompact F N, ∀ m,
      slice B s f'' κ m = gridAverage S et μK (slice B s f κ) m :=
    fun κ hκ m => slice_eq_gridAverage S et μK χt χ hχt hχχ hetPS s f hf'' hval hκ m
  have hI : ∀ κ ∈ unitaryCompact F N, ∀ m,
      Integrable (gridIntegrand S et (slice B s f κ) m) μK :=
    fun κ _ m => integrable_gridIntegrand S et μK (continuous_of_mem_leviProduct (hcov.2 κ)) hetc m
  have hQ : ∀ κ ∈ unitaryCompact F N, ∀ m,
      slice B s (leviDistributionTransform B D c ν f'') κ m = slice B s f κ m := by
    intro κ hκ m
    have hsum : ∀ m, slice B s f'' κ m = ∑ q : Fintype.piFinset S',
        gridAverage S et μK (slice B s f κ) q * ∏ i, ε i ((q : B.Levi F) i) (m i) := by
      intro m
      rw [hslice κ hκ m, gridAverage_eq_sum S et μK S' ε hexp _ (hI κ hκ) m]
      exact (Finset.sum_coe_sort (Fintype.piFinset S') fun q =>
        gridAverage S et μK (slice B s f κ) q * ∏ i, ε i (q i) (m i)).symm
    rw [slice_leviDistributionTransform_eq D c ν hD hν s hf''.1.1 hκ
      (fun q : Fintype.piFinset S' => gridAverage S et μK (slice B s f κ) q)
      (fun q i => ε i ((q : B.Levi F) i)) (fun q i => hεs i _) hsum m]
    refine (Finset.sum_coe_sort (Fintype.piFinset S') (fun q =>
      gridAverage S et μK (slice B s f κ) q *
        ∏ i, distributionTransform F (D i) (c i) (ν i) (ε i (q i)) (m i))).trans ?_
    refine sum_gridAverage_mul_eq S et μK S' e
      (fun i z => distributionTransform F (D i) (c i) (ν i) (ε i z)) hTe _ ?_ (hI κ hκ) m
    intro k y
    have hΦ : (fun y : B.Levi F => slice B s f κ (y * (compactLeviPoint B k)⁻¹)) ∈
        sliceSpan B s f :=
      mul_compact_mem_sliceSpan s f (slice_mem_sliceSpan s f hκ) fun j => inv_mem (k j).2
    exact grid_interpolation (fun i => partialSpan (sliceSpan B s f) i) S e hint
      (fun y : B.Levi F => slice B s f κ (y * (compactLeviPoint B k)⁻¹))
      (fun i m' => leviPartialEvaluation_mem_partialSpan hΦ m' i) y
  refine ⟨f'', hf'', ?_⟩
  have hQmem := (leviDistributionTransform_mem_inducedKFinite D c ν χt χ hD hν hT hχt hχχ s
    hf'').1
  have hinj := compactRestriction_injective (π := π) (s := s)
    (show compactRestriction ⟨_, hQmem⟩ = compactRestriction ⟨f, hf⟩ by
      funext κ m
      exact hQ κ κ.2 m)
  exact congrArg Subtype.val hinj

end Onto

end Langlands.NormalizedIntertwining.Archimedean
