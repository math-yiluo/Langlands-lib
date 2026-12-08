import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviBlockRestriction
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviMajorantBound
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesCompactPicture
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactRestriction
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnipotentLeviCompact

/-!
# The Levi product transform maps the Borel induction into the block induction

Let `f` be a `K`-finite function of the induction from the Borel subgroup of the characters
`g ↦ χ_{i,a}(det g)` of the coordinates `(i, a)` of the blocks of a shape `B`. Its slice at a
point of `K` is a finite sum of products of `K_i`-finite functions of the principal series of the
blocks. If the distribution transforms `T_i` map these principal series into blocks `π_i`, the
Levi product transform of `f` lies in the induction `I(π, s)`. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal
open MeasureTheory

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis BlockShape

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-! ### The Borel subgroup of the Levi -/

/-- The inducing character is trivial on Levi elements with upper unipotent blocks. -/
theorem inducingCharacter_eq_one_of_upperUnipotent (s : Fin B.length → ℂ) {u : B.Levi F}
    (hu : ∀ j, u j ∈ upperUnipotent (B.size j) F) : inducingCharacter B s u = 1 := by
  unfold inducingCharacter
  refine Finset.prod_eq_one fun j _ => ?_
  rw [normalizedDeterminantAbs_upperUnipotent (hu j)]
  simp

section Covariance

variable {πt : Blocks F (singletons N)}
  (χt : ∀ p : Fin (singletons N).length, Langlands.GeneralLinear ((singletons N).size p) F →* ℂˣ)

/-- Left multiplication of the argument of a slice by an element of the Borel subgroup of the
Levi multiplies the slice by a constant. -/
theorem slice_diagonal_unipotent_mul
    (hχt : ∀ p (v : (πt p).KFinite) g, v.val g = (χt p g : ℂ) * v.val 1)
    (s : Fin B.length → ℂ) {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ inducedKFinite πt (fun p => s (B.coordinateBlock p)))
    (g : Langlands.GeneralLinear N F) (e : ∀ j, Fin (B.size j) → Fˣ) {u : B.Levi F}
    (hu : ∀ j, u j ∈ upperUnipotent (B.size j) F) (x : B.Levi F) :
    slice B s f g
        ((fun j => (Iwasawa.diagonalUnits (e j) : Langlands.GeneralLinear (B.size j) F)) * u * x) =
      ((inducingCharacter B s
          (fun j => (Iwasawa.diagonalUnits (e j) : Langlands.GeneralLinear (B.size j) F)))⁻¹ *
        characterInducingMultiplier χt (fun p => s (B.coordinateBlock p))
          (singletonLevi F fun p => e (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2)) *
        slice B s f g x := by
  have h1 : B.leviEmbedding F
        (fun j => (Iwasawa.diagonalUnits (e j) : Langlands.GeneralLinear (B.size j) F)) =
      (singletons N).leviEmbedding F
        (singletonLevi F fun p => e (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2) := by
    rw [leviEmbedding_singletonLevi, Jacquet.leviEmbedding_diagonalUnits]
  have h2 : B.leviEmbedding F u ∈ (singletons N).unipotentSubgroup F := by
    rw [singletons_unipotentSubgroup]
    exact leviEmbedding_mem_upperUnipotent B u hu
  have hcov : f ∈ covariantFunctions πt (fun p => s (B.coordinateBlock p)) := hf.1.2 []
  have hcc : f ((singletons N).leviEmbedding F
        (singletonLevi F fun p => e (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2) *
          (B.leviEmbedding F u * (B.leviEmbedding F x * g))) =
      characterInducingMultiplier χt (fun p => s (B.coordinateBlock p))
          (singletonLevi F fun p => e (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2) *
        f (B.leviEmbedding F u * (B.leviEmbedding F x * g)) :=
    inducedKFinite_character_covariance χt hχt ⟨f, hf⟩ _ _
  have harg : B.leviEmbedding F
        ((fun j => (Iwasawa.diagonalUnits (e j) : Langlands.GeneralLinear (B.size j) F)) * u * x) *
          g =
      (singletons N).leviEmbedding F
          (singletonLevi F fun p => e (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2) *
        (B.leviEmbedding F u * (B.leviEmbedding F x * g)) := by
    rw [map_mul, map_mul, h1, mul_assoc, mul_assoc]
  simp only [slice]
  rw [harg, hcc, hcov.1 _ h2,
    inducingCharacter_mul', inducingCharacter_mul', inducingCharacter_eq_one_of_upperUnipotent s hu,
    mul_one, mul_inv]
  ring

/-- Fixing all Levi coordinates but one in a slice at a point of `K` gives a multiple of the
block restriction of a slice at another point of `K`. -/
theorem exists_slice_update_eq
    (hχt : ∀ p (v : (πt p).KFinite) g, v.val g = (χt p g : ℂ) * v.val 1)
    (s : Fin B.length → ℂ) {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ inducedKFinite πt (fun p => s (B.coordinateBlock p)))
    {κ : Langlands.GeneralLinear N F} (hκ : κ ∈ unitaryCompact F N) (m : B.Levi F)
    (i : Fin B.length) :
    ∃ (c : ℂ) (κ' : Langlands.GeneralLinear N F), κ' ∈ unitaryCompact F N ∧
      ∀ x : Langlands.GeneralLinear (B.size i) F,
        slice B s f κ (Function.update m i x) = c * slice B s f κ' (Pi.mulSingle i x) := by
  classical
  choose a u k hk hm using fun j =>
    PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact (F := F) (m j)
  let e : ∀ j, Fin (B.size j) → Fˣ := Function.update a i 1
  let u' : B.Levi F :=
    Function.update (fun j => (u j : Langlands.GeneralLinear (B.size j) F)) i 1
  let k' : B.Levi F := Function.update k i 1
  have hu' : ∀ j, u' j ∈ upperUnipotent (B.size j) F := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [u', Function.update_self]
      exact one_mem _
    · simp only [u', Function.update_of_ne hj]
      exact (u j).2
  have hk' : ∀ j, k' j ∈ unitaryCompact F (B.size j) := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [k', Function.update_self]
      exact one_mem _
    · simp only [k', Function.update_of_ne hj]
      exact hk j
  have hdecomp : ∀ x : Langlands.GeneralLinear (B.size i) F, Function.update m i x =
      (fun j => (Iwasawa.diagonalUnits (e j) : Langlands.GeneralLinear (B.size j) F)) * u' *
        Pi.mulSingle i x * k' := by
    intro x
    funext j
    by_cases hj : j = i
    · subst hj
      simp [e, u', k']
    · simp [e, u', k', Function.update_of_ne hj, Pi.mulSingle_eq_of_ne hj, hm j]
  refine ⟨(inducingCharacter B s
      (fun j => (Iwasawa.diagonalUnits (e j) : Langlands.GeneralLinear (B.size j) F)))⁻¹ *
      characterInducingMultiplier χt (fun p => s (B.coordinateBlock p))
        (singletonLevi F fun p => e (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2),
    B.leviEmbedding F k' * κ,
    mul_mem (PrincipalSeries.leviEmbedding_mem_unitaryCompact k' hk') hκ, fun x => ?_⟩
  rw [hdecomp x, PrincipalSeries.slice_mul_unitary s f κ _ k' hk',
    slice_diagonal_unipotent_mul χt hχt s hf _ e hu']

end Covariance

/-! ### The spans of the block restrictions of slices -/

variable (B) in
/-- The span of the restrictions `x ↦ slice B s f κ (x at i)` to the block `i` of the slices of
`f` at the points `κ` of `K`. -/
def blockSliceSpan (s : Fin B.length → ℂ) (f : Langlands.GeneralLinear N F → ℂ)
    (i : Fin B.length) : Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ) :=
  Submodule.span ℂ (Set.range fun κ : unitaryCompact F N =>
    fun x : Langlands.GeneralLinear (B.size i) F =>
      slice B s f (κ : Langlands.GeneralLinear N F) (Pi.mulSingle i x))

/-- For a `K`-finite `f`, the span of the block restrictions of its slices at the points of `K`
is finite-dimensional. -/
theorem finiteDimensional_blockSliceSpan (s : Fin B.length → ℂ)
    {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F))
      (unitaryCompact F N)) (i : Fin B.length) :
    FiniteDimensional ℂ (blockSliceSpan B s f i) := by
  classical
  let W := Submodule.span ℂ (Set.range fun k' : unitaryCompact F N =>
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k' : _) f)
  have hW : FiniteDimensional ℂ W := (mem_kFiniteVectors_iff _ _ _).mp hf
  let T : (Langlands.GeneralLinear N F → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear (B.size i) F → ℂ) :=
    LinearMap.funLeft ℂ ℂ (fun x => (Pi.mulSingle i x : B.Levi F)) ∘ₗ
      PrincipalSeries.sliceOne s
  have hfin : FiniteDimensional ℂ (W.map T) := inferInstance
  refine Submodule.finiteDimensional_of_le (Submodule.span_le.mpr ?_ : _ ≤ W.map T)
  rintro _ ⟨κ, rfl⟩
  have heq : (fun x : Langlands.GeneralLinear (B.size i) F =>
        slice B s f (κ : Langlands.GeneralLinear N F) (Pi.mulSingle i x)) =
      T (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (κ : _) f) := by
    funext x
    change _ = slice B s (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (κ : _) f) 1
      (Pi.mulSingle i x)
    rw [PrincipalSeries.slice_rightTranslation_one]
  show (fun x : Langlands.GeneralLinear (B.size i) F =>
      slice B s f (κ : Langlands.GeneralLinear N F) (Pi.mulSingle i x)) ∈ W.map T
  rw [heq]
  exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨κ, rfl⟩)

section Covariance

variable {πt : Blocks F (singletons N)}
  (χt : ∀ p : Fin (singletons N).length, Langlands.GeneralLinear ((singletons N).size p) F →* ℂˣ)
  (χ : Fin B.length → ℕ → Fˣ → ℂ)

/-- The block restrictions of the slices at the points of `K` are `K_i`-finite functions of the
principal series of the characters `χ_{i,0}, …, χ_{i,N_i-1}`. -/
theorem blockSliceSpan_le_kFiniteFunctions
    (hχt : ∀ p (v : (πt p).KFinite) g, v.val g = (χt p g : ℂ) * v.val 1)
    (hχχ : ∀ l (c : Fin (B.size l)) (x : Fˣ),
      (χt (B.index l c) (GeneralLinear.scalar x) : ℂ) = χ l c x)
    (s : Fin B.length → ℂ) {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ inducedKFinite πt (fun p => s (B.coordinateBlock p))) (i : Fin B.length) :
    blockSliceSpan B s f i ≤
      kFiniteFunctions (principalSeries F (B.size i) (χ i)) (unitaryCompact F (B.size i)) := by
  classical
  have := finiteDimensional_blockSliceSpan s hf.2 i
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨κ, rfl⟩
  refine ⟨slice_mulSingle_mem_principalSeries χt χ hχt hχχ s hf κ.2 i,
    (mem_kFiniteVectors_iff _ _ _).mpr ?_⟩
  refine Submodule.finiteDimensional_of_le
    (Submodule.span_le.mpr ?_ : _ ≤ blockSliceSpan B s f i)
  rintro _ ⟨kl, rfl⟩
  let q : B.Levi F := Pi.mulSingle i (kl : Langlands.GeneralLinear (B.size i) F)
  have hq : ∀ j, q j ∈ unitaryCompact F (B.size j) := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [q, Pi.mulSingle_eq_same]
      exact kl.2
    · simp only [q, Pi.mulSingle_eq_of_ne hj]
      exact one_mem _
  have heq : Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (B.size i) F)
      (kl : Langlands.GeneralLinear (B.size i) F)
        (fun x => slice B s f (κ : Langlands.GeneralLinear N F) (Pi.mulSingle i x)) =
      fun x => slice B s f (B.leviEmbedding F q * κ) (Pi.mulSingle i x) := by
    funext x
    change slice B s f (κ : Langlands.GeneralLinear N F)
      (Pi.mulSingle i (x * (kl : Langlands.GeneralLinear (B.size i) F))) = _
    rw [Pi.mulSingle_mul, PrincipalSeries.slice_mul_unitary s f _ _ q hq]
  show Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (B.size i) F)
      (kl : Langlands.GeneralLinear (B.size i) F)
        (fun x => slice B s f (κ : Langlands.GeneralLinear N F) (Pi.mulSingle i x)) ∈
      blockSliceSpan B s f i
  rw [heq]
  exact Submodule.subset_span
    ⟨⟨_, mul_mem (PrincipalSeries.leviEmbedding_mem_unitaryCompact q hq) κ.2⟩, rfl⟩

/-- The slice at a point of `K` of a `K`-finite function of the Borel induction is a finite sum
of products of `K_i`-finite functions of the principal series of the blocks. -/
theorem exists_slice_eq_sum_prod
    (hχt : ∀ p (v : (πt p).KFinite) g, v.val g = (χt p g : ℂ) * v.val 1)
    (hχχ : ∀ l (c : Fin (B.size l)) (x : Fˣ),
      (χt (B.index l c) (GeneralLinear.scalar x) : ℂ) = χ l c x)
    (s : Fin B.length → ℂ) {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ inducedKFinite πt (fun p => s (B.coordinateBlock p)))
    {κ : Langlands.GeneralLinear N F} (hκ : κ ∈ unitaryCompact F N) :
    ∃ (T : Type) (_ : Fintype T) (a : T → ℂ)
      (w : T → ∀ i, Langlands.GeneralLinear (B.size i) F → ℂ),
      (∀ t i, w t i ∈
        kFiniteFunctions (principalSeries F (B.size i) (χ i)) (unitaryCompact F (B.size i))) ∧
      ∀ m, slice B s f κ m = ∑ t, a t * ∏ i, w t i (m i) := by
  classical
  have : ∀ i, FiniteDimensional ℂ (blockSliceSpan B s f i) := fun i =>
    finiteDimensional_blockSliceSpan s hf.2 i
  have hΦ : ∀ i (m : B.Levi F),
      (fun x => slice B s f κ (Function.update m i x)) ∈ blockSliceSpan B s f i := by
    intro i m
    obtain ⟨c, κ', hκ', hc⟩ := exists_slice_update_eq χt hχt s hf hκ m i
    have h : (fun x => slice B s f κ (Function.update m i x)) =
        c • fun x : Langlands.GeneralLinear (B.size i) F => slice B s f κ' (Pi.mulSingle i x) := by
      funext x
      rw [hc]
      rfl
    rw [h]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨κ', hκ'⟩, rfl⟩)
  obtain ⟨T, hT, a, w, hw, hsum⟩ :=
    exists_sum_prod_of_separately_mem (fun i => blockSliceSpan B s f i) (slice B s f κ) hΦ
  exact ⟨T, hT, a, w, fun t i => blockSliceSpan_le_kFiniteFunctions χt χ hχt hχχ s hf i (hw t i),
    hsum⟩

end Covariance

/-! ### Slices of functions invariant under the unipotent radical -/

/-- The right translates of functions in `π_1 ⊗ ⋯ ⊗ π_m` by Levi elements stay in it. -/
theorem leviProduct_mul_right {π : Blocks F B} {φ : B.Levi F → ℂ} (hφ : φ ∈ leviProduct π)
    (m₀ : B.Levi F) : (fun m => φ (m * m₀)) ∈ leviProduct π := by
  let L : (B.Levi F → ℂ) →ₗ[ℂ] (B.Levi F → ℂ) := LinearMap.funLeft ℂ ℂ fun m => m * m₀
  have hle : leviProduct π ≤ (leviProduct π).comap L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, rfl⟩
    refine Submodule.subset_span ⟨fun i => ⟨Whittaker.rightTranslation ℂ
      (Langlands.GeneralLinear (B.size i) F) (m₀ i) (v i), (π i).translate _ _ (v i).2⟩, ?_⟩
    funext m
    rfl
  exact hle hφ

/-- The slice at `u ι(m₀) k` of a function invariant under the unipotent radical is a multiple of
the right translate by `m₀` of its slice at `k`. -/
theorem slice_unipotent_levi_mul (s : Fin B.length → ℂ) {φ : Langlands.GeneralLinear N F → ℂ}
    (hU : ∀ u ∈ B.unipotentSubgroup F, ∀ g, φ (u * g) = φ g)
    {u : Langlands.GeneralLinear N F} (hu : u ∈ B.unipotentSubgroup F) (m₀ : B.Levi F)
    (k : Langlands.GeneralLinear N F) :
    slice B s φ (u * B.leviEmbedding F m₀ * k) =
      inducingCharacter B s m₀ • fun m => slice B s φ k (m * m₀) := by
  funext m
  have hu' : B.leviEmbedding F m * u * (B.leviEmbedding F m)⁻¹ ∈ B.unipotentSubgroup F :=
    B.levi_conj_mem_unipotentSubgroup F m hu
  have hne := PrincipalSeries.inducingCharacter_ne_zero s m₀
  have hne' := PrincipalSeries.inducingCharacter_ne_zero s m
  have hg : B.leviEmbedding F m * (u * B.leviEmbedding F m₀ * k) =
      (B.leviEmbedding F m * u * (B.leviEmbedding F m)⁻¹) * (B.leviEmbedding F (m * m₀) * k) := by
    rw [map_mul]
    group
  simp only [slice, Pi.smul_apply, smul_eq_mul]
  rw [hg, hU _ hu', inducingCharacter_mul']
  field_simp

/-- Iterated right derivatives of functions of `I(π, s)_K` stay in `I(π, s)_K`. -/
theorem iteratedRightDerivative_mem_inducedKFinite {B' : BlockShape N} {π' : Blocks F B'}
    {s' : Fin B'.length → ℂ} {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ inducedKFinite π' s') :
    ∀ Xs : List (Matrix (Fin N) (Fin N) F), iteratedRightDerivative F Xs f ∈ inducedKFinite π' s'
  | [] => hf
  | X :: Xs => rightDerivative_mem_inducedKFinite (iteratedRightDerivative_mem_inducedKFinite hf Xs) X

section Transform

variable [∀ n : ℕ, MeasurableSpace (unitaryCompact F n)] [∀ n : ℕ, BorelSpace (unitaryCompact F n)]

variable {r : Fin B.length → ℕ}
  (D : ∀ i, Fin (r i) → List (Matrix (Fin (B.size i)) (Fin (B.size i)) F))
  (c : ∀ i, Fin (r i) → ℂ) (ν : ∀ i, Fin (r i) → Measure (unitaryCompact F (B.size i)))
  {π : Blocks F B} {πt : Blocks F (singletons N)}
  (χt : ∀ p : Fin (singletons N).length, Langlands.GeneralLinear ((singletons N).size p) F →* ℂˣ)
  (χ : Fin B.length → ℕ → Fˣ → ℂ)

/-- A finite product expansion of a compact slice transforms by applying the
block distribution to each factor. -/
theorem slice_leviDistributionTransform_eq_sum_prod
    (hD : ∀ i j, ∀ X ∈ D i j, X.conjTranspose = -X)
    (hν : ∀ i j, IsFiniteMeasure (ν i j))
    (s : Fin B.length → ℂ) {f : Langlands.GeneralLinear N F → ℂ}
    (hfs : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    {κ : Langlands.GeneralLinear N F} (hκ : κ ∈ unitaryCompact F N)
    {T : Type} [Fintype T] (a : T → ℂ) (w : T → ∀ i, Langlands.GeneralLinear (B.size i) F → ℂ)
    (hw : ∀ t i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ (w t i))
    (hsum : ∀ m, slice B s f κ m = ∑ t, a t * ∏ i, w t i (m i)) :
    slice B s (leviDistributionTransform B D c ν f) κ =
      ∑ t, a t • fun m : B.Levi F =>
        ∏ i, distributionTransform F (D i) (c i) (ν i) (w t i) (m i) := by
  let h := Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) κ
    ((blockFlatWeight F B).flat (sliceExponent B s) f)
  have hh : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ h :=
    ((blockFlatWeight F B).smooth_flat (sliceExponent B s) hfs).comp contMDiff_mul_right
  have hprod : ∀ m : B.Levi F, h (B.leviEmbedding F m) = ∑ t, a t * ∏ i, w t i (m i) := by
    intro m
    rw [← hsum m, slice_eq_flat s f hκ m]
    rfl
  have hQ := leviDistributionTransform_leviEmbedding B D c ν hν hh w hw a hprod
  have hQh : leviDistributionTransform B D c ν h =
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) κ
        ((blockFlatWeight F B).flat (sliceExponent B s) (leviDistributionTransform B D c ν f)) := by
    rw [leviDistributionTransform_rightTranslation, leviDistributionTransform_flat B D c ν hD _ _ hfs]
  funext m
  rw [slice_eq_flat s _ hκ m, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← hQ m, hQh]
  rfl

/-- The slice at a point of `K` of the Levi product transform of a `K`-finite function of the
Borel induction lies in `π_1 ⊗ ⋯ ⊗ π_m`. -/
theorem slice_leviDistributionTransform_mem (hD : ∀ i j, ∀ X ∈ D i j, X.conjTranspose = -X)
    (hν : ∀ i j, IsFiniteMeasure (ν i j))
    (hT : ∀ i, ∀ f ∈ kFiniteFunctions (principalSeries F (B.size i) (χ i))
        (unitaryCompact F (B.size i)),
      distributionTransform F (D i) (c i) (ν i) f ∈ (π i).KFinite)
    (hχt : ∀ p (v : (πt p).KFinite) g, v.val g = (χt p g : ℂ) * v.val 1)
    (hχχ : ∀ l (c : Fin (B.size l)) (x : Fˣ),
      (χt (B.index l c) (GeneralLinear.scalar x) : ℂ) = χ l c x)
    (s : Fin B.length → ℂ) {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ inducedKFinite πt (fun p => s (B.coordinateBlock p)))
    {κ : Langlands.GeneralLinear N F} (hκ : κ ∈ unitaryCompact F N) :
    slice B s (leviDistributionTransform B D c ν f) κ ∈ leviProduct π := by
  classical
  obtain ⟨T, _, a, w, hw, hsum⟩ := exists_slice_eq_sum_prod χt χ hχt hχχ s hf hκ
  rw [slice_leviDistributionTransform_eq_sum_prod D c ν hD hν s hf.1.1 hκ a w
    (fun t i => (hw t i).1.1) hsum]
  refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨fun i => ⟨_, (hT i _ (hw t i)).1⟩, rfl⟩

/-- The Levi product transform of a `K`-finite function of the Borel induction lies in the
covariant functions of `π` and `s`. -/
theorem leviDistributionTransform_mem_covariantFunctions
    (hD : ∀ i j, ∀ X ∈ D i j, X.conjTranspose = -X)
    (hν : ∀ i j, IsFiniteMeasure (ν i j))
    (hT : ∀ i, ∀ f ∈ kFiniteFunctions (principalSeries F (B.size i) (χ i))
        (unitaryCompact F (B.size i)),
      distributionTransform F (D i) (c i) (ν i) f ∈ (π i).KFinite)
    (hχt : ∀ p (v : (πt p).KFinite) g, v.val g = (χt p g : ℂ) * v.val 1)
    (hχχ : ∀ l (c : Fin (B.size l)) (x : Fˣ),
      (χt (B.index l c) (GeneralLinear.scalar x) : ℂ) = χ l c x)
    (s : Fin B.length → ℂ) {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ inducedKFinite πt (fun p => s (B.coordinateBlock p))) :
    leviDistributionTransform B D c ν f ∈ covariantFunctions π s := by
  have hcov : f ∈ covariantFunctions πt (fun p => s (B.coordinateBlock p)) := hf.1.2 []
  have hUf : ∀ u ∈ B.unipotentSubgroup F, ∀ g, f (u * g) = f g := by
    intro u hu g
    refine hcov.1 u ?_ g
    rw [singletons_unipotentSubgroup]
    exact B.unipotentSubgroup_le_upperUnipotent hu
  have hU : ∀ u ∈ B.unipotentSubgroup F, ∀ g,
      leviDistributionTransform B D c ν f (u * g) = leviDistributionTransform B D c ν f g :=
    fun u hu g => leviDistributionTransform_unipotent_mul B D c ν hD hf.1.1 hUf hu g
  refine ⟨hU, fun g => ?_⟩
  obtain ⟨u, m₀, k, rfl⟩ := exists_unipotent_mul_levi_mul_compact (B := B) g
  rw [slice_unipotent_levi_mul s hU u.2 m₀ k]
  exact Submodule.smul_mem _ _ (leviProduct_mul_right
    (slice_leviDistributionTransform_mem D c ν χt χ hD hν hT hχt hχχ s hf k.2) m₀)

/-- The Levi product transform maps `K`-finite functions of the Borel induction into `I(π, s)_K`,
compatibly with right derivatives. -/
theorem leviDistributionTransform_mem_inducedKFinite
    (hD : ∀ i j, ∀ X ∈ D i j, X.conjTranspose = -X)
    (hν : ∀ i j, IsFiniteMeasure (ν i j))
    (hT : ∀ i, ∀ f ∈ kFiniteFunctions (principalSeries F (B.size i) (χ i))
        (unitaryCompact F (B.size i)),
      distributionTransform F (D i) (c i) (ν i) f ∈ (π i).KFinite)
    (hχt : ∀ p (v : (πt p).KFinite) g, v.val g = (χt p g : ℂ) * v.val 1)
    (hχχ : ∀ l (c : Fin (B.size l)) (x : Fˣ),
      (χt (B.index l c) (GeneralLinear.scalar x) : ℂ) = χ l c x)
    (s : Fin B.length → ℂ) {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ inducedKFinite πt (fun p => s (B.coordinateBlock p))) :
    leviDistributionTransform B D c ν f ∈ inducedKFinite π s ∧
      ∀ X : Matrix (Fin N) (Fin N) F,
        rightDerivative (matrixModel F N) X (leviDistributionTransform B D c ν f) =
          leviDistributionTransform B D c ν (rightDerivative (matrixModel F N) X f) := by
  have hsm := leviDistributionTransform_smooth B D c ν hν hf.1.1
  refine ⟨⟨⟨hsm.1, fun Xs => ?_⟩,
    leviDistributionTransform_mem_kFiniteVectors B D c ν hν hf.1.1 hf.2⟩, hsm.2⟩
  rw [iteratedRightDerivative_leviDistributionTransform B D c ν hν hf.1.1 Xs]
  exact leviDistributionTransform_mem_covariantFunctions D c ν χt χ hD hν hT hχt hχχ s
    (iteratedRightDerivative_mem_inducedKFinite hf Xs)

end Transform

end Langlands.NormalizedIntertwining.Archimedean
