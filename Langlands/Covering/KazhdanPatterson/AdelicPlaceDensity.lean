import Langlands.Covering.KazhdanPatterson.AdelicTopology
import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicGL
import Langlands.Global.RationalGLWeakApproximation

/-! # Dense sets of adelic cover elements prescribed at one place

A continuous function on an adelic cover that is left invariant under a lift of the rational
points and vanishes on the elements whose base coordinate at one place is trivial vanishes
everywhere, because the translates of those elements by the rational lift are dense. This module
proves that density, by weak approximation at a single place.

* `Langlands.dense_setOf_mem_of_map_mul`: if `c (e * j x) = c e * p x` for a continuous
  homomorphism `j` and an open map `p`, the preimage under `c` of a dense set is dense.
* `RestrictedProductCocycleData.placeCoordinate`, the one definition of the module: the base
  coordinate at a place `i` of an element of the adelic cover, as a homomorphism to the local
  group.
* `RestrictedProductCocycleData.dense_setOf_placeCoordinate_mem`: in the adelic cover of a
  restricted product of local covers, the elements whose base coordinate at a place `i` lies in a
  dense subset of the local group form a dense set, if the projection of the local cover at `i`
  is open.
* `kpNumberField_denseRange_generalLinear_map`: `GL_r(K)` is dense in `GL_r(K_v)` at every place
  `v` of a number field `K`.
* `kpNumberField_dense_setOf_exists_placeCoordinate_rational_mul_eq_one`: for an adelic cover of
  `GL_r` over a number field with the tame levels and any map `σ` sending a rational point to an
  element over it, the elements `e` such that `σ γ * e` has trivial base coordinate at a given
  place for some rational `γ` form a dense set.
-/

noncomputable section

open Set Topology Filter

namespace Langlands

open NormalizedTwoCocycle.Extension (projection)

/-- If `c (e * j x) = c e * p x` for a continuous homomorphism `j` and an open map `p`, then the
preimage under `c` of a dense set is dense. -/
theorem dense_setOf_mem_of_map_mul {E G L : Type*} [TopologicalSpace E] [MulOneClass E]
    [ContinuousMul E] [TopologicalSpace G] [Group G] [ContinuousMul G] [TopologicalSpace L]
    [MulOneClass L] (c : E → G) (j : L →* E) (hj : Continuous j) (p : L → G) (hp : IsOpenMap p)
    (hcp : ∀ e x, c (e * j x) = c e * p x) {S : Set G} (hS : Dense S) :
    Dense {e | c e ∈ S} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨e, he⟩
  have hV : IsOpen ((fun x => e * j x) ⁻¹' U) := hU.preimage (continuous_const.mul hj)
  have h1 : (1 : L) ∈ (fun x => e * j x) ⁻¹' U := by simpa using he
  have hO : IsOpen ((fun y => c e * y) '' (p '' ((fun x => e * j x) ⁻¹' U))) :=
    isOpenMap_mul_left (c e) _ (hp _ hV)
  obtain ⟨g, hgO, hgS⟩ := hS.inter_open_nonempty _ hO ⟨_, _, ⟨1, h1, rfl⟩, rfl⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hgO
  exact ⟨e * j x, hx, by simpa [hcp] using hgS⟩

namespace KazhdanPatterson.RestrictedProductCocycleData

attribute [local instance] trivialCoefficientAction

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
  {K : ∀ i, Subgroup (G i)} {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData K A)

/-- The base coordinate at the index `i` of an element of the adelic cover, as a homomorphism to
the local group `G i`. -/
def placeCoordinate (i : ι) : D.cocycle.Extension →* G i where
  toFun e := e.right i
  map_one' := rfl
  map_mul' e e' := by
    change (projection D.cocycle (e * e')) i = _
    rw [map_mul]
    rfl

@[simp]
theorem placeCoordinate_apply (i : ι) (e : D.cocycle.Extension) :
    D.placeCoordinate i e = e.right i :=
  rfl

/-- The local cover at `i`, included in the adelic cover, has its own projection as base
coordinate at `i`. -/
@[simp]
theorem placeCoordinate_localEmbedding [DecidableEq ι] (i : ι)
    (x : (D.localCocycle i).Extension) :
    D.placeCoordinate i (D.localEmbedding i x) = projection (D.localCocycle i) x := by
  rw [placeCoordinate_apply, localEmbedding_right]
  simp

variable [∀ i, TopologicalSpace (D.localCocycle i).Extension]
  [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]

/-- In the adelic cover, the elements whose base coordinate at one index lies in a dense subset
of the local group form a dense set, if the projection of the local cover at that index is
open. -/
theorem dense_setOf_placeCoordinate_mem [DecidableEq ι] [Nonempty ι]
    (hOpen : ∀ᶠ i in cofinite, IsOpen (D.liftedLevel i : Set (D.localCocycle i).Extension))
    (i : ι) [TopologicalSpace (G i)] [IsTopologicalGroup (G i)]
    (hπ : IsOpenMap (projection (D.localCocycle i))) {S : Set (G i)} (hS : Dense S) :
    @Dense D.cocycle.Extension D.adelicTopology {e | D.placeCoordinate i e ∈ S} := by
  let := D.adelicTopology
  have := D.adelic_isTopologicalGroup hOpen
  exact dense_setOf_mem_of_map_mul (D.placeCoordinate i) (D.localEmbedding i)
    (D.continuous_localEmbedding hOpen i) (projection (D.localCocycle i)) hπ
    (fun e x => by rw [map_mul, placeCoordinate_localEmbedding]) hS

end KazhdanPatterson.RestrictedProductCocycleData

namespace KazhdanPatterson

open KTheory (placeCompletion)
open NumberField IsDedekindDomain Langlands.Global

universe u

section NumberField

variable {K : Type u} [Field K] [NumberField K]

local notation "V" => KTheory.NumberFieldPlace K
local notation "E" => placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

/-- Every completion of a number field is a topological division ring. -/
instance kpNumberFieldPlaceIsTopologicalDivisionRing : ∀ v : V, IsTopologicalDivisionRing (E v)
  | .inl v => inferInstanceAs (IsTopologicalDivisionRing (HeightOneSpectrum.adicAbv K v).Completion)
  | .inr w => inferInstanceAs (IsTopologicalDivisionRing w.Completion)

/-- Every completion of a number field is a `T₁` space. -/
instance kpNumberFieldPlaceT1Space : ∀ v : V, T1Space (E v)
  | .inl v => inferInstanceAs (T1Space (HeightOneSpectrum.adicAbv K v).Completion)
  | .inr w => inferInstanceAs (T1Space w.Completion)

/-- A number field is dense in each of its completions. -/
theorem kpNumberField_denseRange_algebraMap : ∀ v : V, DenseRange (algebraMap K (E v))
  | .inl v => UniformSpace.Completion.denseRange_coe.comp
      (WithAbs.equiv (HeightOneSpectrum.adicAbv K v)).symm.surjective.denseRange
      (UniformSpace.Completion.continuous_coe _)
  | .inr w => by
      change DenseRange (algebraMap K w.Completion)
      refine Dense.mono ?_ (InfinitePlace.Completion.denseRange_coe (v := w))
      rintro _ ⟨x, rfl⟩
      exact ⟨WithAbs.equiv w.1 x, rfl⟩

/-- The rational invertible matrices are dense in the invertible matrices over each completion. -/
theorem kpNumberField_denseRange_generalLinear_map (r : ℕ) (v : V) :
    DenseRange (Matrix.GeneralLinearGroup.map (algebraMap K (E v)) : GeneralLinear r K → _) := by
  have hs : Function.Surjective (fun x : E v => fun _ : Unit => x) :=
    fun f => ⟨f (), funext fun u => by cases u; rfl⟩
  have hdiag : DenseRange (fun x : K => fun _ : Unit => algebraMap K (E v) x) :=
    hs.denseRange.comp (kpNumberField_denseRange_algebraMap v) (continuous_pi fun _ => continuous_id)
  have h := Global.denseRange_generalLinear_of_denseDiagonal (fun _ : Unit => E v) hdiag r
  exact (Function.Surjective.denseRange (fun x => ⟨fun _ : Unit => x, rfl⟩)).comp h
    (continuous_apply ())

section Adelic

attribute [local instance] trivialCoefficientAction

variable {n : ℕ} [NeZero n] {r : ℕ} {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

/-- An element of the adelic cover whose projection is a rational point `γ` has the image of `γ`
as its base coordinate at every place. -/
theorem placeCoordinate_eq_of_kpNumberFieldAdelicProjection_eq_rational {e : D.cocycle.Extension}
    {γ : RationalGL K r}
    (h : kpNumberFieldAdelicProjection D e = AdelicGL.rational K r γ)
    (v : V) : D.placeCoordinate v e = Matrix.GeneralLinearGroup.map (algebraMap K (E v)) γ := by
  rw [RestrictedProductCocycleData.placeCoordinate_apply]
  have h1 : e.right = (kpNumberFieldAdelicLinearHomeomorph (K := K) n r).symm
      (AdelicGL.rational K r γ) := by
    rw [← h, kpNumberFieldAdelicProjection_apply]
    simp
  rw [h1, ← kpNumberFieldAdelicLinearHomeomorph_diagonal (K := K) (n := n) (r := r)
    (eventually_le_adelicTameLinearLevel O (kpNumberFieldTamePlaces n)
      (eventually_kpNumberFieldTamePlaces n)) γ]
  simp
  rfl

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]

/-- Let `σ` send each rational point `γ` to an element of the adelic cover over `γ`. At any place
`v` at which the projection of the local cover is open, the elements `e` of the adelic cover such
that `σ γ * e` has trivial base coordinate at `v` for some rational `γ` form a dense set. -/
theorem kpNumberField_dense_setOf_exists_placeCoordinate_rational_mul_eq_one
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (v : V) (hπ : IsOpenMap (projection (D.localCocycle v)))
    (σ : RationalGL K r → D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ) :
    @Dense D.cocycle.Extension D.adelicTopology
      {e | ∃ γ, D.placeCoordinate v (σ γ * e) = 1} := by
  classical
  let := D.adelicTopology
  refine Dense.mono ?_ (D.dense_setOf_placeCoordinate_mem hOpen v hπ
    (kpNumberField_denseRange_generalLinear_map r v))
  rintro e ⟨δ, hδ⟩
  refine ⟨δ⁻¹, ?_⟩
  rw [map_mul,
    placeCoordinate_eq_of_kpNumberFieldAdelicProjection_eq_rational D (hσ δ⁻¹) v, ← hδ, ← map_mul,
    inv_mul_cancel, map_one]

end Adelic

end NumberField

end KazhdanPatterson

end Langlands
