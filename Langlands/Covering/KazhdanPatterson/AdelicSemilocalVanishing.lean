import Langlands.Covering.KazhdanPatterson.AdelicPlaceVanishing
import Langlands.Global.AdelicFunctoriality.MixedWeakApproximation

/-! # Elements trivial at finitely many places of an adelic cover

Semilocal forms of the modules `AdelicPlaceDensity` and `AdelicPlaceVanishing`, for a finite set
`S` of places in place of one place.

* `RestrictedProductCocycleData.finsetEmbedding`: the homomorphism from the product of the local
  covers at the indices of a finite set `S` to the adelic cover that extends a family by `1`
  outside `S` (`finsetExtend`, `finsetLocalCovers`) and passes to the adelic central quotient.
  Central families with product one lie in its kernel. It is continuous, and its base coordinate
  at `i ∈ S` is the projection of the `i`-th entry.
* `RestrictedProductCocycleData.dense_setOf_forall_placeCoordinate_mem`: the elements whose base
  coordinates at the indices of `S` lie in a dense subset of `∏_{i ∈ S} G i` form a dense set.
* `kpPlaceAbv` and `kpNumberField_denseRange_algebraMap_pi`: weak approximation, a number field is
  dense in the product of its completions at finitely many places;
  `kpNumberField_denseRange_generalLinear_map_pi` is the same for `GL_r`.
* `kpNumberField_eq_zero_of_forall_placeCoordinate_eq_one_of_finset`: a continuous function on the
  adelic cover of `GL_r` over a number field, left invariant under a lift of the rational points,
  that vanishes on the elements with trivial base coordinates at every place of `S` vanishes.
* `kpPlacesMirabolicPreimage D S`: the elements whose base coordinate at every place of `S` lies in
  the mirabolic subgroup, with its basic membership lemmas.
-/

noncomputable section

open Set Topology Filter
open scoped RestrictedProduct

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

namespace RestrictedProductCocycleData

attribute [local instance] trivialCoefficientAction

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
  {K : ∀ i, Subgroup (G i)} {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData K A) [DecidableEq ι]

/-- The family of local cover elements equal to `x i` at the indices `i` of the finite set `S`
and to `1` elsewhere. -/
def finsetExtend (S : Finset ι) (x : ∀ i : S, (D.localCocycle i).Extension) (j : ι) :
    (D.localCocycle j).Extension :=
  if h : j ∈ S then x ⟨j, h⟩ else 1

/-- At an index of `S`, `finsetExtend` is the corresponding entry. -/
theorem finsetExtend_of_mem {S : Finset ι} (x : ∀ i : S, (D.localCocycle i).Extension) {j : ι}
    (h : j ∈ S) : D.finsetExtend S x j = x ⟨j, h⟩ := by
  simp [finsetExtend, h]

/-- Outside `S`, `finsetExtend` is `1`. -/
theorem finsetExtend_of_notMem {S : Finset ι} (x : ∀ i : S, (D.localCocycle i).Extension)
    {j : ι} (h : j ∉ S) : D.finsetExtend S x j = 1 := by
  simp [finsetExtend, h]

/-- `finsetExtend` as an element of the restricted product of the local covers. -/
def finsetLocalCovers (S : Finset ι) :
    (∀ i : S, (D.localCocycle i).Extension) →* D.RestrictedLocalCovers where
  toFun x := ⟨D.finsetExtend S x,
    (S.finite_toSet.eventually_cofinite_notMem).mono fun j hj => by
      change D.finsetExtend S x j ∈ D.liftedLevel j
      rw [D.finsetExtend_of_notMem x hj]
      exact (D.liftedLevel j).one_mem⟩
  map_one' := by
    apply RestrictedProduct.ext
    intro j
    change D.finsetExtend S 1 j = 1
    by_cases h : j ∈ S
    · rw [D.finsetExtend_of_mem _ h]
      rfl
    · exact D.finsetExtend_of_notMem _ h
  map_mul' x y := by
    apply RestrictedProduct.ext
    intro j
    change D.finsetExtend S (x * y) j = D.finsetExtend S x j * D.finsetExtend S y j
    by_cases h : j ∈ S
    · rw [D.finsetExtend_of_mem _ h, D.finsetExtend_of_mem _ h, D.finsetExtend_of_mem _ h]
      rfl
    · rw [D.finsetExtend_of_notMem _ h, D.finsetExtend_of_notMem _ h,
        D.finsetExtend_of_notMem _ h, mul_one]

/-- The homomorphism from the product of the local covers at the indices of the finite set `S`
to the adelic cover: extend a family by `1` outside `S` and pass to the adelic central quotient
by `D.coverMap`. It is not injective in general: central families with product one lie in its
kernel. -/
def finsetEmbedding (S : Finset ι) :
    (∀ i : S, (D.localCocycle i).Extension) →* D.cocycle.Extension :=
  D.coverMap.comp (D.finsetLocalCovers S)

/-- At an index `i` of `S`, the base coordinate of `finsetEmbedding` is the projection of the
`i`-th entry. -/
theorem placeCoordinate_finsetEmbedding (S : Finset ι)
    (x : ∀ i : S, (D.localCocycle i).Extension) (i : S) :
    D.placeCoordinate i (D.finsetEmbedding S x) = projection (D.localCocycle i) (x i) := by
  change (D.finsetExtend S x i).right = _
  rw [D.finsetExtend_of_mem x i.2]
  rfl

variable [∀ i, TopologicalSpace (D.localCocycle i).Extension]
  [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]

/-- The homomorphism `finsetEmbedding` from the local covers at a finite set of indices is
continuous. -/
theorem continuous_finsetEmbedding [Nonempty ι]
    (hOpen : ∀ᶠ i in cofinite, IsOpen (D.liftedLevel i : Set (D.localCocycle i).Extension))
    (S : Finset ι) : @Continuous _ _ _ D.adelicTopology (D.finsetEmbedding S) := by
  let := D.adelicTopology
  let T : Set ι := (S : Set ι)ᶜ
  have hT : cofinite ≤ 𝓟 T := le_principal_iff.mpr S.finite_toSet.compl_mem_cofinite
  let f (x : ∀ i : S, (D.localCocycle i).Extension) :
      Πʳ j, [(D.localCocycle j).Extension, D.liftedLevel j]_[𝓟 T] :=
    ⟨D.finsetExtend S x, eventually_principal.mpr fun j hj => by
      change D.finsetExtend S x j ∈ D.liftedLevel j
      rw [D.finsetExtend_of_notMem x (show j ∉ S from hj)]
      exact (D.liftedLevel j).one_mem⟩
  have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr <|
    continuous_pi fun j => by
      change Continuous (fun x : ∀ i : S, (D.localCocycle i).Extension => D.finsetExtend S x j)
      by_cases hj : j ∈ S
      · simp only [D.finsetExtend_of_mem _ hj]
        exact continuous_apply _
      · simp only [D.finsetExtend_of_notMem _ hj]
        exact continuous_const
  exact (D.coverMap_isOpenQuotientMap hOpen).continuous.comp
    ((RestrictedProduct.continuous_inclusion hT).comp hf)

/-- In the adelic cover, the elements whose base coordinates at the indices of a finite set `S`
lie in a dense subset of `∏_{i ∈ S} G i` form a dense set, if the projections of the local covers
at the indices of `S` are open. -/
theorem dense_setOf_forall_placeCoordinate_mem [Nonempty ι]
    (hOpen : ∀ᶠ i in cofinite, IsOpen (D.liftedLevel i : Set (D.localCocycle i).Extension))
    (S : Finset ι) [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    (hπ : ∀ i ∈ S, IsOpenMap (projection (D.localCocycle i)))
    {T : Set (∀ i : S, G i)} (hT : Dense T) :
    @Dense D.cocycle.Extension D.adelicTopology
      {e | (fun i : S => D.placeCoordinate i e) ∈ T} := by
  let := D.adelicTopology
  have := D.adelic_isTopologicalGroup hOpen
  exact dense_setOf_mem_of_map_mul (fun e (i : S) => D.placeCoordinate i e) (D.finsetEmbedding S)
    (D.continuous_finsetEmbedding hOpen S)
    (Pi.map fun (i : S) => projection (D.localCocycle i))
    (IsOpenMap.piMap (fun i => hπ i i.2)
      (.of_forall fun i => NormalizedTwoCocycle.Extension.projection_surjective _))
    (fun e x => by
      funext i
      simp only [Pi.mul_apply, map_mul, placeCoordinate_finsetEmbedding, Pi.map_apply]) hT

end RestrictedProductCocycleData

open KTheory (placeCompletion)
open NumberField IsDedekindDomain Langlands.Global

universe u

section NumberField

variable {K : Type u} [Field K] [NumberField K]

local notation "V" => KTheory.NumberFieldPlace K
local notation "E" => placeCompletion K

/-- The absolute value of a number field at a place: `adicAbv` at a finite place, the absolute
value of the infinite place at an infinite place. -/
def kpPlaceAbv : V → AbsoluteValue K ℝ
  | .inl p => NumberField.HeightOneSpectrum.adicAbv K p
  | .inr w => w.1

/-- The absolute value of every place is nontrivial. -/
theorem kpPlaceAbv_isNontrivial : ∀ v : V, (kpPlaceAbv v).IsNontrivial
  | .inl p => AdelicFunctoriality.finiteAdicAbv_isNontrivial p
  | .inr w => w.isNontrivial

/-- Distinct places have inequivalent absolute values. -/
theorem eq_of_kpPlaceAbv_isEquiv {v w : V} (h : (kpPlaceAbv v).IsEquiv (kpPlaceAbv w)) :
    v = w := by
  rcases v with p | v <;> rcases w with q | w
  · exact congrArg Sum.inl ((AdelicFunctoriality.finiteAdicAbv_isEquiv_iff p q).mp h)
  · exact absurd h (AdelicFunctoriality.finiteAdicAbv_not_isEquiv_infinitePlace p w)
  · exact absurd h.symm (AdelicFunctoriality.finiteAdicAbv_not_isEquiv_infinitePlace q v)
  · exact congrArg Sum.inr (InfinitePlace.eq_iff_isEquiv.mpr h)

/-- The completion at a place receives a continuous map with dense range from `K` with the
absolute value of the place, extending the inclusion of `K`. -/
theorem kpPlace_exists_denseRange_coe : ∀ v : V, ∃ f : WithAbs (kpPlaceAbv v) → E v,
    Continuous f ∧ DenseRange f ∧ ∀ x : K, f ((WithAbs.equiv _).symm x) = algebraMap K (E v) x
  | .inl p => ⟨((↑) : WithAbs (NumberField.HeightOneSpectrum.adicAbv K p) →
      (NumberField.HeightOneSpectrum.adicAbv K p).Completion),
      UniformSpace.Completion.continuous_coe _, UniformSpace.Completion.denseRange_coe,
      fun _ => rfl⟩
  | .inr w => ⟨((↑) : WithAbs w.1 → w.Completion), InfinitePlace.Completion.continuous_coe w,
      InfinitePlace.Completion.denseRange_coe w, fun _ => rfl⟩

/-- Weak approximation: a number field is dense in the product of its completions at finitely
many places. -/
theorem kpNumberField_denseRange_algebraMap_pi (S : Finset V) :
    DenseRange (fun x : K => fun v : S => algebraMap K (E v) x) := by
  choose f hfc hfd hfa using fun v : S => kpPlace_exists_denseRange_coe (K := K) v.1
  have h := AbsoluteValue.denseRange_algebraMap_pi (v := fun v : S => kpPlaceAbv (K := K) v.1)
    (fun v => kpPlaceAbv_isNontrivial v.1)
    (fun v w hne h => hne (Subtype.ext (eq_of_kpPlaceAbv_isEquiv h)))
  have h2 := (DenseRange.piMap hfd).comp h (continuous_pi fun v => (hfc v).comp (continuous_apply v))
  convert h2 using 1
  funext x v
  exact (hfa v x).symm

/-- Weak approximation for `GL_r`: the rational invertible matrices are dense in the product of
the invertible matrices over the completions at finitely many places. -/
theorem kpNumberField_denseRange_generalLinear_map_pi (r : ℕ) (S : Finset V) :
    DenseRange (fun g : GeneralLinear r K =>
      fun v : S => Matrix.GeneralLinearGroup.map (algebraMap K (E v)) g) :=
  Global.denseRange_generalLinear_of_denseDiagonal (fun v : S => E v)
    (kpNumberField_denseRange_algebraMap_pi S) r

section Adelic

attribute [local instance] trivialCoefficientAction

variable {n : ℕ} [NeZero n] {r : ℕ} {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]

/-- Let `σ` send each rational point `γ` to an element of the adelic cover over `γ`, and let `S` be
a finite set of places at which the projections of the local covers are open. The elements `e` of
the adelic cover such that `σ γ * e` has trivial base coordinate at every place of `S` for some
rational `γ` form a dense set. -/
theorem kpNumberField_dense_setOf_exists_forall_placeCoordinate_rational_mul_eq_one
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (S : Finset V) (hπ : ∀ v ∈ S, IsOpenMap (projection (D.localCocycle v)))
    (σ : RationalGL K r → D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ) :
    @Dense D.cocycle.Extension D.adelicTopology
      {e | ∃ γ, ∀ v ∈ S, D.placeCoordinate v (σ γ * e) = 1} := by
  classical
  let := D.adelicTopology
  refine Dense.mono ?_ (D.dense_setOf_forall_placeCoordinate_mem hOpen S hπ
    (kpNumberField_denseRange_generalLinear_map_pi r S))
  rintro e ⟨δ, hδ⟩
  refine ⟨δ⁻¹, fun v hv => ?_⟩
  have hδv : Matrix.GeneralLinearGroup.map (algebraMap K (E v)) δ = D.placeCoordinate v e :=
    congrFun hδ ⟨v, hv⟩
  rw [map_mul, placeCoordinate_eq_of_kpNumberFieldAdelicProjection_eq_rational D (hσ δ⁻¹) v,
    ← hδv, ← map_mul, inv_mul_cancel, map_one]

/-- Let `σ` send each rational point to an element of the adelic cover over it, and let `S` be a
finite set of places at which the projections of the local covers are open. A continuous function
on the adelic cover that is left invariant under `σ` and vanishes on the elements with trivial base
coordinate at every place of `S` vanishes identically. -/
theorem kpNumberField_eq_zero_of_forall_placeCoordinate_eq_one_of_finset
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (S : Finset V) (hπ : ∀ v ∈ S, IsOpenMap (projection (D.localCocycle v)))
    (σ : RationalGL K r → D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    {φ : D.cocycle.Extension → ℂ} (hφc : @Continuous _ _ D.adelicTopology _ φ)
    (hφ : ∀ γ e, φ (σ γ * e) = φ e)
    (h1 : ∀ y, (∀ v ∈ S, D.placeCoordinate v y = 1) → φ y = 0) :
    φ = 0 := by
  let := D.adelicTopology
  refine Continuous.ext_on
    (kpNumberField_dense_setOf_exists_forall_placeCoordinate_rational_mul_eq_one D hOpen S hπ σ hσ)
    hφc continuous_const ?_
  rintro e ⟨γ, hγ⟩
  change φ e = 0
  rw [← hφ γ e]
  exact h1 _ hγ

end Adelic

section Mirabolic

attribute [local instance] trivialCoefficientAction

variable {n : ℕ} [NeZero n] {r : ℕ} {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (r + 1)) A)

/-- The elements of the adelic cover whose base coordinate at every place of the finite set `S`
lies in the mirabolic subgroup of `GL_{r+1}(K_v)`. -/
def kpPlacesMirabolicPreimage (S : Finset V) : Subgroup D.cocycle.Extension :=
  ⨅ v ∈ S, kpPlaceMirabolicPreimage D v

omit [NeZero n] in
/-- Membership in `kpPlacesMirabolicPreimage D S` is membership in the mirabolic preimage at every
place of `S`. -/
theorem mem_kpPlacesMirabolicPreimage {S : Finset V} {e : D.cocycle.Extension} :
    e ∈ kpPlacesMirabolicPreimage D S ↔ ∀ v ∈ S, e ∈ kpPlaceMirabolicPreimage D v := by
  simp only [kpPlacesMirabolicPreimage, Subgroup.mem_iInf]

omit [NeZero n] in
/-- `kpPlacesMirabolicPreimage D S` lies in the mirabolic preimage at each place of `S`. -/
theorem kpPlacesMirabolicPreimage_le {S : Finset V} {v : V} (hv : v ∈ S) :
    kpPlacesMirabolicPreimage D S ≤ kpPlaceMirabolicPreimage D v :=
  fun _ he => (mem_kpPlacesMirabolicPreimage D).mp he v hv

omit [NeZero n] in
/-- The elements with trivial base coordinate at every place of `S` lie in
`kpPlacesMirabolicPreimage D S`. -/
theorem mem_kpPlacesMirabolicPreimage_of_forall_placeCoordinate_eq_one {S : Finset V}
    {e : D.cocycle.Extension} (he : ∀ v ∈ S, D.placeCoordinate v e = 1) :
    e ∈ kpPlacesMirabolicPreimage D S :=
  (mem_kpPlacesMirabolicPreimage D).mpr fun v hv =>
    mem_kpPlaceMirabolicPreimage_of_placeCoordinate_eq_one D (he v hv)

/-- `kpPlacesMirabolicPreimage D S` contains every element over an adelic upper unitriangular
matrix. -/
theorem mem_kpPlacesMirabolicPreimage_of_mem_upperUnipotent (S : Finset V)
    {e : D.cocycle.Extension}
    (he : kpNumberFieldAdelicProjection D e ∈ GeneralLinear.upperUnipotent (r + 1) (Adeles K)) :
    e ∈ kpPlacesMirabolicPreimage D S :=
  (mem_kpPlacesMirabolicPreimage D).mpr fun v _ =>
    mem_kpPlaceMirabolicPreimage_of_mem_upperUnipotent D v he

/-- `kpPlacesMirabolicPreimage D S` contains every element over a rational matrix whose last row
is that of the identity. -/
theorem mem_kpPlacesMirabolicPreimage_of_isMir (S : Finset V) {e : D.cocycle.Extension}
    {γ : RationalGL K (r + 1)}
    (he : kpNumberFieldAdelicProjection D e = AdelicGL.rational K (r + 1) γ)
    (hγ : Automorphic.CuspidalWhittaker.IsMir r γ.val) :
    e ∈ kpPlacesMirabolicPreimage D S :=
  (mem_kpPlacesMirabolicPreimage D).mpr fun v _ =>
    mem_kpPlaceMirabolicPreimage_of_isMir D v he hγ

end Mirabolic

end NumberField

end Langlands.KazhdanPatterson
