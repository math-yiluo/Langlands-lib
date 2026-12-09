import Langlands.Covering.KazhdanPatterson.KPPlaceSplitSections
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesInterpolation
import Langlands.Covering.KazhdanPatterson.KPScalarIntertwiner
import Langlands.Covering.KazhdanPatterson.KPAbsoluteTorusCharacter
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLocalFactorizationStatement
import Langlands.Covering.KazhdanPatterson.KPFactorizableTorusMaximalAbelianProof
import Langlands.Covering.KazhdanPatterson.KPPlaceSetTorusCosets

/-!
# Intertwining maps from a local principal series built at one place

Let `D` be restricted-product cocycle data, `j_i` the inclusion of the local cover at `i` in the
adelic cover, and `Φ` an isomorphism from that local cover onto the cover of `GL_r(F)` of a
genuine principal series `V(P)` (`KPPrincipalSeriesCharacter`). This module builds, from a function
`F₀` on the adelic cover, linear maps `V(P) → (cover → ℂ)` intertwining `V(P)` with right
translation through `j_i ∘ Φ⁻¹`, and shows that `F₀` is a finite sum of their values.

* Rank-free forms of the scalar-value lemmas: `kpBorelRadical`, `kpBorelHalfModulus`,
  `KPPrincipalSeriesCharacter.scalarValue_mul_of_rank`, `scalarValue_radical_mul`,
  `exists_scalarValue_eq_of_rank`.
* `RestrictedProductCocycleData.exists_finset_eq_sum_placeSection`: if `F₀` is left invariant under
  `j_i ∘ Φ⁻¹` of the lifted unipotent radical, transforms under the inducing subgroup like the
  scalar values of `V(P)`, and is right invariant under `j_i ∘ Φ⁻¹` of an open subgroup, then
  `F₀ = ∑ placeSection i F₀ (Φ⁻¹ x) (S_{f x} ∘ Φ)` over finitely many `x`, by the finite
  interpolation of `K`-fixed vectors (`exists_scalarValue_interpolation`).
* `RestrictedProductCocycleData.placeIntertwiner`: the linear map
  `f ↦ placeSection i F₀ (Φ⁻¹ x₀) (S_f ∘ Φ)`. By `placeIntertwiner_representation` it is
  equivariant when `F₀` and `S_f ∘ Φ` are centrally compatible for every `f`
  (`IsCentrallyCompatible`), which `isCentrallyCompatible_scalarValue` provides when `F₀` has
  the same left covariance under `j_i ∘ Φ⁻¹` of the inducing subgroup as the scalar values of
  `V(P)` and `Φ` carries the centre of the local cover into the inducing subgroup.
* For the Kazhdan–Patterson levels of a number field and a finite place `v`:
  `placeIntertwiner_mem_borelInducedFunctions` shows that these maps take values in the induced
  space `borelInducedFunctions p U H̃_{*,𝔸} ω'` of a family `H` of local subgroups and a character
  `ω'` of their restricted product, and `exists_sum_rightTranslationIntertwiners` expands every
  function of that space.
* `starPrincipalSeriesCharacter`: the inducing data at `v` attached to a family `H` of local
  maximal commutative subgroups (`IsKPLocalMaximalAbelianFamily`) and a continuous character `ω'`
  of its restricted product: the inducing subgroup is `Φ(H v)` and the character is
  `a ↦ ω'(j_v(Φ⁻¹ a))`.
-/
noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Function Filter _root_.Topology
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection inl)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u

section GeneralRank

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The lifted unipotent radical of the covered Borel subgroup of the cover of `GL_r(F)`. -/
def kpBorelRadical : Subgroup σ.Extension :=
  @ClosedSemidirect.Triple.U σ.Extension _ D.topology
    (kpParabolicTriple σ D hn (BlockShape.singletons r))

/-- The half modulus `δ^{1/2}` of the covered Borel subgroup on the covered torus. -/
def kpBorelHalfModulus : leviPreimage (BlockShape.singletons r) σ →* ℂˣ := by
  letI := D.topology
  letI := D.isTopologicalGroup
  letI : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  letI := D.locallyCompactSpace
  exact (kpParabolicTriple σ D hn (BlockShape.singletons r)).halfModulus

namespace KPPrincipalSeriesCharacter

variable {D} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (P : KPPrincipalSeriesCharacter σ D ε)

/-- Scalar values are covariant under the inducing subgroup (any rank). -/
theorem scalarValue_mul_of_rank (f : letI := D.topology; (P.principalSeries hn).obj)
    (a : P.subgroup) (y : σ.Extension) :
    P.scalarValue hn f (((a : leviPreimage (BlockShape.singletons r) σ) : σ.Extension) * y) =
      (kpBorelHalfModulus D hn a : ℂ) * (P.character a : ℂ) * P.scalarValue hn f y := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  exact inducedScalar_mul (kpParabolicTriple σ D hn (BlockShape.singletons r))
    P.subgroup P.character f a y

/-- Scalar values are left invariant under the lifted unipotent radical (any rank). -/
theorem scalarValue_radical_mul (f : letI := D.topology; (P.principalSeries hn).obj)
    {u : σ.Extension} (hu : u ∈ kpBorelRadical D hn) (y : σ.Extension) :
    P.scalarValue hn f (u * y) = P.scalarValue hn f y := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  exact inducedScalar_unipotent_mul (kpParabolicTriple σ D hn (BlockShape.singletons r))
    P.subgroup P.character f ⟨u, hu⟩ y

/-- A function on the cover, left invariant under the lifted unipotent radical, covariant under the
inducing subgroup like a scalar value and right invariant under an open subgroup, is the scalar
value function of a vector of the principal series (any rank). -/
theorem exists_scalarValue_eq_of_rank (S : σ.Extension → ℂ)
    (hU : ∀ u ∈ kpBorelRadical D hn, ∀ y, S (u * y) = S y)
    (hΩ : ∀ (a : P.subgroup) (y : σ.Extension),
      S (((a : leviPreimage (BlockShape.singletons r) σ) : σ.Extension) * y) =
        (kpBorelHalfModulus D hn a : ℂ) * (P.character a : ℂ) * S y)
    (K : letI := D.topology; OpenSubgroup σ.Extension)
    (hK : ∀ (k : K) (y : σ.Extension), S (y * k) = S y) :
    ∃ f : (letI := D.topology; (P.principalSeries hn).obj), P.scalarValue hn f = S := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  have h := exists_inducedScalar_eq (kpParabolicTriple σ D hn (BlockShape.singletons r))
    P.subgroup P.character (kpParabolicTriple σ D hn _).isOpen_ker_halfModulus S
    (fun u y => hU u.val u.property y) hΩ K hK
  dsimp only at h
  obtain ⟨f, hf⟩ := h
  exact ⟨f, funext hf⟩

end KPPrincipalSeriesCharacter

end GeneralRank

section Algebra

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {Dσ : LocalSplitData (projection σ)} {εσ : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0) (P : KPPrincipalSeriesCharacter σ Dσ εσ)
  {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)] {L : ∀ i, Subgroup (G i)}
  {A : Type*} [CommGroup A] (D : RestrictedProductCocycleData L A) (i : ι)
  (Φ : (D.localCocycle i).Extension ≃* σ.Extension)

namespace RestrictedProductCocycleData

/-- The value of a function on the adelic cover at `y * j_i(Φ⁻¹ k)`, as a function of `k`. -/
def localSlice (F₀ : D.cocycle.Extension → ℂ) (y : D.cocycle.Extension) : σ.Extension → ℂ :=
  fun k => F₀ (y * D.localEmbedding i (Φ.symm k))

variable {D i Φ}

/-- **Finite expansion at one place.** Let `F₀` be a function on the adelic cover that is left
invariant under `j_i ∘ Φ⁻¹` of the lifted unipotent radical, left covariant under `j_i ∘ Φ⁻¹` of
the inducing subgroup of `P` like the scalar values of the principal series of `P`, and right
invariant under `j_i ∘ Φ⁻¹` of an open subgroup. Then `F₀` is a finite sum of the functions
`placeSection i F₀ (Φ⁻¹ x) (S_{f x} ∘ Φ)`, with `S_f` the scalar value function of
`f ∈ V(P)`. -/
theorem exists_finset_eq_sum_placeSection (F₀ : D.cocycle.Extension → ℂ)
    (hU : ∀ u ∈ kpBorelRadical Dσ hn, ∀ e,
      F₀ (D.localEmbedding i (Φ.symm u) * e) = F₀ e)
    (hΩ : ∀ (a : P.subgroup) (e : D.cocycle.Extension),
      F₀ (D.localEmbedding i (Φ.symm ((a : leviPreimage (BlockShape.singletons r) σ) :
          σ.Extension)) * e) =
        (kpBorelHalfModulus Dσ hn a : ℂ) * (P.character a : ℂ) * F₀ e)
    (K' : letI := Dσ.topology; OpenSubgroup σ.Extension)
    (hK : ∀ k ∈ K', ∀ e, F₀ (e * D.localEmbedding i (Φ.symm k)) = F₀ e) :
    ∃ (X : Finset σ.Extension) (f : σ.Extension → (letI := Dσ.topology; (P.principalSeries hn).obj)),
      ∀ g, F₀ g = ∑ x ∈ X,
        D.placeSection i F₀ (Φ.symm x) (fun k => P.scalarValue hn (f x) (Φ k)) g := by
  let : TopologicalSpace σ.Extension := Dσ.topology
  obtain ⟨X, f, hf⟩ := P.exists_scalarValue_interpolation hn K'
  refine ⟨X, f, fun g => ?_⟩
  set y := D.splitCommutant i g
  set k := D.splitLocal i g
  have hy : y ∈ D.localCommutant i := D.splitCommutant_mem i g
  have hcomm (x : (D.localCocycle i).Extension) : D.localEmbedding i x * y = y * D.localEmbedding i x :=
    D.mem_localCommutant.mp hy x
  let φ := D.localSlice i Φ F₀ y
  have hU' : ∀ u ∈ kpBorelRadical Dσ hn, ∀ y', φ (u * y') = φ y' := by
    intro u hu y'
    change F₀ (y * D.localEmbedding i (Φ.symm (u * y'))) = F₀ (y * D.localEmbedding i (Φ.symm y'))
    rw [map_mul, map_mul, ← mul_assoc, ← hcomm, mul_assoc, hU u hu]
  have hΩ' : ∀ (a : P.subgroup) (y' : σ.Extension),
      φ (((a : leviPreimage (BlockShape.singletons r) σ) : σ.Extension) * y') =
        (kpBorelHalfModulus Dσ hn a : ℂ) * (P.character a : ℂ) * φ y' := by
    intro a y'
    change F₀ (y * D.localEmbedding i (Φ.symm (_ * y'))) = _ * _ * F₀ (y * D.localEmbedding i (Φ.symm y'))
    rw [map_mul, map_mul, ← mul_assoc, ← hcomm, mul_assoc, hΩ a]
  have hK' : ∀ (k' : K') (y' : σ.Extension), φ (y' * k') = φ y' := by
    intro k' y'
    change F₀ (y * D.localEmbedding i (Φ.symm (y' * k'))) = F₀ (y * D.localEmbedding i (Φ.symm y'))
    rw [map_mul, map_mul, ← mul_assoc, hK k' k'.2]
  obtain ⟨fy, hfy⟩ := P.exists_scalarValue_eq_of_rank hn φ hU' hΩ' K' hK'
  have hfix : ∀ k' : K', (P.principalSeries hn).obj.representation k' fy = fy := by
    intro k'
    apply P.scalarValue_injective hn
    funext x
    rw [P.scalarValue_action hn, hfy]
    exact hK' k' x
  have hsum := hf fy hfix
  have hg : F₀ g = φ (Φ k) := by
    change F₀ g = F₀ (y * D.localEmbedding i (Φ.symm (Φ k)))
    rw [MulEquiv.symm_apply_apply, D.splitCommutant_mul_splitLocal]
  rw [hg, ← hfy, hsum, P.scalarValue_sum hn]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← P.scalarValueLinear_apply hn, map_smul, P.scalarValueLinear_apply, hfy]
  rfl

/-- The scalar value function `S_f ∘ Φ` and a function `F₀` with the left covariance of the
scalar values under `j_i ∘ Φ⁻¹` of the inducing subgroup are centrally compatible when `Φ`
carries the centre of the local cover into the inducing subgroup. -/
theorem isCentrallyCompatible_scalarValue (F₀ : D.cocycle.Extension → ℂ)
    (hΩ : ∀ (a : P.subgroup) (e : D.cocycle.Extension),
      F₀ (D.localEmbedding i (Φ.symm ((a : leviPreimage (BlockShape.singletons r) σ) :
          σ.Extension)) * e) =
        (kpBorelHalfModulus Dσ hn a : ℂ) * (P.character a : ℂ) * F₀ e)
    (hcent : ∀ z ∈ Subgroup.center (D.localCocycle i).Extension, ∃ a : P.subgroup,
      ((a : leviPreimage (BlockShape.singletons r) σ) : σ.Extension) = Φ z)
    (f : letI := Dσ.topology; (P.principalSeries hn).obj) :
    D.IsCentrallyCompatible i F₀ (fun k => P.scalarValue hn f (Φ k)) := by
  intro z hz e k
  obtain ⟨a, ha⟩ := hcent z hz
  have hcz : e * D.localEmbedding i z = D.localEmbedding i z * e := by
    conv_lhs => rw [← D.splitCommutant_mul_splitLocal i e]
    conv_rhs => rw [← D.splitCommutant_mul_splitLocal i e]
    rw [mul_assoc, ← map_mul, Subgroup.mem_center_iff.mp hz, map_mul, ← mul_assoc,
      ← D.mem_localCommutant.mp (D.splitCommutant_mem i e) z, mul_assoc]
  have h1 : F₀ (e * D.localEmbedding i z) =
      (kpBorelHalfModulus Dσ hn a : ℂ) * (P.character a : ℂ) * F₀ e := by
    rw [hcz, ← hΩ a e, ha, MulEquiv.symm_apply_apply]
  have h2 : P.scalarValue hn f (Φ (z * k)) =
      (kpBorelHalfModulus Dσ hn a : ℂ) * (P.character a : ℂ) *
        P.scalarValue hn f (Φ k) := by
    rw [map_mul, ← ha, P.scalarValue_mul_of_rank hn]
  change F₀ (e * D.localEmbedding i z) * P.scalarValue hn f (Φ k) =
    F₀ e * P.scalarValue hn f (Φ (z * k))
  rw [h1, h2]
  ring

variable (D i Φ)

/-- The linear map `f ↦ placeSection i F₀ (Φ⁻¹ x₀) (S_f ∘ Φ)` from the principal series of `P`
to functions on the adelic cover. -/
def placeIntertwiner (F₀ : D.cocycle.Extension → ℂ) (x₀ : σ.Extension) :
    (letI := Dσ.topology; (P.principalSeries hn).obj) →ₗ[ℂ] (D.cocycle.Extension → ℂ) where
  toFun f := D.placeSection i F₀ (Φ.symm x₀) (fun k => P.scalarValue hn f (Φ k))
  map_add' f f' := by
    rw [← D.placeSection_add]
    rfl
  map_smul' c f := by
    rw [RingHom.id_apply, ← D.placeSection_smul]
    rfl

variable {D i Φ}

theorem placeIntertwiner_apply (F₀ : D.cocycle.Extension → ℂ) (x₀ : σ.Extension)
    (f : letI := Dσ.topology; (P.principalSeries hn).obj) :
    placeIntertwiner hn P D i Φ F₀ x₀ f =
      D.placeSection i F₀ (Φ.symm x₀) (fun k => P.scalarValue hn f (Φ k)) :=
  rfl

/-- When `F₀` and `S_f ∘ Φ` are centrally compatible for every `f`, `placeIntertwiner`
intertwines the principal series of `P` with right translation through `j_i ∘ Φ⁻¹`. -/
theorem placeIntertwiner_representation (F₀ : D.cocycle.Extension → ℂ)
    (hFS : ∀ f : (letI := Dσ.topology; (P.principalSeries hn).obj),
      D.IsCentrallyCompatible i F₀ (fun k => P.scalarValue hn f (Φ k)))
    (x₀ : σ.Extension) (h : σ.Extension) (f : letI := Dσ.topology; (P.principalSeries hn).obj) :
    letI := Dσ.topology
    placeIntertwiner hn P D i Φ F₀ x₀ ((P.principalSeries hn).obj.representation h f) =
      Whittaker.rightTranslation ℂ D.cocycle.Extension
        ((D.localEmbedding i).comp Φ.symm.toMonoidHom h) (placeIntertwiner hn P D i Φ F₀ x₀ f) := by
  let : TopologicalSpace σ.Extension := Dσ.topology
  funext g
  change D.placeSection i F₀ (Φ.symm x₀)
      (fun k => P.scalarValue hn ((P.principalSeries hn).obj.representation h f) (Φ k)) g =
    D.placeSection i F₀ (Φ.symm x₀) (fun k => P.scalarValue hn f (Φ k))
      (g * D.localEmbedding i (Φ.symm h))
  rw [D.placeSection_mul_localEmbedding (hFS f)]
  congr 1
  funext k
  rw [P.scalarValue_action hn, map_mul, MulEquiv.apply_symm_apply]

end RestrictedProductCocycleData

end Algebra

section NumberField

open Langlands.Global Langlands.Covering.GenuineAutomorphic NumberField IsDedekindDomain
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

/-- The local matrix at a place of the image of an element of the adelic cover is its coordinate
at that place. -/
theorem kpAdelicGLEval_kpNumberFieldAdelicProjection (w : KTheory.NumberFieldPlace K)
    (e : D.cocycle.Extension) :
    kpAdelicGLEval r w (kpNumberFieldAdelicProjection D e) = e.right w := by
  rw [kpNumberFieldAdelicProjection_apply, kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph]

/-- An archimedean adelic matrix has trivial component at every finite place. -/
theorem kpAdelicGLEval_inl_ofInfinite (v : HeightOneSpectrum (𝓞 K)) (x : InfiniteAdelicGL K r) :
    kpAdelicGLEval r (.inl v) (AdelicGL.ofInfinite K r x) = 1 := by
  apply Units.ext
  ext a b
  rw [kpAdelicGLEval_apply_val]
  have hfin : AdelicGL.finite K r (AdelicGL.ofInfinite K r x) = 1 := by
    change AdelicGL.finite K r (AdelicGL.pair K r x 1) = 1
    exact AdelicGL.finite_pair K r x 1
  have h : ((AdelicGL.ofInfinite K r x) a b).2 = (1 : Matrix (Fin r) (Fin r) (FiniteAdeleRing (𝓞 K) K)) a b := by
    rw [← AdelicGL.finite_apply, hfin]
    rfl
  change (finitePlaceCompletionRingEquiv v).symm (((AdelicGL.ofInfinite K r x) a b).2 v) = _
  rw [h, Units.val_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · exact map_one _
  · exact map_zero _

/-- An element of the adelic cover over an archimedean adelic matrix commutes with the image of
the local cover at every finite place. -/
theorem mem_localCommutant_of_eq_ofInfinite (v : HeightOneSpectrum (𝓞 K)) {w : D.cocycle.Extension}
    {x : InfiniteAdelicGL K r} (h : kpNumberFieldAdelicProjection D w = AdelicGL.ofInfinite K r x) :
    w ∈ D.localCommutant (.inl v) := by
  apply D.mem_localCommutant_of_right_eq_one
  rw [← kpAdelicGLEval_kpNumberFieldAdelicProjection, h, kpAdelicGLEval_inl_ofInfinite]

end NumberField

section Membership

open Langlands.Global Langlands.Covering.GenuineAutomorphic NumberField IsDedekindDomain
open scoped Classical

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {Dσ : LocalSplitData (projection σ)} {εσ : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0) (P : KPPrincipalSeriesCharacter σ Dσ εσ)
  {K : Type*} [Field K] [NumberField K] {A : Type*} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hA : ∀ a : A, a ^ n = 1)
  {v : HeightOneSpectrum (𝓞 K)} {Φ : (D.localCocycle (.inl v)).Extension ≃* σ.Extension}

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology

variable {s : RationalGL K r →* D.cocycle.Extension}
  (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) s)
  {H : ∀ w, Subgroup (D.localCocycle w).Extension}
  (hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
  (ω' : kpAdelicLocalProduct D H →* ℂˣ)

namespace RestrictedProductCocycleData

include hOpen hA in
/-- **The local intertwining maps take values in `𝓕_*(ω')`.** Let `H̃_{*,𝔸}` be the restricted
product of a family `H` of local subgroups and `ω'` a character of it, and suppose that `H v`
contains the centre of the local cover of `D` at the finite place `v` (`hcent`). Let the
continuous isomorphism `Φ` identify that local cover with the cover of the inducing data `P`,
carrying `H v` onto the inducing subgroup of `P` (`hH`, `hHP`) and the lifted unipotent group of
the local factor of `D` at `v` into the unipotent radical of the covered Borel subgroup for `P`
(`hU₂`), with `δ^{1/2} · ω_P = (ω' · δ_B^{1/2}) ∘ j_v ∘ Φ⁻¹` on the inducing subgroup (`hchar`).
Then for every `F₀` in `borelInducedFunctions p U H̃_{*,𝔸} ω'` the functions
`placeIntertwiner hn P D (.inl v) Φ F₀ x₀ f` lie in that space too. -/
theorem placeIntertwiner_mem_borelInducedFunctions
    (hΦ : @Continuous _ _ _ Dσ.topology Φ)
    (hU₂ : ∀ y ∈ kpLocalLiftedUnipotent D hA (.inl v), Φ y ∈ kpBorelRadical Dσ hn)
    (hH : ∀ z ∈ H (.inl v), ∃ a : P.subgroup,
      ((a : leviPreimage (BlockShape.singletons r) σ) : σ.Extension) = Φ z)
    (hHP : ∀ a : P.subgroup,
      Φ.symm ((a : leviPreimage (BlockShape.singletons r) σ) : σ.Extension) ∈ H (.inl v))
    (hchar : ∀ a : P.subgroup,
      (kpBorelHalfModulus Dσ hn a : ℂ) * (P.character a : ℂ) =
        (ω' ⟨_, localEmbedding_mem_kpAdelicLocalProduct D H _ (hHP a)⟩ : ℂ) *
          (borelHalfModulus (kpNumberFieldAdelicProjection D)
            ⟨_, hB (localEmbedding_mem_kpAdelicLocalProduct D H _ (hHP a))⟩ : ℂ))
    (hcent : ∀ z ∈ Subgroup.center (D.localCocycle (.inl v)).Extension, z ∈ H (.inl v))
    {F₀ : D.cocycle.Extension → ℂ}
    (hF₀ : F₀ ∈ borelInducedFunctions (kpNumberFieldAdelicProjection D) U
      (kpAdelicLocalProduct D H) hB ω')
    (x₀ : σ.Extension) (f : letI := Dσ.topology; (P.principalSeries hn).obj) :
    placeIntertwiner hn P D (.inl v) Φ F₀ x₀ f ∈ borelInducedFunctions
      (kpNumberFieldAdelicProjection D) U (kpAdelicLocalProduct D H) hB ω' := by
  let : TopologicalSpace σ.Extension := Dσ.topology
  let : IsTopologicalGroup D.cocycle.Extension := D.adelic_isTopologicalGroup hOpen
  obtain ⟨hFc, hFs, hFl, hFm, hFu⟩ := hF₀
  have hΩ : ∀ (a : P.subgroup) (e : D.cocycle.Extension),
      F₀ (D.localEmbedding (.inl v) (Φ.symm ((a : leviPreimage (BlockShape.singletons r) σ) :
          σ.Extension)) * e) =
        (kpBorelHalfModulus Dσ hn a : ℂ) * (P.character a : ℂ) * F₀ e := by
    intro a e
    rw [hchar a]
    exact hFm ⟨_, localEmbedding_mem_kpAdelicLocalProduct D H _ (hHP a)⟩ e
  have hcent' : ∀ z ∈ Subgroup.center (D.localCocycle (.inl v)).Extension, ∃ a : P.subgroup,
      ((a : leviPreimage (BlockShape.singletons r) σ) : σ.Extension) = Φ z :=
    fun z hz => hH z (hcent z hz)
  have hFS := isCentrallyCompatible_scalarValue hn P F₀ hΩ hcent' f
  -- the local function is right invariant under an open subgroup
  obtain ⟨Kf, hKf⟩ := (P.isAdmissible_principalSeries hn).1 f
  have hfix : ∀ k ∈ Kf, (P.principalSeries hn).obj.representation k f = f :=
    fun k hk => (Representation.mem_invariants _ _).mp hKf ⟨k, hk⟩
  have hSK : ∀ (y : σ.Extension), ∀ k ∈ Kf, P.scalarValue hn f (y * k) = P.scalarValue hn f y := by
    intro y k hk
    rw [← P.scalarValue_action hn, hfix k hk]
  have hNK : (fun w => Φ w) ⁻¹' (Kf : Set σ.Extension) ∈ 𝓝 (1 : (D.localCocycle (.inl v)).Extension) :=
    hΦ.continuousAt.preimage_mem_nhds (by simpa only [map_one] using Kf.isOpen.mem_nhds Kf.one_mem)
  have hS : ∀ᶠ w in 𝓝 (1 : (D.localCocycle (.inl v)).Extension), ∀ k,
      P.scalarValue hn f (Φ (k * w)) = P.scalarValue hn f (Φ k) := by
    filter_upwards [hNK] with w hw k
    rw [map_mul]
    exact hSK _ _ hw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact D.continuous_placeSection hOpen hFS hFc fun k => hS.mono fun w hw => hw k
  · exact D.isArchimedeanSmooth_placeSection (kpNumberFieldAdelicProjection D) hFS
      (fun w x hx => mem_localCommutant_of_eq_ofInfinite D v hx) hFs
  · exact D.placeSection_eventually_mul_eq hOpen hFS
      ((AdelicGL.infinite K r).toMonoidHom.comp (kpNumberFieldAdelicProjection D))
      (fun k => infinite_kpNumberFieldAdelicProjection_localEmbedding D v k) hFl hS
  · -- the law under `H̃_{*,𝔸}`
    intro μ e
    obtain ⟨b, hb, hbμ⟩ := Subgroup.mem_map.mp μ.2
    set sb := RestrictedProduct.mulSingleMonoidHom D.liftedLevel (.inl v) (b (.inl v))
    have hsb : sb ∈ kpRestrictedLocalSubgroup D H := by
      intro w
      by_cases hw : w = .inl v
      · subst hw
        change RestrictedProduct.mulSingle D.liftedLevel _ (b _) _ ∈ _
        rw [RestrictedProduct.mulSingle_eq_same]
        exact hb _
      · change RestrictedProduct.mulSingle D.liftedLevel _ (b _) w ∈ _
        rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
        exact (H w).one_mem
    have hμ'H : D.coverMap (b * sb⁻¹) ∈ kpAdelicLocalProduct D H :=
      ⟨b * sb⁻¹, mul_mem hb (inv_mem hsb), rfl⟩
    have hμ'C := D.coverMap_mul_inv_mulSingle_mem_localCommutant b (.inl v)
    obtain ⟨a, ha⟩ := hH _ (hb (.inl v))
    have hsa : Φ.symm ((a : leviPreimage (BlockShape.singletons r) σ) : σ.Extension) =
        b (.inl v) := by
      rw [ha, MulEquiv.symm_apply_apply]
    have hsplit : (μ : D.cocycle.Extension) = D.coverMap (b * sb⁻¹) * D.localEmbedding (.inl v)
        (Φ.symm ((a : leviPreimage (BlockShape.singletons r) σ) : σ.Extension)) := by
      rw [hsa, ← hbμ]
      exact D.coverMap_eq_mul_localEmbedding b (.inl v)
    have hμeq : μ = ⟨_, hμ'H⟩ * ⟨_, localEmbedding_mem_kpAdelicLocalProduct D H _ (hHP a)⟩ :=
      Subtype.ext hsplit
    have hμB : (⟨μ, hB μ.2⟩ : borelPreimage (kpNumberFieldAdelicProjection D)) =
        ⟨_, hB hμ'H⟩ * ⟨_, hB (localEmbedding_mem_kpAdelicLocalProduct D H _ (hHP a))⟩ :=
      Subtype.ext hsplit
    change D.placeSection (.inl v) F₀ (Φ.symm x₀) (fun k => P.scalarValue hn f (Φ k)) (μ * e) =
      _ * _ * (F₀ (D.splitCommutant (.inl v) e * D.localEmbedding (.inl v) (Φ.symm x₀)) *
        P.scalarValue hn f (Φ (D.splitLocal (.inl v) e)))
    have hω : ((ω' μ : ℂˣ) : ℂ) = (ω' ⟨_, hμ'H⟩ : ℂ) *
        (ω' ⟨_, localEmbedding_mem_kpAdelicLocalProduct D H _ (hHP a)⟩ : ℂ) := by
      rw [← Units.val_mul, ← map_mul, ← hμeq]
    have hδ : ((borelHalfModulus (kpNumberFieldAdelicProjection D) ⟨μ, hB μ.2⟩ : ℂˣ) : ℂ) =
        (borelHalfModulus (kpNumberFieldAdelicProjection D) ⟨_, hB hμ'H⟩ : ℂ) *
          (borelHalfModulus (kpNumberFieldAdelicProjection D)
            ⟨_, hB (localEmbedding_mem_kpAdelicLocalProduct D H _ (hHP a))⟩ : ℂ) := by
      rw [← Units.val_mul, ← map_mul, ← hμB]
    rw [D.placeSection_mul_eq hFS hμ'C hsplit e, mul_assoc (D.coverMap (b * sb⁻¹)),
      hFm ⟨_, hμ'H⟩, map_mul Φ, MulEquiv.apply_symm_apply, P.scalarValue_mul_of_rank hn, hchar a]
    have key : ∀ (W₁ W₂ W₃ D₁ D₂ D₃ x y : ℂ), W₁ = W₂ * W₃ → D₁ = D₂ * D₃ →
        W₂ * D₂ * x * (W₃ * D₃ * y) = W₁ * D₁ * (x * y) := by
      intro W₁ W₂ W₃ D₁ D₂ D₃ x y h₁ h₂
      rw [h₁, h₂]
      ring
    exact key _ _ _ _ _ _ _ _ hω hδ
  · -- invariance under the lifted unipotent radicals
    intro a b h X e
    let C : Matrix (Fin a) (Fin b) (KTheory.placeCompletion K (.inl v)) :=
      X.toAdd.map (kpAdeleEval (.inl v))
    obtain ⟨qv, hqv⟩ : ∃ qv, qv = kpLocalUpperUnipotentLift D hA (.inl v)
        ⟨GeneralLinear.blockUnipotent h C, blockUnipotent_mem_upperUnipotent h C⟩ := ⟨_, rfl⟩
    have hqright : (U.lift h X).right (.inl v) = GeneralLinear.blockUnipotent h C := by
      rw [← kpAdelicGLEval_kpNumberFieldAdelicProjection]
      have hX := U.isUnipotentLift h X.toAdd
      rw [ofAdd_toAdd] at hX
      rw [hX]
      change Matrix.GeneralLinearGroup.map _ _ = _
      rw [GeneralLinear.map_blockUnipotent]
    have hqvright : qv.right = GeneralLinear.blockUnipotent h C := by
      rw [hqv]
      exact projection_kpLocalUpperUnipotentLift D hA (.inl v) _
    have hq'C : U.lift h X * (D.localEmbedding (.inl v) qv)⁻¹ ∈ D.localCommutant (.inl v) := by
      apply D.mem_localCommutant_of_right_eq_one
      rw [NormalizedTwoCocycle.Extension.mul_right, NormalizedTwoCocycle.Extension.inv_right,
        RestrictedProduct.mul_apply, RestrictedProduct.inv_apply, D.localEmbedding_right,
        RestrictedProduct.mulSingle_eq_same, hqright, hqvright, mul_inv_cancel]
    have hsplit : U.lift h X =
        U.lift h X * (D.localEmbedding (.inl v) qv)⁻¹ * D.localEmbedding (.inl v) qv :=
      (inv_mul_cancel_right _ _).symm
    have hqvU : qv ∈ kpLocalLiftedUnipotent D hA (.inl v) := by
      rw [hqv]
      exact ⟨_, rfl⟩
    have hY := D.placeSection_mul_eq (x₀ := Φ.symm x₀) hFS hq'C hsplit e
    change D.placeSection (.inl v) F₀ (Φ.symm x₀) (fun k => P.scalarValue hn f (Φ k))
        (U.lift h X * e) =
      F₀ (D.splitCommutant (.inl v) e * D.localEmbedding (.inl v) (Φ.symm x₀)) *
        P.scalarValue hn f (Φ (D.splitLocal (.inl v) e))
    have h1 : ∀ Y : D.cocycle.Extension,
        F₀ (U.lift h X * (D.localEmbedding (.inl v) qv)⁻¹ * Y) = F₀ Y := by
      intro Y
      have h2 := apply_localEmbedding_mul_of_mem_kpLocalLiftedUnipotent D hA U.lift
        U.isUnipotentLift hFu (.inl v) (inv_mem hqvU) Y
      rw [map_inv] at h2
      rw [mul_assoc, hFu h X]
      exact h2
    have h3 : P.scalarValue hn f (Φ (qv * D.splitLocal (.inl v) e)) =
        P.scalarValue hn f (Φ (D.splitLocal (.inl v) e)) := by
      rw [map_mul Φ]
      exact P.scalarValue_radical_mul hn f (hU₂ qv hqvU) _
    exact hY.trans (congrArg₂ (· * ·) ((congrArg F₀ (mul_assoc _ _ _)).trans (h1 _)) h3)

include hOpen hA in
/-- **`𝓕_*(ω')` is spanned by images of the local principal series.** Under the hypotheses of
`placeIntertwiner_mem_borelInducedFunctions`, with `Φ` a homeomorphism whose inverse carries the
unipotent radical of the covered Borel subgroup for `P` into the lifted unipotent group of the
local factor of `D` at `v` (`hU₁`), every function of
`borelInducedFunctions p U H̃_{*,𝔸} ω'` is a finite sum `∑ T_x (f_x)` of values of linear maps
`T_x` from the principal series of `P` into that space which intertwine it with right
translation through `j_v ∘ Φ⁻¹`. -/
theorem exists_sum_rightTranslationIntertwiners
    (hΦ : @Continuous _ _ _ Dσ.topology Φ) (hΦs : @Continuous _ _ Dσ.topology _ Φ.symm)
    (hU₁ : ∀ u ∈ kpBorelRadical Dσ hn, Φ.symm u ∈ kpLocalLiftedUnipotent D hA (.inl v))
    (hU₂ : ∀ y ∈ kpLocalLiftedUnipotent D hA (.inl v), Φ y ∈ kpBorelRadical Dσ hn)
    (hH : ∀ z ∈ H (.inl v), ∃ a : P.subgroup,
      ((a : leviPreimage (BlockShape.singletons r) σ) : σ.Extension) = Φ z)
    (hHP : ∀ a : P.subgroup,
      Φ.symm ((a : leviPreimage (BlockShape.singletons r) σ) : σ.Extension) ∈ H (.inl v))
    (hchar : ∀ a : P.subgroup,
      (kpBorelHalfModulus Dσ hn a : ℂ) * (P.character a : ℂ) =
        (ω' ⟨_, localEmbedding_mem_kpAdelicLocalProduct D H _ (hHP a)⟩ : ℂ) *
          (borelHalfModulus (kpNumberFieldAdelicProjection D)
            ⟨_, hB (localEmbedding_mem_kpAdelicLocalProduct D H _ (hHP a))⟩ : ℂ))
    (hcent : ∀ z ∈ Subgroup.center (D.localCocycle (.inl v)).Extension, z ∈ H (.inl v))
    {F₀ : D.cocycle.Extension → ℂ}
    (hF₀ : F₀ ∈ borelInducedFunctions (kpNumberFieldAdelicProjection D) U
      (kpAdelicLocalProduct D H) hB ω') :
    letI := Dσ.topology
    ∃ (X : Finset σ.Extension) (T : σ.Extension → ((P.principalSeries hn).obj →ₗ[ℂ]
        (D.cocycle.Extension → ℂ))) (f : σ.Extension → (P.principalSeries hn).obj),
      (∀ x, T x ∈ rightTranslationIntertwiners (P.principalSeries hn).obj.representation
        ((D.localEmbedding (.inl v)).comp Φ.symm.toMonoidHom)
        (borelInducedFunctions (kpNumberFieldAdelicProjection D) U (kpAdelicLocalProduct D H) hB
          ω')) ∧
      F₀ = ∑ x ∈ X, T x (f x) := by
  let : TopologicalSpace σ.Extension := Dσ.topology
  let : IsTopologicalGroup σ.Extension := Dσ.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := Dσ.nonarchimedeanGroup
  have hF₀' := hF₀
  obtain ⟨-, -, hFl, hFm, hFu⟩ := hF₀'
  have hΩ : ∀ (a : P.subgroup) (e : D.cocycle.Extension),
      F₀ (D.localEmbedding (.inl v) (Φ.symm ((a : leviPreimage (BlockShape.singletons r) σ) :
          σ.Extension)) * e) =
        (kpBorelHalfModulus Dσ hn a : ℂ) * (P.character a : ℂ) * F₀ e := by
    intro a e
    rw [hchar a]
    exact hFm ⟨_, localEmbedding_mem_kpAdelicLocalProduct D H _ (hHP a)⟩ e
  have hU : ∀ u ∈ kpBorelRadical Dσ hn, ∀ e,
      F₀ (D.localEmbedding (.inl v) (Φ.symm u) * e) = F₀ e := fun u hu e =>
    apply_localEmbedding_mul_of_mem_kpLocalLiftedUnipotent D hA U.lift U.isUnipotentLift hFu
      (.inl v) (hU₁ u hu) e
  have hψ : Continuous fun k : σ.Extension => D.localEmbedding (.inl v) (Φ.symm k) :=
    (D.continuous_localEmbedding hOpen (.inl v)).comp hΦs
  have hN : (fun k : σ.Extension => D.localEmbedding (.inl v) (Φ.symm k)) ⁻¹'
      {y | AdelicGL.infinite K r (kpNumberFieldAdelicProjection D y) = 1 →
        ∀ e, F₀ (e * y) = F₀ e} ∈ 𝓝 (1 : σ.Extension) :=
    hψ.continuousAt.preimage_mem_nhds (by simp only [map_one]; exact hFl)
  obtain ⟨K', hK'⟩ := NonarchimedeanGroup.is_nonarchimedean _ hN
  have hK : ∀ k ∈ K', ∀ e, F₀ (e * D.localEmbedding (.inl v) (Φ.symm k)) = F₀ e :=
    fun k hk e => hK' hk (infinite_kpNumberFieldAdelicProjection_localEmbedding D v _) e
  obtain ⟨X, f, hsum⟩ := exists_finset_eq_sum_placeSection hn P F₀ hU hΩ K' hK
  have heq : F₀ = ∑ x ∈ X, placeIntertwiner hn P D (.inl v) Φ F₀ x (f x) := by
    funext g
    rw [hsum g, Finset.sum_apply]
    rfl
  have hcent' : ∀ z ∈ Subgroup.center (D.localCocycle (.inl v)).Extension, ∃ a : P.subgroup,
      ((a : leviPreimage (BlockShape.singletons r) σ) : σ.Extension) = Φ z :=
    fun z hz => hH z (hcent z hz)
  refine ⟨X, placeIntertwiner hn P D (.inl v) Φ F₀, f, fun x => ⟨fun f' => ?_, fun h f' => ?_⟩, heq⟩
  · exact placeIntertwiner_mem_borelInducedFunctions hn P hOpen hA U hB ω' hΦ hU₂ hH hHP hchar
      hcent hF₀ x f'
  · exact placeIntertwiner_representation hn P F₀
      (isCentrallyCompatible_scalarValue hn P F₀ hΩ hcent') x h f'


include hOpen hA in
/-- **`𝓕_*(ω')` is spanned by images of the local principal series.** Under the hypotheses of
`placeIntertwiner_mem_borelInducedFunctions`, with `Φ` a homeomorphism whose inverse carries the
unipotent radical of the covered Borel subgroup for `P` into the lifted unipotent group of the
local factor of `D` at `v` (`hU₁`), every function of
`borelInducedFunctions p U H̃_{*,𝔸} ω'` lies in the span of the ranges of the linear maps from the
principal series of `P` into that space which intertwine it with right translation through
`j_v ∘ Φ⁻¹`. -/
theorem mem_iSup_range_rightTranslationIntertwiners
    (hΦ : @Continuous _ _ _ Dσ.topology Φ) (hΦs : @Continuous _ _ Dσ.topology _ Φ.symm)
    (hU₁ : ∀ u ∈ kpBorelRadical Dσ hn, Φ.symm u ∈ kpLocalLiftedUnipotent D hA (.inl v))
    (hU₂ : ∀ y ∈ kpLocalLiftedUnipotent D hA (.inl v), Φ y ∈ kpBorelRadical Dσ hn)
    (hH : ∀ z ∈ H (.inl v), ∃ a : P.subgroup,
      ((a : leviPreimage (BlockShape.singletons r) σ) : σ.Extension) = Φ z)
    (hHP : ∀ a : P.subgroup,
      Φ.symm ((a : leviPreimage (BlockShape.singletons r) σ) : σ.Extension) ∈ H (.inl v))
    (hchar : ∀ a : P.subgroup,
      (kpBorelHalfModulus Dσ hn a : ℂ) * (P.character a : ℂ) =
        (ω' ⟨_, localEmbedding_mem_kpAdelicLocalProduct D H _ (hHP a)⟩ : ℂ) *
          (borelHalfModulus (kpNumberFieldAdelicProjection D)
            ⟨_, hB (localEmbedding_mem_kpAdelicLocalProduct D H _ (hHP a))⟩ : ℂ))
    (hcent : ∀ z ∈ Subgroup.center (D.localCocycle (.inl v)).Extension, z ∈ H (.inl v))
    {F₀ : D.cocycle.Extension → ℂ}
    (hF₀ : F₀ ∈ borelInducedFunctions (kpNumberFieldAdelicProjection D) U
      (kpAdelicLocalProduct D H) hB ω') :
    letI := Dσ.topology
    F₀ ∈ ⨆ T ∈ rightTranslationIntertwiners (P.principalSeries hn).obj.representation
        ((D.localEmbedding (.inl v)).comp Φ.symm.toMonoidHom)
        (borelInducedFunctions (kpNumberFieldAdelicProjection D) U (kpAdelicLocalProduct D H) hB ω'),
      LinearMap.range T := by
  let : TopologicalSpace σ.Extension := Dσ.topology
  obtain ⟨X, T, f, hT, heq⟩ := exists_sum_rightTranslationIntertwiners hn P hOpen hA U hB ω' hΦ hΦs
    hU₁ hU₂ hH hHP hchar hcent hF₀
  rw [heq]
  exact Submodule.sum_mem _ fun x _ =>
    Submodule.mem_iSup_of_mem (T x) (Submodule.mem_iSup_of_mem (hT x) (LinearMap.mem_range_self _ _))

end RestrictedProductCocycleData

end Membership

section StarData

open Langlands.Global Langlands.Covering.GenuineAutomorphic NumberField IsDedekindDomain
open GroupTheory (IsMaximalCommutative isMaximalCommutative_iff_centralizer_eq)
open scoped Classical

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {Dσ : LocalSplitData (projection σ)} {εσ : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {K : Type*} [Field K] [NumberField K] {A : Type*} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {H : ∀ w, Subgroup (D.localCocycle w).Extension}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero n] in
/-- A central element of a local cover lies in every maximal commutative subgroup of the torus
preimage: its image is central in `GL_r`, hence scalar. -/
theorem center_le_of_isKPLocalMaximalAbelianFamily (hH : IsKPLocalMaximalAbelianFamily D H)
    (w : KTheory.NumberFieldPlace K) :
    Subgroup.center (D.localCocycle w).Extension ≤ H w := by
  intro z hz
  have hproj : projection (D.localCocycle w) z ∈
      Subgroup.center (GeneralLinear r (KTheory.placeCompletion K w)) := by
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨x, rfl⟩ := NormalizedTwoCocycle.Extension.projection_surjective (D.localCocycle w) g
    simpa only [map_mul] using congrArg (projection (D.localCocycle w)) (Subgroup.mem_center_iff.mp hz x)
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hproj
  obtain ⟨c, hc⟩ := hproj
  refine mem_of_commute_of_isKPLocalMaximalAbelianFamily D hH ?_
    (fun m' _ => Subgroup.mem_center_iff.mp hz m')
  refine ⟨fun _ => c, ?_⟩
  change _ = z.right
  rw [← NormalizedTwoCocycle.Extension.projection_apply, ← hc]
  apply Units.ext
  ext i j
  simp [GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply,
    Matrix.scalar_apply]

variable (H) (v : HeightOneSpectrum (𝓞 K)) (Φ : (D.localCocycle (.inl v)).Extension ≃* σ.Extension)

/-- The inducing subgroup at `v` attached to a family `H`: the elements of the torus preimage of
the cover of `σ` carried by `Φ⁻¹` into `H v`. -/
def starLocalSubgroup : Subgroup (leviPreimage (BlockShape.singletons r) σ) :=
  (H (.inl v)).comap (Φ.symm.toMonoidHom.comp (leviPreimage (BlockShape.singletons r) σ).subtype)

/-- The inducing character at `v` attached to a character `ω'` of the restricted product of `H`:
`a ↦ ω'(j_v(Φ⁻¹ a))`. -/
def starLocalCharacter (ω' : kpAdelicLocalProduct D H →* ℂˣ) : starLocalSubgroup H v Φ →* ℂˣ :=
  ω'.comp (((D.localEmbedding (.inl v)).comp (Φ.symm.toMonoidHom.comp
    ((leviPreimage (BlockShape.singletons r) σ).subtype.comp
      (starLocalSubgroup H v Φ).subtype))).codRestrict _
    fun a => localEmbedding_mem_kpAdelicLocalProduct D H _ a.2)

variable {H v Φ}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero n] in
theorem starLocalCharacter_apply (ω' : kpAdelicLocalProduct D H →* ℂˣ) (a : starLocalSubgroup H v Φ) :
    starLocalCharacter H v Φ ω' a =
      ω' ⟨D.localEmbedding (.inl v) (Φ.symm ((a : leviPreimage (BlockShape.singletons r) σ) :
        σ.Extension)), localEmbedding_mem_kpAdelicLocalProduct D H _ a.2⟩ :=
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero n] in
/-- The inducing subgroup attached to a family of local maximal commutative subgroups is maximal
commutative, when `Φ` identifies the torus preimages. -/
theorem isMaximalCommutative_starLocalSubgroup (hH : IsKPLocalMaximalAbelianFamily D H)
    (hΦT : ∀ x, x ∈ kpLocalTorusPreimage D (.inl v) ↔
      Φ x ∈ leviPreimage (BlockShape.singletons r) σ) :
    IsMaximalCommutative (starLocalSubgroup H v Φ) := by
  rw [isMaximalCommutative_iff_centralizer_eq]
  apply le_antisymm
  · intro t ht
    change Φ.symm (t : σ.Extension) ∈ H (.inl v)
    have htT : Φ.symm (t : σ.Extension) ∈ kpLocalTorusPreimage D (.inl v) := by
      rw [hΦT, MulEquiv.apply_symm_apply]
      exact t.2
    refine mem_of_commute_of_isKPLocalMaximalAbelianFamily D hH htT fun m' hm' => ?_
    have hm'T : Φ m' ∈ leviPreimage (BlockShape.singletons r) σ := (hΦT m').mp (hH.1 _ hm')
    have hmem : (⟨Φ m', hm'T⟩ : leviPreimage (BlockShape.singletons r) σ) ∈
        starLocalSubgroup H v Φ := by
      change Φ.symm (Φ m') ∈ H (.inl v)
      rwa [MulEquiv.symm_apply_apply]
    have h := Subgroup.mem_centralizer_iff.mp ht _ hmem
    have h' := congrArg (fun x : leviPreimage (BlockShape.singletons r) σ =>
      Φ.symm (x : σ.Extension)) h
    simpa only [Subgroup.coe_mul, map_mul, MulEquiv.symm_apply_apply] using h'
  · intro a ha
    rw [Subgroup.mem_centralizer_iff]
    intro b hb
    apply Subtype.ext
    apply Φ.symm.injective
    simp only [Subgroup.coe_mul, map_mul]
    exact hH.2.1 _ _ hb _ ha

/-- The inducing data at `v` attached to a family `H` of local maximal commutative subgroups and a
continuous character `ω'` of its restricted product. -/
def starPrincipalSeriesCharacter (hH : IsKPLocalMaximalAbelianFamily D H)
    (hΦT : ∀ x, x ∈ kpLocalTorusPreimage D (.inl v) ↔
      Φ x ∈ leviPreimage (BlockShape.singletons r) σ)
    [∀ w, TopologicalSpace (D.localCocycle w).Extension]
    [∀ w, IsTopologicalGroup (D.localCocycle w).Extension]
    (hOpen : ∀ᶠ w in cofinite, IsOpen (D.liftedLevel w : Set (D.localCocycle w).Extension))
    (hΦs : @Continuous _ _ Dσ.topology _ Φ.symm)
    (ω' : kpAdelicLocalProduct D H →* ℂˣ) (hω' : letI := D.adelicTopology; Continuous ω')
    (hcoef : ∀ (a : rootsOfUnity n F)
      (h : D.localEmbedding (.inl v) (Φ.symm (inl σ a)) ∈ kpAdelicLocalProduct D H),
      ω' ⟨_, h⟩ = εσ.val a) :
    KPPrincipalSeriesCharacter σ Dσ εσ where
  subgroup := starLocalSubgroup H v Φ
  maximal := isMaximalCommutative_starLocalSubgroup hH hΦT
  character := starLocalCharacter H v Φ ω'
  continuous_character := by
    let _ := Dσ.topology
    let _ := D.adelicTopology
    refine hω'.comp (Continuous.subtype_mk ?_ _)
    exact (D.continuous_localEmbedding hOpen (.inl v)).comp
      (hΦs.comp (continuous_subtype_val.comp continuous_subtype_val))
  coefficient a := hcoef a _

end StarData

end Langlands.KazhdanPatterson
