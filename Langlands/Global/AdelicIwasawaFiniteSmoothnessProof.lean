import Langlands.Global.AdelicIwasawaFiniteSmoothnessStatement
import Langlands.Global.AdelicGroupProductNaturality
import Langlands.Geometry.Manifold.LinearLieGroup.ProductDecomposition
import Langlands.Geometry.Manifold.LinearLieGroup.ClosedSubgroupImmersion
import Langlands.Geometry.Manifold.LinearLieGroup.FiniteDimensionalUnitHomSmooth
import Langlands.Global.InfiniteAdelicLinearRealization
import Langlands.Global.AdelicEisensteinFiniteCompactChangeProof
import Langlands.GroupScheme.AffinePointClosedImmersion

/-!
# Smoothness of `K_∞`-finite functions that are smooth along an Iwasawa subgroup

`iwasawaFiniteSmoothness` proves `IwasawaFiniteSmoothnessStatement`. For `b = p(q_f) k_f` in
`G(𝔸_f)` and `x = p(q) k` in `G(𝔸_∞)` (`q ∈ P(𝔸_∞)`, `k ∈ K_∞`),
`f(x, b) = ∑ᵢ cᵢ(k) vᵢ(p(q, q_f) k_f)`, where `vᵢ` is a basis of the span of the right
`K_∞`-translates of `f` and the `cᵢ` are matrix coefficients of the translation representation
(`apply_mul_ofInfinite_eq`). The coefficients are smooth on `K_∞` (`contMDiff_translateMatrix_entry`),
the functions `q ↦ vᵢ(p(q, q_f) k_f)` are plot-smooth by hypothesis
(`slice_mem_of_mem_translateSpan`), and near every point of `G(𝔸_∞)` the factors `q` and `k`
depend smoothly on `x` (`LinearLieGroup.exists_local_mul_sections` in a closed matrix realization).
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry NumberField Topology IsDedekindDomain
open scoped CategoryTheory.MonObj Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.IwasawaFiniteSmoothness

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

section Factors

variable {F : Type u} [Field F] [NumberField F] {G P : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine P.X.left]

/-- `pair (p q · k) (p q_f · k_f) = p (q, q_f) · k_f · k` for `k` infinite and `k_f` finite. -/
theorem pair_mul_eq (p : P ⟶ G) (q : InfiniteAdelicGroupPoints F P)
    (k : InfiniteAdelicGroupPoints F G) (qf : FiniteAdelicGroupPoints F P)
    (kf : FiniteAdelicGroupPoints F G) :
    pair F G (P.affinePointsTarget p (CommAlgCat.of F (InfiniteAdeleRing F)) q * k)
        (P.affinePointsTarget p (CommAlgCat.of F (FiniteAdeleRing (𝓞 F) F)) qf * kf) =
      map F P G p (pair F P q qf) * ofFinite F G kf * ofInfinite F G k := by
  rw [Langlands.Automorphic.GroupSchemeFunctions.map_pair, ofFinite_eq_pair, ofInfinite_eq_pair, pair_mul, pair_mul, mul_one, mul_one]

variable {K : Subgroup (AdelicGroupPoints F G)}

/-- For a maximal compact subgroup `K`, the finite component of an element of `K`, included in
`G(𝔸)`, lies in `K` (`K` is the product of its two projections). -/
theorem ofFinite_finite_mem (hK : IsMaximalCompactSubgroup F G K) {k : AdelicGroupPoints F G}
    (hk : k ∈ K) : ofFinite F G (finite F G k) ∈ K := by
  rw [IsMaximalCompactSubgroup.eq_comap_prod F G K hK, Subgroup.mem_comap, Subgroup.mem_prod]
  refine ⟨?_, ?_⟩
  · change infinite F G (ofFinite F G (finite F G k)) ∈ K.map (infinite F G).toMonoidHom
    rw [infinite_ofFinite]
    exact Subgroup.one_mem _
  · change finite F G (ofFinite F G (finite F G k)) ∈ K.map (finite F G).toMonoidHom
    rw [finite_ofFinite]
    exact ⟨k, hk, rfl⟩

/-- For a maximal compact subgroup `K`, the infinite component of an element of `K`, included in
`G(𝔸)`, lies in `K`. -/
theorem ofInfinite_infinite_mem (hK : IsMaximalCompactSubgroup F G K) {k : AdelicGroupPoints F G}
    (hk : k ∈ K) : ofInfinite F G (infinite F G k) ∈ K := by
  have h : ofInfinite F G (infinite F G k) = k * (ofFinite F G (finite F G k))⁻¹ := by
    apply (split F G).injective
    simp only [split_apply, map_mul, map_inv, infinite_ofInfinite, finite_ofInfinite,
      infinite_ofFinite, finite_ofFinite, inv_one, mul_one, mul_inv_cancel, Prod.inv_mk,
      Prod.mk_mul_mk]
  rw [h]
  exact K.mul_mem hk (K.inv_mem (ofFinite_finite_mem hK hk))

/-- **Iwasawa decomposition of `G(𝔸_∞)`.** If `p(P(𝔸)) K = G(𝔸)` for a maximal compact `K`, every
`g ∈ G(𝔸_∞)` is `p(q) k` with `q ∈ P(𝔸_∞)` and `k ∈ K_∞`. -/
theorem exists_infinite_eq {p : P ⟶ G} (hIw : IsIwasawaCompact p K)
    (hK : IsMaximalCompactSubgroup F G K) (g : InfiniteAdelicGroupPoints F G) :
    ∃ q : InfiniteAdelicGroupPoints F P, ∃ k : InfiniteAdelicGroupPoints F G,
      ofInfinite F G k ∈ K ∧
        P.affinePointsTarget p (CommAlgCat.of F (InfiniteAdeleRing F)) q * k = g := by
  obtain ⟨Q, κ, hκ, h⟩ := hIw.exists_eq (ofInfinite F G g)
  refine ⟨infinite F P Q, infinite F G κ, ofInfinite_infinite_mem hK hκ, ?_⟩
  have := congrArg (infinite F G) h
  rwa [map_mul, infinite_map', infinite_ofInfinite] at this

/-- **Iwasawa decomposition of `G(𝔸_f)`.** If `p(P(𝔸)) K = G(𝔸)` for a maximal compact `K`, every
`b ∈ G(𝔸_f)` is `p(q) k` with `q ∈ P(𝔸_f)` and `k ∈ K_f`. -/
theorem exists_finite_eq {p : P ⟶ G} (hIw : IsIwasawaCompact p K)
    (hK : IsMaximalCompactSubgroup F G K) (b : FiniteAdelicGroupPoints F G) :
    ∃ q : FiniteAdelicGroupPoints F P, ∃ k : FiniteAdelicGroupPoints F G,
      ofFinite F G k ∈ K ∧
        P.affinePointsTarget p (CommAlgCat.of F (FiniteAdeleRing (𝓞 F) F)) q * k = b := by
  obtain ⟨Q, κ, hκ, h⟩ := hIw.exists_eq (ofFinite F G b)
  refine ⟨finite F P Q, finite F G κ, ofFinite_finite_mem hK hκ, ?_⟩
  have := congrArg (finite F G) h
  rwa [map_mul, AdelicGroupPoints.finite_map, finite_ofFinite] at this

end Factors

section Representation

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left]

/-- Right translation of functions on `G(𝔸)` by an archimedean point. -/
def translate (k : InfiniteAdelicGroupPoints F G) :
    (AdelicGroupPoints F G → ℂ) →ₗ[ℂ] (AdelicGroupPoints F G → ℂ) :=
  LinearMap.funLeft ℂ ℂ (· * ofInfinite F G k)

@[simp] theorem translate_apply (k : InfiniteAdelicGroupPoints F G)
    (v : AdelicGroupPoints F G → ℂ) (g : AdelicGroupPoints F G) :
    translate k v g = v (g * ofInfinite F G k) := rfl

variable (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) (f : AdelicGroupPoints F G → ℂ)

/-- The span of the right translates of `f` by `Kinf`. -/
def translateSpan : Submodule ℂ (AdelicGroupPoints F G → ℂ) :=
  Submodule.span ℂ (Set.range fun k : Kinf =>
    fun g : AdelicGroupPoints F G => f (g * ofInfinite F G k))

theorem self_mem_translateSpan : f ∈ translateSpan Kinf f := by
  have h := Submodule.subset_span (R := ℂ) (Set.mem_range_self (f := fun k : Kinf =>
    fun g : AdelicGroupPoints F G => f (g * ofInfinite F G k)) 1)
  have e : (fun g : AdelicGroupPoints F G =>
      f (g * ofInfinite F G ((1 : Kinf) : InfiniteAdelicGroupPoints F G))) = f := by
    funext g
    rw [OneMemClass.coe_one, map_one, mul_one]
  rw [e] at h
  exact h

theorem translate_mem_translateSpan {k : InfiniteAdelicGroupPoints F G} (hk : k ∈ Kinf)
    {v : AdelicGroupPoints F G → ℂ} (hv : v ∈ translateSpan Kinf f) :
    translate k v ∈ translateSpan Kinf f := by
  have hle : translateSpan Kinf f ≤ (translateSpan Kinf f).comap (translate k) := by
    rw [translateSpan, Submodule.span_le]
    rintro _ ⟨k', rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    have h : translate k (fun g => f (g * ofInfinite F G k')) =
        fun g => f (g * ofInfinite F G ((⟨k, hk⟩ * k' : Kinf) : InfiniteAdelicGroupPoints F G)) := by
      funext g
      simp [map_mul, mul_assoc]
    rw [h]
    exact Submodule.subset_span ⟨_, rfl⟩
  exact hle hv

/-- The representation of `Kinf` by right translation on the span of the translates of `f`. -/
def translateRep : Kinf →* Module.End ℂ (translateSpan Kinf f) where
  toFun k := (translate (k : InfiniteAdelicGroupPoints F G)).restrict
    (fun _ hv => translate_mem_translateSpan Kinf f k.2 hv)
  map_one' := by
    ext v g
    change (v : AdelicGroupPoints F G → ℂ)
      (g * ofInfinite F G ((1 : Kinf) : InfiniteAdelicGroupPoints F G)) =
        (v : AdelicGroupPoints F G → ℂ) g
    rw [OneMemClass.coe_one, map_one, mul_one]
  map_mul' k k' := by
    ext v g
    simp [map_mul, mul_assoc]

@[simp] theorem translateRep_apply (k : Kinf) (v : translateSpan Kinf f) :
    ((translateRep Kinf f k v : translateSpan Kinf f) : AdelicGroupPoints F G → ℂ) =
      translate (k : InfiniteAdelicGroupPoints F G) v := rfl

/-- Every function in the span of the translates of a continuous `f` is continuous. -/
theorem continuous_of_mem_translateSpan (hf : Continuous f) {v : AdelicGroupPoints F G → ℂ}
    (hv : v ∈ translateSpan Kinf f) : Continuous v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact hf.comp (continuous_id.mul continuous_const)
  | zero => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.const_smul a

variable [FiniteDimensional ℂ (translateSpan Kinf f)]

/-- The size of the matrices of the translation representation. -/
abbrev translateDim : ℕ := Module.finrank ℂ (translateSpan Kinf f)

/-- The basis of the span of the translates used for matrices. -/
abbrev translateBasis : Module.Basis (Fin (translateDim Kinf f)) ℂ (translateSpan Kinf f) :=
  Module.finBasis ℂ (translateSpan Kinf f)

/-- The translation representation in matrices, in the basis `translateBasis`. -/
def translateMatrix :
    Kinf →* (Matrix (Fin (translateDim Kinf f)) (Fin (translateDim Kinf f)) ℂ)ˣ :=
  (Units.map (LinearMap.toMatrixAlgEquiv (translateBasis Kinf f)).toRingEquiv.toMonoidHom).comp
    (translateRep Kinf f).toHomUnits

theorem translateMatrix_apply (k : Kinf) (i j : Fin (translateDim Kinf f)) :
    (translateMatrix Kinf f k).val i j =
      (translateBasis Kinf f).repr (translateRep Kinf f k (translateBasis Kinf f j)) i := by
  simp [translateMatrix, LinearMap.toMatrixAlgEquiv_apply]

/-- The matrix form of the translation representation is continuous. -/
theorem continuous_translateMatrix (hf : Continuous f) : Continuous (translateMatrix Kinf f) := by
  set b := translateBasis Kinf f
  have hcont : Continuous fun k : Kinf => (translateMatrix Kinf f k).val := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [translateMatrix_apply]
    have h1 : Continuous fun v : translateSpan Kinf f => b.repr v i :=
      LinearMap.continuous_of_finiteDimensional (b.coord i)
    have h2 : Continuous fun k : Kinf => translateRep Kinf f k (b j) := by
      apply continuous_induced_rng.2
      refine continuous_pi fun g => ?_
      exact (continuous_of_mem_translateSpan Kinf f hf (b j).2).comp
        (continuous_const.mul ((map_continuous (ofInfinite F G)).comp continuous_subtype_val))
    exact h1.comp h2
  refine Units.continuous_iff.2 ⟨hcont, ?_⟩
  have h : Continuous fun k : Kinf => (translateMatrix Kinf f k⁻¹).val := hcont.comp continuous_inv
  simpa only [map_inv] using h

/-- Right translates of `f` expanded in the basis `translateBasis`: the coefficients are matrix
entries of the translation representation. -/
theorem apply_mul_ofInfinite_eq (k : Kinf) (y : AdelicGroupPoints F G) :
    f (y * ofInfinite F G k) =
      ∑ i, (∑ j, (translateMatrix Kinf f k).val i j *
          (translateBasis Kinf f).repr ⟨f, self_mem_translateSpan Kinf f⟩ j) *
        ((translateBasis Kinf f i : translateSpan Kinf f) : AdelicGroupPoints F G → ℂ) y := by
  set b := translateBasis Kinf f
  set v : translateSpan Kinf f := ⟨f, self_mem_translateSpan Kinf f⟩
  have h1 : f (y * ofInfinite F G k) =
      ((translateRep Kinf f k v : translateSpan Kinf f) : AdelicGroupPoints F G → ℂ) y := rfl
  rw [h1, ← b.sum_repr (translateRep Kinf f k v)]
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have h2 := congrFun (LinearMap.toMatrix_mulVec_repr b b (translateRep Kinf f k) v) i
  rw [← h2]
  simp only [translateMatrix_apply, Matrix.mulVec, dotProduct, LinearMap.toMatrix_apply]
  rfl

end Representation

section Smooth

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] (Kinf : Subgroup (InfiniteAdelicGroupPoints F G))
  (f : AdelicGroupPoints F G → ℂ) [FiniteDimensional ℂ (translateSpan Kinf f)]

/-- The `(i, j)` entry of a complex matrix, as a real continuous linear map. -/
def matrixEntry {n : Type} (i j : n) : Matrix n n ℂ →L[ℝ] ℂ where
  toLinearMap :=
    { toFun := fun x => x i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  cont := (continuous_apply j).comp (continuous_apply i)

/-- For any Lie group structure on `Kinf` (compatible with its topology), the matrix entries of the
translation representation are smooth: a continuous homomorphism into matrix units is smooth. -/
theorem contMDiff_translateMatrix_entry {Model : Type} [NormedAddCommGroup Model]
    [NormedSpace ℝ Model] [FiniteDimensional ℝ Model] [ChartedSpace Model Kinf]
    [LieGroup 𝓘(ℝ, Model) ∞ Kinf] (hf : Continuous f) (i j : Fin (translateDim Kinf f)) :
    ContMDiff 𝓘(ℝ, Model) 𝓘(ℝ, ℂ) ∞ (fun k : Kinf => (translateMatrix Kinf f k).val i j) := by
  let : MeasurableSpace Kinf := borel Kinf
  have : BorelSpace Kinf := ⟨rfl⟩
  have : LocallyCompactSpace Kinf := ChartedSpace.locallyCompactSpace Model Kinf
  have : CompleteSpace (Matrix (Fin (translateDim Kinf f)) (Fin (translateDim Kinf f)) ℂ) :=
    inferInstanceAs (CompleteSpace (Fin (translateDim Kinf f) → Fin (translateDim Kinf f) → ℂ))
  have h := LinearLieGroup.finiteDimensionalUnitHomSmooth Model Kinf
    (Matrix (Fin (translateDim Kinf f)) (Fin (translateDim Kinf f)) ℂ) MeasureTheory.Measure.haar
    (translateMatrix Kinf f) (continuous_translateMatrix Kinf f hf)
  exact (matrixEntry i j).contDiff.contMDiff.comp (Units.contMDiff_val.comp h)

end Smooth

section PlotSmooth

variable {F : Type u} [Field F] [NumberField F] {G P : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine P.X.left] (p : P ⟶ G) {K : Subgroup (AdelicGroupPoints F G)}
  (f : AdelicGroupPoints F G → ℂ)

/-- Smoothness along `P(𝔸_∞)` passes from `f` to every function in the span of its right
translates by `K_∞ = K ∩ G(𝔸_∞)`. -/
theorem slice_mem_of_mem_translateSpan
    (hP : ∀ k ∈ K, ∀ b : FiniteAdelicGroupPoints F P,
      functionInfiniteSlice F P (fun q => f (map F P G p q * k)) b ∈
        InfinitePlotSmoothFunctions F P)
    {k₀ : AdelicGroupPoints F G} (hk₀ : k₀ ∈ K) (qf : FiniteAdelicGroupPoints F P)
    {v : AdelicGroupPoints F G → ℂ}
    (hv : v ∈ translateSpan (K.comap (ofInfinite F G).toMonoidHom) f) :
    functionInfiniteSlice F P (fun q => v (map F P G p q * k₀)) qf ∈
      InfinitePlotSmoothFunctions F P := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      have h := hP (k₀ * ofInfinite F G k) (K.mul_mem hk₀ k.2) qf
      simpa only [mul_assoc] using h
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ a hx

end PlotSmooth

section CoordinateSmooth

open Langlands.GroupScheme

/-- Coordinate smoothness of a family of points of `P` follows from coordinate smoothness of its
image under a closed immersion `P → G`: every regular function on `P` is restricted from `G`. -/
theorem coordinateSmooth_of_closedImmersion {R : CommRingCat.{u}} {G P : GroupScheme (Spec R)}
    [IsAffine G.X.left] (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (A : CommAlgCat.{u} R)
    {B : Type*} [NormedCommRing B] [NormedAlgebra ℝ B] (c : A →+* B)
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type v} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
    {q : M → P.affinePoints A}
    (hq : G.CoordinateSmooth A c I (fun x => P.affinePointsTarget p A (q x))) :
    P.CoordinateSmooth A c I q := by
  intro a
  obtain ⟨a', ha'⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine p.hom.hom.left).2 a
  have h := hq a'
  simp only [affinePointsTarget_apply, affinePointEvaluation_postcomp] at h
  rw [← ha']
  exact h

end CoordinateSmooth

section Main

open InfiniteAdelicGroupPoints

open scoped Classical in
/-- **Smoothness from smoothness along an Iwasawa subgroup.** A continuous function on `G(𝔸)` of
finite level, finite under `K_∞`, and plot-smooth along `P(𝔸_∞)` after every right translation by
`K` is smooth (`IsAdelicSmoothFunction`). The infinite slice at `b = p(q_f) k_f` is tested on a
coordinate-smooth plot `φ`: near each point, `φ x = p(Q x) κ x` with `Q` coordinate smooth and `κ`
smooth into `K_∞` (local sections in a closed matrix realization), and
`f(φ x, b) = ∑ᵢ (∑ⱼ M(κ x)ᵢⱼ aⱼ) vᵢ(p(Q x, q_f) k_f)`. -/
theorem iwasawaFiniteSmoothness : IwasawaFiniteSmoothnessStatement.{u} := by
  intro F _ _ G P _ _ _ p _ K hIw hK d hsmooth f hf hlevel hfin hP
  refine ⟨hf, fun bf => ?_, hlevel⟩
  intro E _ _ M _ _ φ hφ
  set Kinf := K.comap (ofInfinite F G).toMonoidHom with hKinf
  have : FiniteDimensional ℂ (translateSpan Kinf f) := hfin
  have hS : IsClosed (Kinf : Set (InfiniteAdelicGroupPoints F G)) :=
    hK.1.isClosed.preimage (map_continuous (ofInfinite F G))
  obtain ⟨N, ρ, hρ, -⟩ := InfinitePlaceGroupPoints.exists_closedMatrixRealization_of_finiteType G
    inferInstance inferInstance
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  have hR := isClosedLinearRealization_matrixRealization_of_smooth F G hsmooth ρ hρ
  set R := matrixRealization F G ρ with hRdef
  set pinf := P.affinePointsTarget p (CommAlgCat.of F (InfiniteAdeleRing F)) with hpinf
  have : T2Space (InfiniteAdeleRing F) :=
    inferInstanceAs (T2Space ((v : InfinitePlace F) → v.Completion))
  -- the three closed subgroups of the matrix units
  have hGs : IsClosed (R.range : Set (ArchimedeanMatrix F N)ˣ) := hR.isClosed_range
  have hPs : IsClosed ((R.comp pinf).range : Set (ArchimedeanMatrix F N)ˣ) := by
    rw [MonoidHom.coe_range]
    exact (hR.isClosedEmbedding.comp
      (Langlands.GroupScheme.isClosedEmbedding_affinePointsTarget P G
        (CommAlgCat.of F (InfiniteAdeleRing F)) p)).isClosed_range
  have hKs : IsClosed ((R.comp Kinf.subtype).range : Set (ArchimedeanMatrix F N)ˣ) :=
    hR.isClosed_subgroupRange hS
  have hPG : (R.comp pinf).range ≤ R.range := by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, rfl⟩
  have hKG : (R.comp Kinf.subtype).range ≤ R.range := by
    rintro _ ⟨k, rfl⟩
    exact ⟨_, rfl⟩
  have hcover : ∀ g ∈ R.range, ∃ q ∈ (R.comp pinf).range,
      ∃ k ∈ (R.comp Kinf.subtype).range, q * k = g := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨q, k, hk, hqk⟩ := exists_infinite_eq hIw hK g
    refine ⟨_, ⟨q, rfl⟩, _, ⟨⟨k, hk⟩, rfl⟩, ?_⟩
    rw [← hqk, map_mul]
    rfl
  -- the family `φ` read in the matrix realization
  have hφM : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, smoothModel F d) ∞ φ :=
    (contMDiff_iff_coordinateSmooth F G 𝓘(ℝ, E) hsmooth φ).2 hφ
  have hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ArchimedeanMatrix F N) ∞
      (fun x => (R (φ x) : ArchimedeanMatrix F N)) :=
    hR.contMDiff_val.comp hφM
  -- the finite component `bf = p(qf) kf`
  obtain ⟨qf, kf, hkf, hbf⟩ := exists_finite_eq hIw hK bf
  intro x₀
  obtain ⟨U, σ, τ, hU, hx₀U, hσ, hτ, hsec⟩ :=
    LinearLieGroup.exists_local_mul_sections (G := R.range) (P := (R.comp pinf).range)
      (K := (R.comp Kinf.subtype).range) hGs hPs hKs hPG hKG hcover
      (g₀ := R (φ x₀)) (MonoidHom.mem_range.2 ⟨φ x₀, rfl⟩)
  let W : TopologicalSpace.Opens M :=
    ⟨(fun x => (R (φ x) : ArchimedeanMatrix F N)) ⁻¹' U, hU.preimage hΦ.continuous⟩
  let x₀' : W := ⟨x₀, hx₀U⟩
  have hdec : ∀ x : W, ∃ Q : InfiniteAdelicGroupPoints F P, ∃ κ : Kinf,
      (R (pinf Q) : ArchimedeanMatrix F N) = σ (R (φ x)) ∧
        (R κ : ArchimedeanMatrix F N) = τ (R (φ x)) ∧ pinf Q * κ = φ x := by
    intro x
    obtain ⟨_, ⟨Q, rfl⟩, _, ⟨κ, rfl⟩, hQ, hκ, hQκ⟩ := hsec (R (φ x)) (MonoidHom.mem_range.2 ⟨φ x, rfl⟩) x.2
    refine ⟨Q, κ, hQ, hκ, hR.isClosedEmbedding.injective ?_⟩
    rw [map_mul]
    exact hQκ
  choose Q κ hQ hκ hQκ using hdec
  have hΦW : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ArchimedeanMatrix F N) ∞
      (fun x : W => (R (φ x) : ArchimedeanMatrix F N)) :=
    hΦ.comp contMDiff_subtype_val
  -- the `P`-factor is a coordinate-smooth family
  have hσW : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ArchimedeanMatrix F N) ∞
      (fun x : W => (R (pinf (Q x)) : ArchimedeanMatrix F N)) := by
    intro x
    have e : (fun x : W => (R (pinf (Q x)) : ArchimedeanMatrix F N)) =
        σ ∘ (fun x : W => (R (φ x) : ArchimedeanMatrix F N)) := funext hQ
    rw [e]
    exact ContDiffAt.comp_contMDiffAt (f := fun x : W => (R (φ x) : ArchimedeanMatrix F N))
      (hσ.contDiffAt (hU.mem_nhds x.2)) (hΦW x)
  have hQcs : P.CoordinateSmooth (CommAlgCat.of F (InfiniteAdeleRing F))
      (B := mixedEmbedding.mixedSpace F) (InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom
      𝓘(ℝ, E) Q := by
    apply coordinateSmooth_of_closedImmersion p
    apply ρ.coordinateSmooth_of_postcomp hρ
    apply (GroupScheme.GeneralLinear.coordinateSmooth_iff_contMDiff (Fin N)
      (CommRingCat.of F) (CommAlgCat.of F (InfiniteAdeleRing F))
      (InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom 𝓘(ℝ, E) _).2
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    exact hσW
  -- the `K_∞`-factor is smooth
  let := hR.subgroupChartedSpace hS
  have := hR.subgroupLieGroup hS ∞
  have hκW : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin (hR.subgroupDim hS) → ℝ) ∞ κ x₀' := by
    apply hR.contMDiffAt_subgroup_of_val hS
    have e : (fun y : W => (R (κ y) : ArchimedeanMatrix F N)) =
        τ ∘ (fun x : W => (R (φ x) : ArchimedeanMatrix F N)) := funext hκ
    rw [e]
    exact ContDiffAt.comp_contMDiffAt (f := fun x : W => (R (φ x) : ArchimedeanMatrix F N))
      (hτ.contDiffAt (hU.mem_nhds x₀'.2)) (hΦW x₀')
  have hM : ∀ i j, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (fun x : W => (translateMatrix Kinf f (κ x)).val i j) x₀' := fun i j =>
    (contMDiff_translateMatrix_entry Kinf f hf i j).contMDiffAt.comp x₀' hκW
  -- the basis functions are smooth along the `P`-factor
  have hB : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x : W =>
      ((translateBasis Kinf f i : translateSpan Kinf f) : AdelicGroupPoints F G → ℂ)
        (map F P G p (pair F P (Q x) qf) * ofFinite F G kf)) := fun i =>
    slice_mem_of_mem_translateSpan p f hP hkf qf (translateBasis Kinf f i).2 E W Q hQcs
  have mulC : ∀ {g h : W → ℂ}, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g x₀' →
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ h x₀' →
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y => g y * h y) x₀' := fun hg hh =>
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt.comp x₀' (hg.prodMk_space hh)
  have e : (fun x : W => functionInfiniteSlice F G f bf (φ x)) = fun x : W =>
      ∑ i, (∑ j, (translateMatrix Kinf f (κ x)).val i j *
          (translateBasis Kinf f).repr ⟨f, self_mem_translateSpan Kinf f⟩ j) *
        ((translateBasis Kinf f i : translateSpan Kinf f) : AdelicGroupPoints F G → ℂ)
          (map F P G p (pair F P (Q x) qf) * ofFinite F G kf) := by
    funext x
    rw [← apply_mul_ofInfinite_eq, functionInfiniteSlice, ← hQκ x, ← hbf, pair_mul_eq]
  have key : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (fun x : W => functionInfiniteSlice F G f bf (φ x)) x₀' := by
    rw [e]
    refine contMDiffAt_finsetSum fun i _ => mulC ?_ ((hB i) x₀')
    exact contMDiffAt_finsetSum fun j _ => mulC (hM i j) contMDiffAt_const
  exact (contMDiffAt_subtype_iff (f := fun x => functionInfiniteSlice F G f bf (φ x))).1 key

end Main

end Langlands.Global.IwasawaFiniteSmoothness
