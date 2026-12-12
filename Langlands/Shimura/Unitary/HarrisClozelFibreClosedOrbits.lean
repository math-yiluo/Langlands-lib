import Langlands.Shimura.Unitary.HarrisClozelStableFibreClasses
import Langlands.Shimura.Unitary.HarrisClozelRationalClosedTwistedOrbit
import Langlands.Shimura.Unitary.HarrisClozelUnitaryNormRepresentatives
import Langlands.Shimura.Unitary.HarrisClozelDivisionFibreCoset
import Langlands.Shimura.Unitary.UnitaryTwistedNormBaseChange
import Langlands.Global.AdelicLocalInclusion
import Langlands.BaseChange.FiniteAlgebraUnits
import Mathlib.RingTheory.Flat.Equalizer

/-! # Closed twisted orbits on a regular twisted norm fibre

For the Harris division datum `D` and a unit `δ` of `A` whose twisted norm `a` is regular and
unitary, every point of the adelic twisted norm fibre of `δ` has a closed twisted orbit.

The proof is place by place. At a place `v` of `ℚ` the rational points of the fibre, the points
`1 ⊗ y` with `y ∈ Aˣ` of twisted norm `a`, are dense in the local fibre: in the coordinates
`ℚ_v ⊗_ℚ A` a point of the local fibre is `c (1 ⊗ δ)` with `c` fixed by the linear map
`x ↦ δ σ(x) δ⁻¹` extended to `ℚ_v ⊗_ℚ A`, its fixed space is spanned by the fixed space in `A`
(flat base change), and `ℚ` is dense in `ℚ_v`. The rational points have closed twisted orbits in
the adelic group, by compactness of the rational quotient, hence closed local twisted orbits.
The local fibre is the union of finitely many twisted classes. The union of the classes that
contain rational points is closed and contains a dense subset of the fibre, so it is the whole
fibre: every local twisted orbit through the fibre is closed. Finally a point in the closure of
an adelic twisted orbit through the fibre has its components on the local orbits, and at almost
all places the local conjugators can be taken in the good level by the integral fibre conditions,
so they form an adelic conjugator. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula Langlands.GroupScheme Langlands.JacquetLanglands
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzLocal
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

section Orbits

variable {G : Type*} [Group G]

/-- Twisted conjugate points have the same twisted orbit. -/
theorem range_twistedConj_eq_of_isTwistedConjugate {θ : G →* G} {x y : G}
    (h : IsTwistedConjugate ⊤ θ x y) :
    (Set.range fun g => twistedConj θ g y) = Set.range fun g => twistedConj θ g x := by
  obtain ⟨h, -, rfl⟩ := h
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨h * u, (twistedConj_mul θ h u x).symm⟩
  · rintro ⟨u, rfl⟩
    refine ⟨h⁻¹ * u, ?_⟩
    change twistedConj θ (h⁻¹ * u) (twistedConj θ h x) = twistedConj θ u x
    rw [twistedConj_mul, mul_inv_cancel_left]

variable [TopologicalSpace G]

/-- **Closed orbits from a dense set of closed orbits.** Let `X` be a set whose twisted classes
have a finite system of representatives, and `R ⊆ X` a subset dense in `X` all of whose points
have closed twisted orbits. Then every point of `X` has a closed twisted orbit. -/
theorem isClosed_range_twistedConj_of_subset_closure {θ : G →* G} {X : Set G}
    (r : ConjugacyRepresentatives θ X) {R : Set G} (hRX : R ⊆ X) (hXR : X ⊆ closure R)
    (hR : ∀ y ∈ R, IsClosed (Set.range fun g => twistedConj θ g y)) {y : G} (hy : y ∈ X) :
    IsClosed (Set.range fun g => twistedConj θ g y) := by
  classical
  let I : Finset (Fin r.count) := Finset.univ.filter fun i =>
    ∃ z ∈ R, IsTwistedConjugate ⊤ θ (r.rep i : G) z
  have hclosed : ∀ i ∈ I, IsClosed (Set.range fun g => twistedConj θ g (r.rep i : G)) := by
    intro i hi
    obtain ⟨z, hz, hiz⟩ := (Finset.mem_filter.mp hi).2
    rw [← range_twistedConj_eq_of_isTwistedConjugate hiz]
    exact hR z hz
  have hU : IsClosed (⋃ i ∈ I, Set.range fun g => twistedConj θ g (r.rep i : G)) :=
    isClosed_biUnion_finset hclosed
  have hRU : R ⊆ ⋃ i ∈ I, Set.range fun g => twistedConj θ g (r.rep i : G) := by
    intro z hz
    obtain ⟨i, g, -, hg⟩ := r.covers ⟨z, hRX hz⟩
    exact Set.mem_biUnion
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, g, Subgroup.mem_top _, hg⟩) ⟨g, hg⟩
  obtain ⟨i, hi, g, hg⟩ := Set.mem_iUnion₂.mp (hU.closure_subset_iff.mpr hRU (hXR hy))
  rw [range_twistedConj_eq_of_isTwistedConjugate ⟨g, Subgroup.mem_top _, hg⟩]
  exact hclosed i hi

end Orbits

section Density

variable {k : Type*} [Field k] {P : Type*} [CommRing P] [Nontrivial P] [Algebra k P]
  [TopologicalSpace P] [IsTopologicalRing P]
  {B : Type*} [DivisionRing B] [Algebra k B] [FiniteDimensional k B]
  [TopologicalSpace (P ⊗[k] B)] [IsModuleTopology P (P ⊗[k] B)]

/-- If `k` is dense in the topological field `P`, the `P`-span of the points `1 ⊗ w` with `w` in
a `k`-subspace `V` of `B` lies in the closure of these points, for the module topology on
`P ⊗_k B`. -/
theorem span_tmul_subset_closure (hk : DenseRange (algebraMap k P)) (V : Submodule k B) :
    (Submodule.span P ((fun w : B => (1 : P) ⊗ₜ[k] w) '' V) : Set (P ⊗[k] B)) ⊆
      closure ((fun w : B => (1 : P) ⊗ₜ[k] w) '' V) := by
  have : ContinuousAdd (P ⊗[k] B) := IsModuleTopology.toContinuousAdd P _
  have : ContinuousSMul P (P ⊗[k] B) := IsModuleTopology.toContinuousSMul P _
  intro x hx
  rw [SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact subset_closure hx
  | zero => exact subset_closure ⟨0, V.zero_mem, TensorProduct.tmul_zero B 1⟩
  | add a b _ _ ha hb =>
    refine map_mem_closure₂ (f := fun a b : P ⊗[k] B => a + b) continuous_add ha hb ?_
    rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
    exact ⟨w + w', V.add_mem hw hw', TensorProduct.tmul_add 1 w w'⟩
  | smul c a _ ha =>
    refine map_mem_closure₂ (f := fun (r : P) (b : P ⊗[k] B) => r • b) continuous_smul
      (hk c) ha ?_
    rintro _ ⟨r, rfl⟩ _ ⟨w, hw, rfl⟩
    refine ⟨r • w, V.smul_mem r hw, ?_⟩
    simp only [TensorProduct.tmul_smul, algebraMap_smul]

/-- The twisted linear map of the extended involution at `1 ⊗ δ` is the extension of scalars of
the twisted linear map at `δ`. -/
theorem twistLinear_baseChangeUnit (σ : AlgebraInvolution k B) (δ : Bˣ) :
    (σ.baseChange P).twistLinear (baseChangeUnit (k := k) P δ) =
      (σ.twistLinear δ).baseChange P := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul p b => rw [twistLinear_baseChange_tmul, LinearMap.baseChange_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **Density of the rational points of a twisted norm fibre.** If `k` is dense in `P`, every
unit `y` of `P ⊗_k B` with the twisted norm of `1 ⊗ δ` lies in the closure of the points
`1 ⊗ y'` with `y' ∈ Bˣ` of the twisted norm of `δ`, provided the units of `P ⊗_k B` form an
open subspace. -/
theorem mem_closure_baseChangeUnit_fibre (hk : DenseRange (algebraMap k P))
    (hval : IsOpenEmbedding (Units.val : (P ⊗[k] B)ˣ → P ⊗[k] B))
    (σ : AlgebraInvolution k B) (δ : Bˣ) {y : (P ⊗[k] B)ˣ}
    (hy : (σ.baseChange P).twistedNorm y =
      (σ.baseChange P).twistedNorm (baseChangeUnit (k := k) P δ)) :
    y ∈ closure (baseChangeUnit (k := k) P '' {y' : Bˣ | σ.twistedNorm y' = σ.twistedNorm δ}) := by
  set δP := baseChangeUnit (k := k) P δ with hδP
  let c : (P ⊗[k] B)ˣ := y * δP⁻¹
  have hcy : c * δP = y := inv_mul_cancel_right y δP
  have hc : (σ.twistLinear δ).baseChange P c.val = c.val := by
    rw [← twistLinear_baseChangeUnit]
    exact ((σ.baseChange P).twistedNorm_mul_left_eq_iff δP c).mp (by rw [hcy]; exact hy)
  let V : Submodule k B := LinearMap.eqLocus (σ.twistLinear δ) LinearMap.id
  have hcV : c.val ∈ Submodule.span P ((fun w : B => (1 : P) ⊗ₜ[k] w) '' V) := by
    have h1 : c.val ∈ LinearMap.eqLocus
        (TensorProduct.AlgebraTensorModule.lTensor P P (σ.twistLinear δ))
        (TensorProduct.AlgebraTensorModule.lTensor P P (LinearMap.id : B →ₗ[k] B)) := by
      rw [LinearMap.mem_eqLocus]
      change (σ.twistLinear δ).baseChange P c.val = (LinearMap.id : B →ₗ[k] B).baseChange P c.val
      rw [LinearMap.baseChange_id, hc]
      rfl
    rw [Module.Flat.eqLocus_lTensor_eq] at h1
    obtain ⟨t, ht⟩ := h1
    rw [← ht]
    clear ht
    induction t using TensorProduct.inductionOn with
    | tmul p w =>
      rw [TensorProduct.AlgebraTensorModule.lTensor_tmul]
      have hp : p ⊗ₜ[k] ((V.subtype w : B)) = p • ((1 : P) ⊗ₜ[k] (w : B)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rfl
      rw [hp]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, w.2, rfl⟩)
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  have hcS := span_tmul_subset_closure hk V hcV
  have : IsTopologicalRing (P ⊗[k] B) := IsModuleTopology.isTopologicalRing P _
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[k] P ⊗[k] B) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k P).injective
  have : Nontrivial (P ⊗[k] B) := hinj.nontrivial
  rw [mem_closure_iff_nhds]
  intro U hU
  have hU' : (fun z : (P ⊗[k] B)ˣ => z * δP) ⁻¹' U ∈ 𝓝 c :=
    (continuous_id.mul continuous_const : Continuous fun z : (P ⊗[k] B)ˣ => z * δP
      ).continuousAt.preimage_mem_nhds (by show U ∈ 𝓝 (c * δP); rwa [hcy])
  have hV : Units.val '' ((fun z : (P ⊗[k] B)ˣ => z * δP) ⁻¹' U) ∈ 𝓝 c.val :=
    hval.image_mem_nhds.mpr hU'
  obtain ⟨_, ⟨c', hc'U, rfl⟩, w, hwV, hw⟩ := mem_closure_iff_nhds.mp hcS _ hV
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp only [TensorProduct.tmul_zero] at hw
    exact c'.ne_zero hw.symm
  have hc' : baseChangeUnit (k := k) P (Units.mk0 w hw0) = c' := Units.ext (by
    rw [baseChangeUnit_val]
    exact hw)
  refine ⟨baseChangeUnit (k := k) P (Units.mk0 w hw0 * δ), ?_, Units.mk0 w hw0 * δ, ?_, rfl⟩
  · rw [_root_.map_mul, hc']
    exact hc'U
  · exact (σ.twistedNorm_mul_left_eq_iff δ _).mpr hwV

end Density

section Places

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "GQ" => divisionRationalGroup D
local notation "AG" => AdelicGroupPoints F Gd
local notation "AQ" => AdelicGroupPoints ℚ GQ
local notation "Nd" => normOneSubgroup F Gd
local notation "θ" => (divisionAdelicInvolution D).toMonoidHom
local notation "θQ" => divisionRationalAdelicTwist D
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)
local notation "rcoord" =>
  FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (CommAlgCat.of ℚ (Adeles ℚ))
local notation "Ψ" => divisionRationalAdelicUnits (E := E) (F := F) (A := A)
local notation "s" => D.involution.baseChange (Adeles E)
local notation "θc" => divisionAdelicInvolutionContinuous D
local notation "eQ" => divisionRationalAdelicEquiv D

private local instance (v : Place ℚ) : TopologicalSpace (placeCompletion ℚ v ⊗[ℚ] A) :=
  moduleTopology (placeCompletion ℚ v) _
private local instance (v : Place ℚ) : IsModuleTopology (placeCompletion ℚ v)
    (placeCompletion ℚ v ⊗[ℚ] A) := ⟨rfl⟩

/-- `ℚ` is dense in each of its completions. -/
theorem denseRange_algebraMap_placeCompletion (v : Place ℚ) :
    DenseRange (algebraMap ℚ (placeCompletion ℚ v)) := by
  rcases v with w | q
  · change DenseRange (algebraMap ℚ w.Completion)
    refine Dense.mono ?_ (NumberField.InfinitePlace.Completion.denseRange_coe (v := w))
    rintro _ ⟨x, rfl⟩
    exact ⟨WithAbs.equiv w.1 x, rfl⟩
  · exact IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap (K := ℚ) (v := q)

private local instance (w : NumberField.InfinitePlace ℚ) : Field (placeCompletion ℚ (.inl w)) :=
  inferInstanceAs (Field w.Completion)
private local instance (w : NumberField.InfinitePlace ℚ) :
    IsTopologicalDivisionRing (placeCompletion ℚ (.inl w)) :=
  inferInstanceAs (IsTopologicalDivisionRing w.Completion)
private local instance (q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    Field (placeCompletion ℚ (.inr q)) :=
  inferInstanceAs (Field (q.adicCompletion ℚ))
private local instance (q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    IsTopologicalDivisionRing (placeCompletion ℚ (.inr q)) :=
  inferInstanceAs (IsTopologicalDivisionRing (q.adicCompletion ℚ))
private local instance : (v : Place ℚ) → Nontrivial (placeCompletion ℚ v)
  | .inl w => inferInstanceAs (Nontrivial w.Completion)
  | .inr q => inferInstanceAs (Nontrivial (q.adicCompletion ℚ))

include F in
/-- The units of `ℚ_v ⊗_ℚ A` form an open subspace. -/
theorem isOpenEmbedding_placeUnitsVal (v : Place ℚ) :
    IsOpenEmbedding (Units.val : (placeCompletion ℚ v ⊗[ℚ] A)ˣ → placeCompletion ℚ v ⊗[ℚ] A) := by
  have : FiniteDimensional ℚ A := Module.Finite.trans F A
  rcases v with w | q
  · exact Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
      (F := placeCompletion ℚ (.inl w))
  · exact Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
      (F := placeCompletion ℚ (.inr q))

/-- The twisted norm for the involution over `ℚ` is the twisted norm for the involution over
`E`. -/
theorem rationalInvolution_twistedNorm (y : Aˣ) :
    D.rationalInvolution.twistedNorm y = D.involution.twistedNorm y :=
  Units.ext rfl

/-- **The rational points of a local twisted norm fibre.** The points `1 ⊗ y` of `G_ℚ(ℚ_v)` for
the units `y` of `A` of twisted norm `a`. -/
def placeRationalFibrePoints (a : Aˣ) (v : Place ℚ) : Set (PlaceGroupPoints ℚ GQ v) :=
  divisionRationalLocalPoint D v '' {y : Aˣ | D.involution.twistedNorm y = a}

/-- The rational points of the local fibre lie on the local fibre. -/
theorem placeRationalFibrePoints_subset (a : Aˣ) (v : Place ℚ) :
    placeRationalFibrePoints D a v ⊆ placeTwistedFibre D a v := by
  rintro _ ⟨y, hy, rfl⟩
  change divisionRationalLocalPoint D v y *
      divisionRationalLocalTwist D v (divisionRationalLocalPoint D v y) =
    divisionRationalLocalPoint D v a
  rw [divisionRationalLocalPoint_mul_localTwist, rationalInvolution_twistedNorm, hy]

/-- **The rational points are dense in the local fibre.** At every place `v` of `ℚ` the points
`1 ⊗ y` with `y ∈ Aˣ` of twisted norm `a = δ σ(δ)⁻¹` are dense in the local twisted norm fibre of
`1 ⊗ a`. -/
theorem placeTwistedFibre_subset_closure (δ : Aˣ) (v : Place ℚ) :
    placeTwistedFibre D (D.involution.twistedNorm δ) v ⊆
      closure (placeRationalFibrePoints D (D.involution.twistedNorm δ) v) := by
  have : FiniteDimensional ℚ A := Module.Finite.trans F A
  intro y hy
  have hy' : y * divisionRationalLocalTwist D v y =
      divisionRationalLocalPoint D v (D.involution.twistedNorm δ) := hy
  let e : PlaceGroupPoints ℚ GQ v ≃ₜ* (placeCompletion ℚ v ⊗[ℚ] A)ˣ :=
    FiniteAlgebraUnits.affinePointsContinuousEquiv D.rationalBasis (R := placeCompletion ℚ v)
  have he : ∀ z : PlaceGroupPoints ℚ GQ v,
      e z = FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ v) z :=
    fun _ => rfl
  have hey : (D.rationalInvolution.baseChange (placeCompletion ℚ v)).twistedNorm (e y) =
      (D.rationalInvolution.baseChange (placeCompletion ℚ v)).twistedNorm
        (baseChangeUnit (k := ℚ) (placeCompletion ℚ v) δ) := by
    have h := congrArg (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis
      (placeCompletion ℚ v)) hy'
    rw [_root_.map_mul, affinePointsEquiv_divisionRationalLocalTwist,
      affinePointsEquiv_divisionRationalLocalPoint] at h
    rw [twistedNorm_baseChange, rationalInvolution_twistedNorm, he]
    exact h
  have hc := mem_closure_baseChangeUnit_fibre (denseRange_algebraMap_placeCompletion v)
    (isOpenEmbedding_placeUnitsVal (F := F) (A := A) v) D.rationalInvolution δ (y := e y) hey
  have hy'' : y ∈ e.symm '' closure (baseChangeUnit (k := ℚ) (placeCompletion ℚ v) ''
      {y' : Aˣ | D.rationalInvolution.twistedNorm y' = D.rationalInvolution.twistedNorm δ}) :=
    ⟨e y, hc, e.symm_apply_apply y⟩
  refine closure_mono ?_ (image_closure_subset_closure_image e.symm.continuous hy'')
  rintro _ ⟨_, ⟨y', hy₁, rfl⟩, rfl⟩
  refine ⟨y', ?_, ?_⟩
  · change D.involution.twistedNorm y' = D.involution.twistedNorm δ
    rw [← rationalInvolution_twistedNorm, ← rationalInvolution_twistedNorm]
    exact hy₁
  · apply e.injective
    change e _ = e (e.symm (baseChangeUnit (k := ℚ) (placeCompletion ℚ v) y'))
    rw [ContinuousMulEquiv.apply_symm_apply, he, affinePointsEquiv_divisionRationalLocalPoint]
    rfl

/-- **Closed adelic orbits have closed local orbits.** If the twisted orbit of `y` in `G_ℚ(𝔸_ℚ)`
is closed, the local twisted orbit of its component at any place `v` is closed: it is the
preimage of the adelic orbit under `u ↦ y · ι_v(y_v⁻¹ u)`. -/
theorem isClosed_range_atPlace_twistedConj {y : AQ}
    (hy : IsClosed (Set.range fun g => twistedConj θQ g y)) (v : Place ℚ) :
    IsClosed (Set.range fun g =>
      twistedConj (divisionRationalLocalTwist D v) g (atPlace ℚ GQ v y)) := by
  classical
  let f : PlaceGroupPoints ℚ GQ v → AQ := fun u =>
    y * ofPlace ℚ GQ v ((atPlace ℚ GQ v y)⁻¹ * u)
  have hf : Continuous f :=
    continuous_const.mul ((continuous_ofPlace ℚ GQ v).comp (continuous_const.mul continuous_id))
  have heq : (Set.range fun g =>
      twistedConj (divisionRationalLocalTwist D v) g (atPlace ℚ GQ v y)) =
      f ⁻¹' Set.range fun g => twistedConj θQ g y := by
    ext u
    constructor
    · rintro ⟨h, rfl⟩
      refine ⟨ofPlace ℚ GQ v h, ?_⟩
      apply ext_atPlace
      intro i
      rw [atPlace_twistedConj_divisionRationalAdelicTwist]
      change _ = atPlace ℚ GQ i (y * ofPlace ℚ GQ v ((atPlace ℚ GQ v y)⁻¹ *
        twistedConj (divisionRationalLocalTwist D v) h (atPlace ℚ GQ v y)))
      rw [_root_.map_mul]
      by_cases hi : i = v
      · subst hi
        rw [atPlace_ofPlace_same, atPlace_ofPlace_same, mul_inv_cancel_left]
      · rw [atPlace_ofPlace_of_ne _ _ _ _ hi, atPlace_ofPlace_of_ne _ _ _ _ hi, mul_one,
          twistedConj_one]
    · rintro ⟨g, hg⟩
      refine ⟨atPlace ℚ GQ v g, ?_⟩
      have h := congrArg (atPlace ℚ GQ v) hg
      rw [atPlace_twistedConj_divisionRationalAdelicTwist] at h
      change twistedConj (divisionRationalLocalTwist D v) (atPlace ℚ GQ v g)
        (atPlace ℚ GQ v y) = u
      rw [h]
      change atPlace ℚ GQ v (y * ofPlace ℚ GQ v ((atPlace ℚ GQ v y)⁻¹ * u)) = u
      rw [_root_.map_mul, atPlace_ofPlace_same, mul_inv_cancel_left]
  rw [heq]
  exact hy.preimage hf

/-- The image in `G_ℚ(𝔸_ℚ)` of the principal norm-one point given by `y ∈ Aˣ` is the rational
point `1 ⊗ y`. -/
theorem divisionRationalAdelicEquiv_divisionRationalNormOne (y : Aˣ) :
    eQ (divisionRationalNormOne F A y : AG) = divisionRationalAdelicPoint D y := by
  apply (rcoord).injective
  apply EquivLike.injective Ψ
  rw [divisionRationalAdelicUnits_rcoord, divisionRationalAdelicUnits_rcoord_adelicPoint,
    coord_divisionRationalNormOne]

/-- **Rational points have closed twisted orbits in `G_ℚ(𝔸_ℚ)`.** -/
theorem isClosed_range_twistedConj_divisionRationalAdelicPoint (hG : IsConnectedReductive Gd)
    (y : Aˣ) :
    IsClosed (Set.range fun g => twistedConj θQ g (divisionRationalAdelicPoint D y)) := by
  have hx := isClosed_divisionTwistedOrbit_of_rational D (isDivision_of_divisionRing D) hG
    (divisionRationalNormOne_mem (F := F) y)
  have himage : (Set.range fun g => twistedConj θQ g (divisionRationalAdelicPoint D y)) =
      eQ '' TwistedOrbit θc (divisionRationalNormOne F A y : AG) := by
    ext z
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨twistedConj θ ((eQ).symm g) (divisionRationalNormOne F A y : AG),
        ⟨(eQ).symm g, rfl⟩, ?_⟩
      rw [divisionRationalAdelicEquiv_twistedConj, ContinuousMulEquiv.apply_symm_apply,
        divisionRationalAdelicEquiv_divisionRationalNormOne]
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      refine ⟨eQ g, ?_⟩
      change _ = eQ (twistedConj θ g _)
      rw [divisionRationalAdelicEquiv_twistedConj,
        divisionRationalAdelicEquiv_divisionRationalNormOne]
  rw [himage]
  exact (eQ).toHomeomorph.isClosedMap _ hx

/-- **Closed local twisted orbits on a fibre.** At every place `v` of `ℚ`, if the twisted classes
of the local fibre of `a = δ σ(δ)⁻¹` have a finite system of representatives, every point of the
local fibre has a closed local twisted orbit. -/
theorem isClosed_range_placeTwistedConj (hG : IsConnectedReductive Gd) (δ : Aˣ) (v : Place ℚ)
    (hr : Nonempty (ConjugacyRepresentatives (divisionRationalLocalTwist D v)
      (placeTwistedFibre D (D.involution.twistedNorm δ) v)))
    {y : PlaceGroupPoints ℚ GQ v} (hy : y ∈ placeTwistedFibre D (D.involution.twistedNorm δ) v) :
    IsClosed (Set.range fun g => twistedConj (divisionRationalLocalTwist D v) g y) :=
  isClosed_range_twistedConj_of_subset_closure hr.some
    (R := placeRationalFibrePoints D (D.involution.twistedNorm δ) v)
    (placeRationalFibrePoints_subset D _ v) (placeTwistedFibre_subset_closure D δ v)
    (by
      rintro _ ⟨y', -, rfl⟩
      rw [← atPlace_divisionRationalAdelicPoint]
      exact isClosed_range_atPlace_twistedConj D
        (isClosed_range_twistedConj_divisionRationalAdelicPoint D hG y') v) hy

/-- **Closed adelic twisted orbits on a regular unitary fibre.** Let `δ ∈ Aˣ` have regular
unitary twisted norm `a`, and suppose the twisted classes of every local fibre have a finite
system of representatives. Then every `z ∈ G_ℚ(𝔸_ℚ)` with `z θ(z) = 1 ⊗ a` has a closed twisted
orbit. -/
theorem isClosed_range_twistedConj_of_fibre (hG : IsConnectedReductive Gd) (δ : Aˣ)
    (ha : D.involution.twistedNorm δ ∈ D.involution.unitary)
    (hreg : IsRegular F A (D.involution.twistedNorm δ))
    (hr : ∀ v : Place ℚ, Nonempty (ConjugacyRepresentatives (divisionRationalLocalTwist D v)
      (placeTwistedFibre D (D.involution.twistedNorm δ) v)))
    {z : AQ} (hz : z * θQ z = divisionRationalAdelicPoint D (D.involution.twistedNorm δ)) :
    IsClosed (Set.range fun g => twistedConj θQ g z) := by
  classical
  set a := D.involution.twistedNorm δ with ha_def
  rw [← closure_subset_iff_isClosed]
  intro w hw
  have hloc : ∀ i : Place ℚ, ∃ h : PlaceGroupPoints ℚ GQ i,
      twistedConj (divisionRationalLocalTwist D i) h (atPlace ℚ GQ i z) = atPlace ℚ GQ i w := by
    intro i
    have hcl := isClosed_range_placeTwistedConj D hG δ i (hr i)
      (atPlace_mul_divisionRationalLocalTwist D hz i)
    have hsub : atPlace ℚ GQ i '' (Set.range fun g => twistedConj θQ g z) ⊆
        Set.range fun h => twistedConj (divisionRationalLocalTwist D i) h (atPlace ℚ GQ i z) := by
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨atPlace ℚ GQ i g, (atPlace_twistedConj_divisionRationalAdelicTwist D i g z).symm⟩
    exact hcl.closure_subset_iff.mpr hsub
      (image_closure_subset_closure_image (atPlace ℚ GQ i).continuous ⟨w, hw, rfl⟩)
  choose g hg using hloc
  let Pq : Global.FinitePlace ℚ → Prop := fun q =>
    IsPlaceIntegralFibre D a q ∧ atPlace ℚ GQ (.inr q) z ∈ divisionGoodLevels D (.inr q) ∧
      atPlace ℚ GQ (.inr q) w ∈ divisionGoodLevels D (.inr q)
  let good : Place ℚ → Prop := Sum.elim (fun _ => False) Pq
  have hP : ∀ᶠ q : Global.FinitePlace ℚ in Filter.cofinite, Pq q :=
    (eventually_isPlaceIntegralFibre D ha hreg).and
      ((eventually_atPlace_mem_divisionGoodLevels D z).and
        (eventually_atPlace_mem_divisionGoodLevels D w))
  have hgood : ∀ᶠ i : Place ℚ in Filter.cofinite, good i := by
    rw [Filter.eventually_cofinite] at hP ⊢
    refine ((Set.finite_range (Sum.inl : NumberField.InfinitePlace ℚ → Place ℚ)).union
      (hP.image Sum.inr)).subset ?_
    rintro (u | q) hi
    · exact Or.inl ⟨u, rfl⟩
    · exact Or.inr ⟨q, hi, rfl⟩
  have hfam : ∀ i : Place ℚ, ∃ h : PlaceGroupPoints ℚ GQ i,
      (good i → h ∈ divisionGoodLevels D i) ∧
        twistedConj (divisionRationalLocalTwist D i) h (atPlace ℚ GQ i z) = atPlace ℚ GQ i w := by
    intro i
    rcases i with u | q
    · exact ⟨g _, fun h => False.elim h, hg _⟩
    · by_cases hq : Pq q
      · obtain ⟨hint, hzK, hwK⟩ := hq
        have hzq := atPlace_mul_divisionRationalLocalTwist D hz (.inr q)
        obtain ⟨u, hu, hu'⟩ := exists_mem_divisionGoodLevels_twistedConj_eq D hint hzq hzK hzq
          (by rw [hg]; exact hwK)
        exact ⟨u, fun _ => hu, hu'.trans (hg _)⟩
      · exact ⟨g _, fun h => absurd h hq, hg _⟩
  choose fam hfamK hfamC using hfam
  let K' : ∀ i, Subgroup (PlaceGroupPoints ℚ GQ i) := fun i =>
    if good i then divisionGoodLevels D i else ⊤
  have hK' : IsUniformlyIntegral ℚ GQ K' :=
    (isUniformlyIntegral_divisionGoodLevels D).of_eventuallyEq
      (hgood.mono fun i hi => by simp [K', hi])
  have hmem : ∀ i, fam i ∈ K' i := by
    intro i
    by_cases hi : good i
    · simpa [K', hi] using hfamK i hi
    · simp [K', hi]
  have hadel : IsAdelicFamily ℚ GQ fam := hK'.isAdelicFamily (fun i => ⟨fam i, hmem i⟩)
  refine ⟨glue ℚ GQ fam hadel, ?_⟩
  apply ext_atPlace
  intro i
  rw [atPlace_twistedConj_divisionRationalAdelicTwist, atPlace_glue]
  exact hfamC i

/-- **Closed twisted orbits on the norm-one fibre** (the closedness hypothesis of
`divisionFibreTotalWeight_eq_unitaryContributingTotalWeight`). Let `δ ∈ Aˣ` have regular unitary
twisted norm, and suppose the twisted classes of every local fibre have a finite system of
representatives. Then every norm-one point `x` of `G_d(𝔸_F)` on the twisted norm fibre of `δ` has
a closed twisted orbit. -/
theorem isClosed_divisionTwistedOrbit_of_fibre (hG : IsConnectedReductive Gd) (δ : Aˣ)
    (ha : D.involution.twistedNorm δ ∈ D.involution.unitary)
    (hreg : IsRegular F A (D.involution.twistedNorm δ))
    (hr : ∀ v : Place ℚ, Nonempty (ConjugacyRepresentatives (divisionRationalLocalTwist D v)
      (placeTwistedFibre D (D.involution.twistedNorm δ) v)))
    (x : Nd) (hx : (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ)) :
    IsClosed (TwistedOrbit θc x.val) := by
  have h := isClosed_range_twistedConj_of_fibre D hG δ ha hreg hr
    (divisionRationalAdelicEquiv_mul_twist_of_fibre D δ x.val hx)
  have heq : TwistedOrbit θc x.val =
      eQ ⁻¹' Set.range fun g => twistedConj θQ g (eQ x.val) := by
    ext z
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨eQ g, (divisionRationalAdelicEquiv_twistedConj D g x.val).symm⟩
    · rintro ⟨g, hg⟩
      refine ⟨(eQ).symm g, (eQ).injective ?_⟩
      change eQ (twistedConj θ ((eQ).symm g) x.val) = eQ z
      rw [divisionRationalAdelicEquiv_twistedConj, ContinuousMulEquiv.apply_symm_apply]
      exact hg
  rw [heq]
  exact h.preimage (eQ).continuous

end Places

end Langlands.Shimura.HarrisClozel
