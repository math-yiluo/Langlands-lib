import Langlands.Automorphic.GeneralLinearCuspidalCoefficientTranslateSpan
import Langlands.Automorphic.GeneralLinearCuspidalDatumPacket
import Langlands.Automorphic.ArchimedeanFixedCompactDensity
import Langlands.Representation.CompactProductWeights
import Langlands.Global.AdelicBlockCompactProjection

/-! # Product-weight averages of block coefficients over the archimedean block compacts

For a cuspidal datum with blocks of sizes `d j + 1`, the product of the archimedean standard
compact subgroups of the blocks embeds in the Levi subgroup and in the standard compact
subgroup of `GL_{r+1}(𝔸)`. Averaging a finite combination of products of block coefficients,
translated on the right by a Levi point with fixed finite part, against a product of weights
with finite-dimensional left translation orbits gives functions in one finite-dimensional
space of products of block coefficients. -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped Matrix
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
  Langlands.Automorphic.GroupSchemeFunctions Langlands.CompactRepresentativeWeights
  Langlands.CompactProductWeights GeneralLinearGroupPoints
  Langlands.Global.AdelicBlockParabolic Langlands.Global.AdelicBlockDeterminantCharacter
  Langlands.Global.PrimitiveAdelicHeight

/-- The Borel measurable structure on the archimedean standard compact subgroup, activated
locally (`attribute [local instance]`) where averages over the block compacts are formed. -/
local instance blockCompactMeasurableSpace (F : Type) [Field F] [NumberField F] (s : ℕ) :
    MeasurableSpace (standardInfiniteCompact F s) := borel _

/-- The measurable structure `blockCompactMeasurableSpace` is the Borel structure. -/
local instance blockCompactBorelSpace (F : Type) [Field F] [NumberField F] (s : ℕ) :
    BorelSpace (standardInfiniteCompact F s) := ⟨rfl⟩

/-- The archimedean standard compact subgroup of `GL_{s+1}` is second countable. -/
local instance blockCompactSecondCountable (F : Type) [Field F] [NumberField F] (s : ℕ) :
    SecondCountableTopology (standardInfiniteCompact F (s + 1)) := by
  have := secondCountableTopology_infiniteAdelicGL F s
  exact TopologicalSpace.Subtype.secondCountableTopology _

private local instance (F : Type) [Field F] [NumberField F] (s : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F s) :=
  Submodule.addCommGroup _

private local instance (F : Type) [Field F] [NumberField F] (s : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F s) :=
  Submodule.addCommGroup _

private local instance (F : Type) [Field F] [NumberField F] (s : ℕ) :
    AddCommGroup (AutomorphicForms F s) :=
  Submodule.addCommGroup _

private local instance (F : Type) [Field F] [NumberField F] (s : ℕ) :
    AddCommGroup (StableAutomorphicFunctions F s) :=
  Submodule.addCommGroup _

private local instance (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    (r : ℕ) (S : CuspidalOperatorRealization F r) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

local notation "μK" s => Langlands.Analysis.compactProbabilityHaar (standardInfiniteCompact _ s)

section TranslateSpan

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)

set_option maxHeartbeats 1000000 in
/-- **Compact averages of archimedean translates on adelic matrices.** The statement of
`generalLinearCuspidalCoefficientTranslateSpan`, read on the adelic matrix group: one
finite-dimensional subspace contains, for every archimedean point `a`, a vector whose values
are the averages against `w` of the right translates of `v` by `κ a`, `κ` compact. -/
theorem exists_adelicTranslateSpan (S : CuspidalOperatorRealization F r)
    (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S) (v : S.Space)
    (w : C(standardInfiniteCompact F (r + 1), ℂ))
    (hw : w ∈ (finiteWeights : StarSubalgebra ℂ C(standardInfiniteCompact F (r + 1), ℂ))) :
    ∃ E : Submodule ℂ S.Space, FiniteDimensional ℂ E ∧
      ∀ a : InfiniteAdelicGL F (r + 1), ∃ v' ∈ E, ∀ g : AdelicGL F (r + 1),
        ContinuousRationalFunctions.evaluate F (r + 1) (S.realization.toContinuous v') g =
          ∫ κ, w κ * ContinuousRationalFunctions.evaluate F (r + 1)
            (S.realization.toContinuous v) (g * AdelicGL.ofInfinite F (r + 1) (κ.val * a))
            ∂(μK (r + 1)) := by
  have hT : GeneralLinearCuspidalCoefficientTranslateSpanStatement F r S :=
    generalLinearCuspidalCoefficientTranslateSpan F r S
  have hT' := hT hS v w
  obtain ⟨E, hE, h⟩ := hT' hw
  refine ⟨E, hE, fun a => ?_⟩
  obtain ⟨v', hv', hval⟩ := h a
  refine ⟨v', hv', fun g => ?_⟩
  have hk : ∀ κ : standardInfiniteCompact F (r + 1),
      adelicHomeomorph F (r + 1) ((adelicHomeomorph F (r + 1)).symm g *
        (compactParameter F r κ * archimedeanAdelicHom F r a)) =
        g * AdelicGL.ofInfinite F (r + 1) (κ.val * a) := by
    intro κ
    rw [map_mul, map_mul, ContinuousMulEquiv.apply_symm_apply]
    change g * (adelicHomeomorph F (r + 1) ((adelicHomeomorph F (r + 1)).symm
        (AdelicGL.ofInfinite F (r + 1) κ.val)) * adelicHomeomorph F (r + 1)
        ((adelicHomeomorph F (r + 1)).symm (AdelicGL.ofInfinite F (r + 1) a))) = _
    rw [ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply, ← map_mul]
  have h1 := hval ((adelicHomeomorph F (r + 1)).symm g)
  change ContinuousRationalFunctions.evaluate F (r + 1) (S.realization.toContinuous v')
      (adelicHomeomorph F (r + 1) ((adelicHomeomorph F (r + 1)).symm g)) =
    ∫ κ, w κ * ContinuousRationalFunctions.evaluate F (r + 1) (S.realization.toContinuous v)
      (adelicHomeomorph F (r + 1) ((adelicHomeomorph F (r + 1)).symm g *
        (compactParameter F r κ * archimedeanAdelicHom F r a))) ∂(μK (r + 1)) at h1
  rw [ContinuousMulEquiv.apply_symm_apply] at h1
  simp_rw [hk] at h1
  exact h1

end TranslateSpan


section Multilinear

/-- The values of a multilinear map on finite-dimensional spaces span a finite-dimensional
space: expanding each argument in a basis writes every value as a combination of the values
at the tuples of basis vectors. -/
theorem finiteDimensional_span_range_multilinearMap {J : Type*} [Fintype J] [DecidableEq J]
    {M : J → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    [∀ i, FiniteDimensional ℂ (M i)] {N : Type*} [AddCommGroup N] [Module ℂ N]
    (f : MultilinearMap ℂ M N) : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) := by
  let b := fun i => Module.finBasis ℂ (M i)
  let G : Set N := Set.range fun σ : ∀ i, Fin (Module.finrank ℂ (M i)) => f fun i => b i (σ i)
  have hG : G.Finite := Set.finite_range _
  have hle : Submodule.span ℂ (Set.range f) ≤ Submodule.span ℂ G := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨e, rfl⟩
    have he : e = fun i => ∑ a, (b i).repr (e i) a • b i a :=
      funext fun i => ((b i).sum_repr (e i)).symm
    rw [he, MultilinearMap.map_sum]
    refine Submodule.sum_mem _ fun σ _ => ?_
    rw [MultilinearMap.map_smul_univ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)
  have : FiniteDimensional ℂ (Submodule.span ℂ G) := FiniteDimensional.span_of_finite ℂ hG
  exact Submodule.finiteDimensional_of_le hle

end Multilinear

section BlockCompact

open Langlands.GeneralLinear NumberField in
private theorem unitary_reindex_blockDiagonal {n : ℕ} (B : Langlands.GeneralLinear.BlockShape n)
    {𝕜 : Type*} [RCLike 𝕜]
    (M : ∀ i : Fin B.length, Matrix (Fin (B.size i)) (Fin (B.size i)) 𝕜)
    (hM : ∀ i, M i ∈ Matrix.unitaryGroup (Fin (B.size i)) 𝕜) :
    Matrix.reindex B.indexEquiv B.indexEquiv (Matrix.blockDiagonal' M) ∈
      Matrix.unitaryGroup (Fin n) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex,
    Matrix.blockDiagonal'_conjTranspose]
  let e := Matrix.reindexRingEquiv 𝕜 B.indexEquiv
  change e (Matrix.blockDiagonal' M) * e (Matrix.blockDiagonal' fun i => (M i)ᴴ) = 1
  have h : (fun i => M i * (M i)ᴴ) = 1 := funext fun i =>
    (Matrix.mem_unitaryGroup_iff.mp (hM i))
  rw [← map_mul, ← Matrix.blockDiagonal'_mul, h, Matrix.blockDiagonal'_one, map_one]

private theorem mapMatrix_leviEmbedding {n : ℕ} (B : Langlands.GeneralLinear.BlockShape n)
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (m : B.Levi R) :
    φ.mapMatrix (B.leviEmbedding R m).val =
      Matrix.reindex B.indexEquiv B.indexEquiv
        (Matrix.blockDiagonal' (fun i => φ.mapMatrix (m i).val)) := by
  change Matrix.reindex B.indexEquiv B.indexEquiv
      ((Matrix.blockDiagonal' fun i => (m i).val).map φ) = _
  rw [Matrix.blockDiagonal'_map _ _ (map_zero φ)]
  rfl

private theorem leviEmbedding_mem_standardInfiniteCompact {n : ℕ}
    (B : Langlands.GeneralLinear.BlockShape n) (F : Type) [Field F] [NumberField F]
    (k : ∀ i : Fin B.length, standardInfiniteCompact F (B.size i)) :
    B.leviEmbedding (NumberField.InfiniteAdeleRing F) (fun i => (k i).val) ∈
      standardInfiniteCompact F n := by
  refine (mem_standardInfiniteCompact_iff F n _).mpr ⟨fun v => ?_, fun v => ?_⟩
  · let φ := (PrimitiveAdelicHeight.realCoord v).comp
      (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom
    change φ.mapMatrix
      (B.leviEmbedding (NumberField.InfiniteAdeleRing F) (fun i => (k i).val)).val ∈ _
    rw [mapMatrix_leviEmbedding B φ]
    exact unitary_reindex_blockDiagonal B _ fun i =>
      ((mem_standardInfiniteCompact_iff F (B.size i) (k i).val).mp (k i).property).1 v
  · let φ := (PrimitiveAdelicHeight.complexCoord v).comp
      (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom
    change φ.mapMatrix
      (B.leviEmbedding (NumberField.InfiniteAdeleRing F) (fun i => (k i).val)).val ∈ _
    rw [mapMatrix_leviEmbedding B φ]
    exact unitary_reindex_blockDiagonal B _ fun i =>
      ((mem_standardInfiniteCompact_iff F (B.size i) (k i).val).mp (k i).property).2 v

private theorem fullLeviEmbedding_ofInfinite {n : ℕ} (B : Langlands.GeneralLinear.BlockShape n)
    (F : Type) [Field F] [NumberField F] (m : AdelicBlockParabolic.InfiniteLevi F B) :
    B.leviEmbedding (Adeles F) (fun i => AdelicGL.ofInfinite F (B.size i) (m i)) =
      AdelicGL.ofInfinite F n (B.leviEmbedding (NumberField.InfiniteAdeleRing F) m) := by
  let x : AdelicBlockParabolic.FullLevi F B := fun i => AdelicGL.ofInfinite F (B.size i) (m i)
  have hi : AdelicBlockParabolic.leviInfinite F B x = m := by
    funext j
    exact AdelicGL.infinite_ofInfinite F (B.size j) (m j)
  have hf : AdelicBlockParabolic.leviFinite F B x = 1 := by
    funext j
    exact AdelicGL.finite_ofInfinite F (B.size j) (m j)
  apply AdelicGL.ext_infinite_finite F n
  · have h := congrArg Subtype.val (AdelicBlockParabolic.infinite_leviInParabolic F B x)
    change AdelicGL.infinite F n (B.leviEmbedding (Adeles F) x) =
      B.leviEmbedding (NumberField.InfiniteAdeleRing F) (AdelicBlockParabolic.leviInfinite F B x)
      at h
    rw [AdelicGL.infinite_ofInfinite, h, hi]
  · have h := congrArg Subtype.val (AdelicBlockParabolic.finite_leviInParabolic F B x)
    change AdelicGL.finite F n (B.leviEmbedding (Adeles F) x) =
      B.leviEmbedding (FiniteAdeles F) (AdelicBlockParabolic.leviFinite F B x) at h
    rw [AdelicGL.finite_ofInfinite, h, hf, map_one]

variable (F : Type) [Field F] [NumberField F] {n k : ℕ} (d : Fin k → ℕ)
  (hd : ∑ j, (d j + 1) = n)

/-- The archimedean standard compact subgroups of the blocks, placed as archimedean points in
the blocks of the adelic Levi subgroup of the block parabolic. -/
def blockCompactLevi :
    (∀ j, standardInfiniteCompact F (d j + 1)) →* FullLevi F (cuspidalDatumShape d hd) where
  toFun x j := AdelicGL.ofInfinite F (d j + 1) (x j).val
  map_one' := funext fun j => map_one (AdelicGL.ofInfinite F (d j + 1))
  map_mul' x y := funext fun j => map_mul (AdelicGL.ofInfinite F (d j + 1)) (x j).val (y j).val

theorem blockCompactLevi_apply (x : ∀ j, standardInfiniteCompact F (d j + 1)) (j : Fin k) :
    blockCompactLevi F d hd x j = AdelicGL.ofInfinite F (d j + 1) (x j).val := rfl

theorem continuous_blockCompactLevi : Continuous (blockCompactLevi F d hd) :=
  continuous_pi fun j => (AdelicGL.ofInfinite F (d j + 1)).continuous.comp
    (continuous_subtype_val.comp (continuous_apply j))

/-- The block compact points embed into the standard maximal compact subgroup of `GL_n(𝔸)`. -/
theorem leviEmbedding_blockCompactLevi_mem (x : ∀ j, standardInfiniteCompact F (d j + 1)) :
    (cuspidalDatumShape d hd).leviEmbedding (Adeles F) (blockCompactLevi F d hd x) ∈
      standardCompact F n := by
  have h := fullLeviEmbedding_ofInfinite (cuspidalDatumShape d hd) F (fun j => (x j).val)
  change (cuspidalDatumShape d hd).leviEmbedding (Adeles F)
    (fun j => AdelicGL.ofInfinite F ((cuspidalDatumShape d hd).size j) (x j).val) ∈ _
  rw [h, mem_standardCompact_iff, AdelicGL.infinite_ofInfinite, AdelicGL.finite_ofInfinite]
  exact ⟨leviEmbedding_mem_standardInfiniteCompact (cuspidalDatumShape d hd) F x, one_mem _⟩

/-- The half modulus of the block parabolic is trivial on the block compact points. -/
theorem leviHalfCharacter_blockCompactLevi (x : ∀ j, standardInfiniteCompact F (d j + 1)) :
    leviHalfCharacter F (cuspidalDatumShape d hd) (blockCompactLevi F d hd x) = 1 := by
  rw [← parabolicHalfCharacter_section]
  exact parabolicHalfCharacter_eq_one_of_mem_standardCompact (cuspidalDatumShape d hd) F _
    (leviEmbedding_blockCompactLevi_mem F d hd x)

end BlockCompact

section BlockCoefficients

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {n k : ℕ}
  (d : Fin k → ℕ) (hd : ∑ j, (d j + 1) = n) (S : ∀ j, CuspidalOperatorRealization F (d j))

omit [CompactSpace (AdeleQuotient F)] in
private theorem ofInfinite_mul_pair (s : ℕ) (x c : InfiniteAdelicGL F s) (b : FiniteAdelicGL F s) :
    AdelicGL.ofInfinite F s x * AdelicGL.pair F s c b =
      AdelicGL.ofFinite F s b * AdelicGL.ofInfinite F s (x * c) := by
  simp only [AdelicGL.ofInfinite_eq_pair, AdelicGL.ofFinite_eq_pair, AdelicGL.pair_mul, one_mul,
    mul_one]

/-- The product over the blocks of the values of block vectors at the blocks of a Levi point. -/
def blockCoefficientProduct (v : ∀ j, (S j).Space) : FullLevi F (cuspidalDatumShape d hd) → ℂ :=
  fun m => ∏ j, ContinuousRationalFunctions.evaluate F (d j + 1)
    ((S j).realization.toContinuous (v j)) (m j)

/-- The span of the products of block coefficients, which contains the Levi slices of the
sections of a cuspidal datum. -/
def blockCoefficientSpan : Submodule ℂ (FullLevi F (cuspidalDatumShape d hd) → ℂ) :=
  Submodule.span ℂ (Set.range (blockCoefficientProduct F d hd S))

theorem continuous_blockCoefficientProduct (v : ∀ j, (S j).Space) :
    Continuous (blockCoefficientProduct F d hd S v) :=
  continuous_finsetProd _ fun j _ =>
    (ContinuousRationalFunctions.continuous_evaluate F (d j + 1) _).comp (continuous_apply j)

theorem continuous_of_mem_blockCoefficientSpan {s : FullLevi F (cuspidalDatumShape d hd) → ℂ}
    (hs : s ∈ blockCoefficientSpan F d hd S) : Continuous s := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    exact continuous_blockCoefficientProduct F d hd S v
  | zero => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.const_smul a

/-- A finite-dimensional subspace of the span of products of block coefficients lies in the span
of the products of finitely many tuples of block vectors. -/
theorem exists_finset_le_span_blockCoefficientProduct
    (V : Submodule ℂ (FullLevi F (cuspidalDatumShape d hd) → ℂ)) [FiniteDimensional ℂ V]
    (hV : V ≤ blockCoefficientSpan F d hd S) :
    ∃ Z : Finset (∀ j, (S j).Space),
      V ≤ Submodule.span ℂ (blockCoefficientProduct F d hd S '' (Z : Set (∀ j, (S j).Space))) := by
  classical
  obtain ⟨W, hW⟩ := (Submodule.fg_iff_finiteDimensional V).mpr inferInstance
  have hZ : ∀ w ∈ W, ∃ Z : Finset (∀ j, (S j).Space),
      w ∈ Submodule.span ℂ (blockCoefficientProduct F d hd S '' (Z : Set (∀ j, (S j).Space))) := by
    intro w hw
    have hwV : w ∈ V := hW ▸ Submodule.subset_span hw
    obtain ⟨T, hT, hwT⟩ := Submodule.mem_span_finite_of_mem_span (hV hwV)
    rw [← Set.image_univ] at hT
    obtain ⟨Z, -, hZ⟩ := Finset.subset_set_image_iff.mp hT
    refine ⟨Z, ?_⟩
    rw [← Finset.coe_image, hZ]
    exact hwT
  choose! Zf hZf using hZ
  refine ⟨W.biUnion Zf, ?_⟩
  rw [← hW, Submodule.span_le]
  intro w hw
  exact Submodule.span_mono (Set.image_mono
    (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem Zf hw))) (hZf w hw)

/-- The average against a weight `β` on the product of the archimedean standard compact subgroups
of the blocks of the right translates `m ↦ s (m x l)` of a function `s` on the Levi subgroup. -/
def blockCompactAverage (β : C(∀ j, standardInfiniteCompact F (d j + 1), ℂ))
    (s : FullLevi F (cuspidalDatumShape d hd) → ℂ) (l : FullLevi F (cuspidalDatumShape d hd)) :
    FullLevi F (cuspidalDatumShape d hd) → ℂ :=
  fun m => ∫ x, β x * s (m * blockCompactLevi F d hd x * l) ∂Measure.pi fun j => μK (d j + 1)

omit [CompactSpace (AdeleQuotient F)] in
theorem integrable_blockCompactAverage (β : C(∀ j, standardInfiniteCompact F (d j + 1), ℂ))
    {s : FullLevi F (cuspidalDatumShape d hd) → ℂ} (hs : Continuous s)
    (m l : FullLevi F (cuspidalDatumShape d hd)) :
    Integrable (fun x => β x * s (m * blockCompactLevi F d hd x * l))
      (Measure.pi fun j => μK (d j + 1)) :=
  (β.continuous.mul (hs.comp ((continuous_const.mul
    (continuous_blockCompactLevi F d hd)).mul continuous_const))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [CompactSpace (AdeleQuotient F)] in
theorem blockCompactAverage_zero_left (s : FullLevi F (cuspidalDatumShape d hd) → ℂ)
    (l : FullLevi F (cuspidalDatumShape d hd)) : blockCompactAverage F d hd 0 s l = 0 := by
  funext m
  simp only [blockCompactAverage, ContinuousMap.zero_apply, zero_mul, integral_zero,
    Pi.zero_apply]

omit [CompactSpace (AdeleQuotient F)] in
theorem blockCompactAverage_add_left (β₁ β₂ : C(∀ j, standardInfiniteCompact F (d j + 1), ℂ))
    {s : FullLevi F (cuspidalDatumShape d hd) → ℂ} (hs : Continuous s)
    (l : FullLevi F (cuspidalDatumShape d hd)) :
    blockCompactAverage F d hd (β₁ + β₂) s l =
      blockCompactAverage F d hd β₁ s l + blockCompactAverage F d hd β₂ s l := by
  funext m
  simp only [blockCompactAverage, ContinuousMap.add_apply, add_mul, Pi.add_apply]
  exact integral_add (integrable_blockCompactAverage F d hd β₁ hs m l)
    (integrable_blockCompactAverage F d hd β₂ hs m l)

omit [CompactSpace (AdeleQuotient F)] in
theorem blockCompactAverage_smul_left (a : ℂ) (β : C(∀ j, standardInfiniteCompact F (d j + 1), ℂ))
    (s : FullLevi F (cuspidalDatumShape d hd) → ℂ) (l : FullLevi F (cuspidalDatumShape d hd)) :
    blockCompactAverage F d hd (a • β) s l = a • blockCompactAverage F d hd β s l := by
  funext m
  simp only [blockCompactAverage, ContinuousMap.smul_apply, smul_eq_mul, Pi.smul_apply, mul_assoc]
  exact integral_const_mul a _

omit [CompactSpace (AdeleQuotient F)] in
theorem blockCompactAverage_zero_right (β : C(∀ j, standardInfiniteCompact F (d j + 1), ℂ))
    (l : FullLevi F (cuspidalDatumShape d hd)) : blockCompactAverage F d hd β 0 l = 0 := by
  funext m
  simp only [blockCompactAverage, Pi.zero_apply, mul_zero, integral_zero]

omit [CompactSpace (AdeleQuotient F)] in
theorem blockCompactAverage_add_right (β : C(∀ j, standardInfiniteCompact F (d j + 1), ℂ))
    {s₁ s₂ : FullLevi F (cuspidalDatumShape d hd) → ℂ} (hs₁ : Continuous s₁)
    (hs₂ : Continuous s₂) (l : FullLevi F (cuspidalDatumShape d hd)) :
    blockCompactAverage F d hd β (s₁ + s₂) l =
      blockCompactAverage F d hd β s₁ l + blockCompactAverage F d hd β s₂ l := by
  funext m
  simp only [blockCompactAverage, Pi.add_apply, mul_add]
  exact integral_add (integrable_blockCompactAverage F d hd β hs₁ m l)
    (integrable_blockCompactAverage F d hd β hs₂ m l)

omit [CompactSpace (AdeleQuotient F)] in
theorem blockCompactAverage_smul_right (β : C(∀ j, standardInfiniteCompact F (d j + 1), ℂ))
    (a : ℂ) (s : FullLevi F (cuspidalDatumShape d hd) → ℂ)
    (l : FullLevi F (cuspidalDatumShape d hd)) :
    blockCompactAverage F d hd β (a • s) l = a • blockCompactAverage F d hd β s l := by
  funext m
  simp only [blockCompactAverage, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

set_option maxHeartbeats 1000000 in
/-- **Product averages of products of block coefficients.** For weights `u j` with
finite-dimensional left translation orbits, a finite set `Z` of tuples of block vectors and a
finite Levi point `b`, one finite-dimensional space of combinations of products of block
coefficients contains the product-weight averages of the products of the tuples in `Z`
translated on the right by `(c, b)`, for every archimedean Levi point `c`. -/
theorem exists_blockCompactAverage_productWeight_span
    (hS : ∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j))
    (Z : Finset (∀ j, (S j).Space)) (b : FiniteLevi F (cuspidalDatumShape d hd))
    (u : ∀ j, C(standardInfiniteCompact F (d j + 1), ℂ))
    (hu : ∀ j, u j ∈ (finiteWeights :
      StarSubalgebra ℂ C(standardInfiniteCompact F (d j + 1), ℂ))) :
    ∃ T : Submodule ℂ (FullLevi F (cuspidalDatumShape d hd) → ℂ), FiniteDimensional ℂ T ∧
      T ≤ blockCoefficientSpan F d hd S ∧
      ∀ f ∈ Z, ∀ c : ∀ j, InfiniteAdelicGL F (d j + 1),
        blockCompactAverage F d hd (productWeight u) (blockCoefficientProduct F d hd S f)
          (leviPair F (cuspidalDatumShape d hd) c b) ∈ T := by
  classical
  have hE : ∀ j (v : (S j).Space), ∃ E : Submodule ℂ (S j).Space, FiniteDimensional ℂ E ∧
      ∀ a : InfiniteAdelicGL F (d j + 1), ∃ v' ∈ E, ∀ g : AdelicGL F (d j + 1),
        ContinuousRationalFunctions.evaluate F (d j + 1) ((S j).realization.toContinuous v') g =
          ∫ κ, u j κ * ContinuousRationalFunctions.evaluate F (d j + 1)
            ((S j).realization.toContinuous v)
            (g * AdelicGL.ofInfinite F (d j + 1) (κ.val * a)) ∂(μK (d j + 1)) :=
    fun j v => exists_adelicTranslateSpan F (d j) (S j) (hS j) v (u j) (hu j)
  choose E hEfin hE using hE
  let Esup : ∀ j, Submodule ℂ (S j).Space := fun j => Z.sup fun f => E j (f j)
  have hEsup : ∀ j, FiniteDimensional ℂ (Esup j) := fun j => by
    have := hEfin
    exact Submodule.finiteDimensional_finset_sup _ _
  let L : ∀ j, Esup j →ₗ[ℂ] (FullLevi F (cuspidalDatumShape d hd) → ℂ) := fun j =>
    { toFun := fun e m => ContinuousRationalFunctions.evaluate F (d j + 1)
        ((S j).realization.toContinuous ((S j).realization.finiteRepresentation (b j) e.val))
        (m j)
      map_add' := fun e₁ e₂ => by
        funext m
        simp only [Submodule.coe_add, map_add, Pi.add_apply]
        rfl
      map_smul' := fun a e => by
        funext m
        simp only [Submodule.coe_smul, map_smul, Pi.smul_apply, RingHom.id_apply]
        rfl }
  let Φ : MultilinearMap ℂ (fun j => Esup j) (FullLevi F (cuspidalDatumShape d hd) → ℂ) :=
    (MultilinearMap.mkPiAlgebra ℂ (Fin k)
      (FullLevi F (cuspidalDatumShape d hd) → ℂ)).compLinearMap L
  have hΦ : ∀ e m, Φ e m = ∏ j, L j (e j) m := fun e m => by
    simp only [Φ, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      Finset.prod_apply]
  refine ⟨Submodule.span ℂ (Set.range Φ), finiteDimensional_span_range_multilinearMap Φ, ?_, ?_⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨e, rfl⟩
    refine Submodule.subset_span
      ⟨fun j => (S j).realization.finiteRepresentation (b j) (e j).val, ?_⟩
    funext m
    rw [hΦ]
    rfl
  intro f hf c
  choose v' hv'E hv' using fun j => hE j (f j) (c j)
  have hmem : ∀ j, v' j ∈ Esup j := fun j =>
    Finset.le_sup (f := fun f => E j (f j)) hf (hv'E j)
  suffices heq : blockCompactAverage F d hd (productWeight u) (blockCoefficientProduct F d hd S f)
      (leviPair F (cuspidalDatumShape d hd) c b) = Φ fun j => ⟨v' j, hmem j⟩ by
    rw [heq]
    exact Submodule.subset_span ⟨_, rfl⟩
  funext m
  let m' : ∀ j, AdelicGL F (d j + 1) := m
  rw [hΦ]
  have hpt : ∀ x : ∀ j, standardInfiniteCompact F (d j + 1),
      productWeight u x * blockCoefficientProduct F d hd S f
        (m * blockCompactLevi F d hd x * leviPair F (cuspidalDatumShape d hd) c b) =
      ∏ j, (u j (x j) * ContinuousRationalFunctions.evaluate F (d j + 1)
        ((S j).realization.toContinuous (f j))
        (m' j * AdelicGL.ofFinite F (d j + 1) (b j) *
          AdelicGL.ofInfinite F (d j + 1) ((x j).val * c j))) := by
    intro x
    rw [productWeight_apply, blockCoefficientProduct, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    change u j (x j) * ContinuousRationalFunctions.evaluate F (d j + 1)
        ((S j).realization.toContinuous (f j))
        (m' j * AdelicGL.ofInfinite F (d j + 1) (x j).val *
          AdelicGL.pair F (d j + 1) (c j) (b j)) = _
    have hg : m' j * AdelicGL.ofInfinite F (d j + 1) (x j).val *
        AdelicGL.pair F (d j + 1) (c j) (b j) = m' j * AdelicGL.ofFinite F (d j + 1) (b j) *
          AdelicGL.ofInfinite F (d j + 1) ((x j).val * c j) := by
      rw [mul_assoc, ofInfinite_mul_pair, ← mul_assoc]
    rw [hg]
  change ∫ x, productWeight u x * blockCoefficientProduct F d hd S f
      (m * blockCompactLevi F d hd x * leviPair F (cuspidalDatumShape d hd) c b)
      ∂Measure.pi (fun j => μK (d j + 1)) = _
  refine (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans ?_
  refine (integral_fintype_prod_eq_prod (fun j (y : standardInfiniteCompact F (d j + 1)) =>
    u j y * ContinuousRationalFunctions.evaluate F (d j + 1)
      ((S j).realization.toContinuous (f j))
      (m' j * AdelicGL.ofFinite F (d j + 1) (b j) *
        AdelicGL.ofInfinite F (d j + 1) (y.val * c j)))).trans ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  exact (hv' j (m' j * AdelicGL.ofFinite F (d j + 1) (b j))).symm

/-- **Product-weight averages of block coefficients.** Fix finitely many tuples `Z` of block
vectors, a finite Levi point `b` and a weight `β` in the span of products of weights with
finite-dimensional left translation orbits. One finite-dimensional space `T` of combinations of
products of block coefficients contains, for every combination `s` of the products of the
tuples in `Z` and every archimedean Levi point `c`, the average
`m ↦ ∫ β(x) s(m x (c, b)) dx` over the product of the archimedean standard compact subgroups of
the blocks. -/
theorem exists_blockCompactAverage_span
    (hS : ∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j))
    (Z : Finset (∀ j, (S j).Space)) (b : FiniteLevi F (cuspidalDatumShape d hd))
    (β : C(∀ j, standardInfiniteCompact F (d j + 1), ℂ))
    (hβ : β ∈ productWeightSpan fun j =>
      ((finiteWeights : StarSubalgebra ℂ C(standardInfiniteCompact F (d j + 1), ℂ)) :
        Set C(standardInfiniteCompact F (d j + 1), ℂ))) :
    ∃ T : Submodule ℂ (FullLevi F (cuspidalDatumShape d hd) → ℂ), FiniteDimensional ℂ T ∧
      T ≤ blockCoefficientSpan F d hd S ∧
      ∀ s ∈ Submodule.span ℂ (blockCoefficientProduct F d hd S '' (Z : Set (∀ j, (S j).Space))),
        ∀ c : ∀ j, InfiniteAdelicGL F (d j + 1),
          blockCompactAverage F d hd β s (leviPair F (cuspidalDatumShape d hd) c b) ∈ T := by
  classical
  have hspan_le : Submodule.span ℂ
      (blockCoefficientProduct F d hd S '' (Z : Set (∀ j, (S j).Space))) ≤
      blockCoefficientSpan F d hd S :=
    Submodule.span_mono (Set.image_subset_range _ _)
  unfold productWeightSpan at hβ
  induction hβ using Submodule.span_induction with
  | mem β hβ =>
    obtain ⟨u, hu, rfl⟩ := hβ
    obtain ⟨T, hT, hTS, hgen⟩ :=
      exists_blockCompactAverage_productWeight_span F d hd S hS Z b u hu
    refine ⟨T, hT, hTS, fun s hs c => ?_⟩
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨f, hf, rfl⟩ := hs
      exact hgen f hf c
    | zero =>
      rw [blockCompactAverage_zero_right]
      exact Submodule.zero_mem _
    | add s₁ s₂ hs₁ hs₂ h₁ h₂ =>
      rw [blockCompactAverage_add_right F d hd _
        (continuous_of_mem_blockCoefficientSpan F d hd S (hspan_le hs₁))
        (continuous_of_mem_blockCoefficientSpan F d hd S (hspan_le hs₂))]
      exact Submodule.add_mem _ h₁ h₂
    | smul a s _ h =>
      rw [blockCompactAverage_smul_right]
      exact Submodule.smul_mem _ a h
  | zero =>
    refine ⟨⊥, inferInstance, bot_le, fun s _ c => ?_⟩
    rw [blockCompactAverage_zero_left]
    exact Submodule.zero_mem _
  | add β₁ β₂ _ _ h₁ h₂ =>
    obtain ⟨T₁, hT₁, hT₁S, h₁⟩ := h₁
    obtain ⟨T₂, hT₂, hT₂S, h₂⟩ := h₂
    refine ⟨T₁ ⊔ T₂, inferInstance, sup_le hT₁S hT₂S, fun s hs c => ?_⟩
    rw [blockCompactAverage_add_left F d hd β₁ β₂
      (continuous_of_mem_blockCoefficientSpan F d hd S (hspan_le hs))]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (h₁ s hs c))
      (Submodule.mem_sup_right (h₂ s hs c))
  | smul a β _ h =>
    obtain ⟨T, hT, hTS, h⟩ := h
    refine ⟨T, hT, hTS, fun s hs c => ?_⟩
    rw [blockCompactAverage_smul_left]
    exact Submodule.smul_mem _ a (h s hs c)

/-- **Block compact averages of block coefficients.** For cuspidal realizations `S j` trivial
on the split centres, finitely many tuples `Z` of block vectors, a finite Levi point `b` and a
weight `β` in the span of products of weights with finite-dimensional left translation orbits on
the archimedean standard compact subgroups of the blocks, one finite-dimensional subspace of the
span of products of block coefficients contains `blockCompactAverage β s (c, b)` for every
combination `s` of the products of the tuples in `Z` and every archimedean Levi point `c`. -/
def BlockCompactAverageSpanStatement : Prop :=
  (∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j)) →
    ∀ (Z : Finset (∀ j, (S j).Space)) (b : FiniteLevi F (cuspidalDatumShape d hd))
      (β : C(∀ j, standardInfiniteCompact F (d j + 1), ℂ)),
      β ∈ (productWeightSpan fun j =>
        ((finiteWeights : StarSubalgebra ℂ C(standardInfiniteCompact F (d j + 1), ℂ)) :
          Set C(standardInfiniteCompact F (d j + 1), ℂ))) →
      ∃ T : Submodule ℂ (FullLevi F (cuspidalDatumShape d hd) → ℂ), FiniteDimensional ℂ T ∧
        T ≤ blockCoefficientSpan F d hd S ∧
        ∀ s ∈ Submodule.span ℂ
          (blockCoefficientProduct F d hd S '' (Z : Set (∀ j, (S j).Space))),
          ∀ c : ∀ j, InfiniteAdelicGL F (d j + 1),
            blockCompactAverage F d hd β s (leviPair F (cuspidalDatumShape d hd) c b) ∈ T

theorem blockCompactAverageSpan : BlockCompactAverageSpanStatement F d hd S :=
  fun hS Z b β hβ => exists_blockCompactAverage_span F d hd S hS Z b β hβ

end BlockCoefficients

end Langlands.Automorphic.DiscreteHeckeIsolation
