import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetCutoff
import Langlands.Global.Factors.CuspidalPairSchemeAutomorphy
import Langlands.Global.AdelicBlockSmoothScalarSections
import Langlands.Global.ArchimedeanSmoothDifferential

/-! # Global sections from cut-off compact data

The cut-off compact datum of a continuous archimedean datum and two cusp forms is a compact
picture of a scalar section induced from the cuspidal pair; these sections are right invariant
under the level, transform under the archimedean compact group through the datum, and are smooth
for finite data. See the paired Markdown. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000

universe u

open scoped Classical Matrix.Norms.Operator ContDiff Topology

namespace Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet

open MeasureTheory NumberField AdelicBlockParabolic Automorphic FiniteAdelicGL
  AdelicBlockScalarSections AdelicBlockDeterminantCharacter

variable {F : Type u} [Field F] [NumberField F]

private local instance (m : ℕ) : AddCommGroup (RationalInvariantFunctions F m) :=
  Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (ContinuousRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (AutomorphicForms F m) := Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (StableAutomorphicFunctions F m) :=
  Submodule.addCommGroup _
private local instance {n : ℕ} (S : OperatorRealization F n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

variable [CompactSpace (AdeleQuotient F)] {r t : ℕ}
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}

/-- The span of the products of cusp forms of `T` and of the dual realization of `T'` spherical
outside `S`, as in `IsSphericalSectionOutside`. -/
abbrev sphericalPairSpan (T : CuspidalOperatorRealization F r) (T' : CuspidalOperatorRealization F t)
    (S : Finset (FinitePlace F)) : Submodule ℂ (FullLevi F (blockShape r t) → ℂ) :=
  Submodule.span ℂ (Set.range fun v : {x : T.Space // RankinSelbergGlobal.IsSphericalOutside F T S x} ×
      {y : (dualRealization T').Space //
        RankinSelbergGlobal.IsSphericalOutside F (dualRealization T') S y} =>
    fun m : FullLevi F (blockShape r t) =>
      ContinuousRationalFunctions.evaluate F (r + 1) (T.realization.toContinuous v.1.1)
        (m (0 : Fin 2)) *
      ContinuousRationalFunctions.evaluate F (t + 1)
        ((dualRealization T').realization.toContinuous v.2.1) (m (1 : Fin 2)))

/-- The span of the products of cusp forms of `T` and of the dual realization of `T'`, as in
`IsSection`. -/
abbrev pairSpan (T : CuspidalOperatorRealization F r) (T' : CuspidalOperatorRealization F t) :
    Submodule ℂ (FullLevi F (blockShape r t) → ℂ) :=
  Submodule.span ℂ (Set.range fun v : T.Space × (dualRealization T').Space =>
    fun m : FullLevi F (blockShape r t) =>
      ContinuousRationalFunctions.evaluate F (r + 1) (T.realization.toContinuous v.1)
        (m (0 : Fin 2)) *
      ContinuousRationalFunctions.evaluate F (t + 1)
        ((dualRealization T').realization.toContinuous v.2) (m (1 : Fin 2)))

theorem pairFunction_mem_pairSpan (x : T.Space) (y : (dualRealization T').Space) :
    pairFunction T (dualRealization T') x y ∈ pairSpan T T' :=
  Submodule.subset_span ⟨(x, y), rfl⟩

theorem pairFunction_mem_sphericalPairSpan {S : Finset (FinitePlace F)} {x : T.Space}
    {y : (dualRealization T').Space} (hx : RankinSelbergGlobal.IsSphericalOutside F T S x)
    (hy : RankinSelbergGlobal.IsSphericalOutside F (dualRealization T') S y) :
    pairFunction T (dualRealization T') x y ∈ sphericalPairSpan T T' S :=
  Submodule.subset_span ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩

variable {J : OpenSubgroup (FiniteAdelicGL F (r + t + 2))} {x : T.Space}
  {y : (dualRealization T').Space}

theorem cutoffDatum_mem_sphericalPairSpan (hJ : IsCutoffLevel J x y)
    {a : InfiniteAdelicGL F (r + t + 2) → ℂ} (ha : Continuous a) {S : Finset (FinitePlace F)}
    (hx : RankinSelbergGlobal.IsSphericalOutside F T S x)
    (hy : RankinSelbergGlobal.IsSphericalOutside F (dualRealization T') S y)
    (k : PrimitiveAdelicHeight.standardCompact F (r + t + 2)) :
    cutoffDatum J a x y k ∈ sphericalPairSpan T T' S := by
  obtain ⟨ι, _, c, ξ₁, ξ₂, h₁, h₂, heq⟩ := cutoffDatum_expand hJ ha k
  have e : cutoffDatum J a x y k = ∑ i, c i • pairFunction T (dualRealization T') (ξ₁ i) (ξ₂ i) := by
    funext m
    rw [heq m, Finset.sum_apply]
    rfl
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (pairFunction_mem_sphericalPairSpan (h₁ S hx i) (h₂ S hy i))

theorem cutoffDatum_mem_pairSpan (hJ : IsCutoffLevel J x y)
    {a : InfiniteAdelicGL F (r + t + 2) → ℂ} (ha : Continuous a)
    (k : PrimitiveAdelicHeight.standardCompact F (r + t + 2)) :
    cutoffDatum J a x y k ∈ pairSpan T T' := by
  obtain ⟨ι, _, c, ξ₁, ξ₂, -, -, heq⟩ := cutoffDatum_expand hJ ha k
  have e : cutoffDatum J a x y k = ∑ i, c i • pairFunction T (dualRealization T') (ξ₁ i) (ξ₂ i) := by
    funext m
    rw [heq m, Finset.sum_apply]
    rfl
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (pairFunction_mem_pairSpan _ _)

/-- The cut-off compact datum is a compact picture of a realized scalar section. -/
theorem cutoffDatum_mem_compactSections (hJ : IsCutoffLevel J x y)
    {a : InfiniteAdelicGL F (r + t + 2) → ℂ} (ha : Continuous a) :
    cutoffDatum J a x y ∈ CompactSections F (blockShape r t)
      (coefficientValues F (blockShape r t) (blockRealizations T T')) := by
  refine ⟨fun k => pairCoefficients_le_coefficientValues T T' (cutoffDatum_mem_pairSpan hJ ha k),
    fun p hp k m => ?_⟩
  rw [parabolicHalfCharacter_eq_one_of_mem_standardCompact (blockShape r t) F p hp, Units.val_one,
    one_mul]
  exact cutoffDatum_mul hJ p hp k m

/-- The scalar section of the cut-off compact datum. -/
def cutoffSection (hJ : IsCutoffLevel J x y) {a : InfiniteAdelicGL F (r + t + 2) → ℂ}
    (ha : Continuous a) :
    RealizedSections F (blockShape r t) (blockRealizations T T') :=
  extend F (blockShape r t) _ ⟨cutoffDatum J a x y, cutoffDatum_mem_compactSections hJ ha⟩

theorem cutoffSection_apply_mul (hJ : IsCutoffLevel J x y)
    {a : InfiniteAdelicGL F (r + t + 2) → ℂ} (ha : Continuous a) (p : Full F (blockShape r t))
    (k : PrimitiveAdelicHeight.standardCompact F (r + t + 2)) :
    (cutoffSection hJ ha).val (p.val * k.val) =
      (parabolicHalfCharacter F (blockShape r t) p : ℂ) *
        cutoffDatum J a x y k ((blockShape r t).leviProjection (Adeles F) p) :=
  extend_apply_mul F (blockShape r t) _ _ p k

theorem normalizedSlice_cutoffSection (hJ : IsCutoffLevel J x y)
    {a : InfiniteAdelicGL F (r + t + 2) → ℂ} (ha : Continuous a)
    (k : PrimitiveAdelicHeight.standardCompact F (r + t + 2)) :
    normalizedSlice F (blockShape r t) (cutoffSection hJ ha).val k = cutoffDatum J a x y k := by
  have h := congrArg (fun Φ : CompactSections F (blockShape r t)
      (coefficientValues F (blockShape r t) (blockRealizations T T')) => Φ.val k)
    ((compactPictureEquiv F (blockShape r t) _).right_inv
      ⟨cutoffDatum J a x y, cutoffDatum_mem_compactSections hJ ha⟩)
  exact h

section Translates

variable (hJK : (J : Subgroup (FiniteAdelicGL F (r + t + 2))) ≤ (standardIntegral F (r + t + 2)).toSubgroup)

include hJK in
theorem cutoffSection_mul_ofFinite (hJ : IsCutoffLevel J x y)
    {a : InfiniteAdelicGL F (r + t + 2) → ℂ} (ha : Continuous a)
    {j : FiniteAdelicGL F (r + t + 2)} (hj : j ∈ J) (g : AdelicGL F (r + t + 2)) :
    (cutoffSection hJ ha).val (g * AdelicGL.ofFinite F (r + t + 2) j) = (cutoffSection hJ ha).val g := by
  obtain ⟨p, k, rfl⟩ := exists_parabolic_mul_standardCompact F (blockShape r t) g
  have hk := (PrimitiveAdelicHeight.mem_standardCompact_iff F (r + t + 2) k.val).mp k.property
  have hk' : k.val * AdelicGL.ofFinite F (r + t + 2) j ∈
      PrimitiveAdelicHeight.standardCompact F (r + t + 2) := by
    rw [PrimitiveAdelicHeight.mem_standardCompact_iff, map_mul, map_mul, AdelicGL.ofFinite_eq_pair,
      AdelicGL.infinite_pair, AdelicGL.finite_pair, mul_one]
    exact ⟨hk.1, (standardIntegral F _).mul_mem hk.2 (hJK hj)⟩
  have e : p.val * k.val * AdelicGL.ofFinite F (r + t + 2) j =
      p.val * (⟨_, hk'⟩ : PrimitiveAdelicHeight.standardCompact F (r + t + 2)).val := mul_assoc _ _ _
  rw [e, cutoffSection_apply_mul, cutoffSection_apply_mul, cutoffDatum_mul_ofFinite hJ k hj hk']

theorem cutoffSection_mul_ofInfinite (hJ : IsCutoffLevel J x y)
    {a : InfiniteAdelicGL F (r + t + 2) → ℂ} (ha : Continuous a)
    (h : standardInfiniteCompact F (r + t + 2))
    (ha' : Continuous (fun X => a (X * h.val)))
    (g : AdelicGL F (r + t + 2)) :
    (cutoffSection hJ ha).val (g * AdelicGL.ofInfinite F (r + t + 2) h.val) =
      (cutoffSection hJ ha').val g := by
  obtain ⟨p, k, rfl⟩ := exists_parabolic_mul_standardCompact F (blockShape r t) g
  have hk := (PrimitiveAdelicHeight.mem_standardCompact_iff F (r + t + 2) k.val).mp k.property
  have hk' : k.val * AdelicGL.ofInfinite F (r + t + 2) h.val ∈
      PrimitiveAdelicHeight.standardCompact F (r + t + 2) := by
    rw [PrimitiveAdelicHeight.mem_standardCompact_iff, map_mul, map_mul, AdelicGL.ofInfinite_eq_pair,
      AdelicGL.infinite_pair, AdelicGL.finite_pair, mul_one]
    exact ⟨(standardInfiniteCompact F _).mul_mem hk.1 h.property, hk.2⟩
  have e : p.val * k.val * AdelicGL.ofInfinite F (r + t + 2) h.val =
      p.val * (⟨_, hk'⟩ : PrimitiveAdelicHeight.standardCompact F (r + t + 2)).val := mul_assoc _ _ _
  rw [e, cutoffSection_apply_mul, cutoffSection_apply_mul, cutoffDatum_mul_ofInfinite hJ k h hk']

theorem cutoffSection_sum (hJ : IsCutoffLevel J x y) {n : ℕ}
    (b : Fin n → InfiniteAdelicGL F (r + t + 2) → ℂ) (hb : ∀ i, Continuous (b i)) (c : Fin n → ℂ)
    {a : InfiniteAdelicGL F (r + t + 2) → ℂ} (ha : Continuous a)
    (hab : a = fun X => ∑ i, c i * b i X) (g : AdelicGL F (r + t + 2)) :
    (cutoffSection hJ ha).val g = ∑ i, c i * (cutoffSection hJ (hb i)).val g := by
  obtain ⟨p, k, rfl⟩ := exists_parabolic_mul_standardCompact F (blockShape r t) g
  simp only [cutoffSection_apply_mul]
  subst hab
  rw [cutoffDatum_sum hJ b hb c, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The archimedean compact translates of the cut-off section of a finite compact datum span a
finite-dimensional space. -/
theorem finiteDimensional_span_cutoffSection_infinite (hJ : IsCutoffLevel J x y)
    {a : InfiniteAdelicGL F (r + t + 2) → ℂ} (ha : IsFiniteCompactDatum a) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      fun h : standardInfiniteCompact F (r + t + 2) =>
        fun g => (cutoffSection hJ ha.continuous).val
          (g * AdelicGL.ofInfinite F (r + t + 2) h.val))) := by
  obtain ⟨V, hfin, haV, hsmooth, hright⟩ := id ha
  haveI := hfin
  let bV := Module.finBasis ℂ V
  have hb : ∀ j, Continuous (bV j).val := fun j => ArchimedeanGL.continuous F _ ⟨_, hsmooth _ (bV j).property⟩
  haveI : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun j =>
      (cutoffSection hJ (hb j)).val)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range fun j =>
    (cutoffSection hJ (hb j)).val)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨h, rfl⟩
  have ha'V : (fun X => a (X * h.val)) ∈ V := hright a haV h
  let a' : V := ⟨_, ha'V⟩
  have ha' : Continuous (fun X => a (X * h.val)) := ArchimedeanGL.continuous F _ ⟨_, hsmooth _ ha'V⟩
  have hexp : (fun X => a (X * h.val)) = fun X => ∑ j, bV.repr a' j * (bV j).val X := by
    funext X
    have := congrArg (fun w : V => w.val X) (bV.sum_repr a')
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at this
    exact this.symm
  have e : (fun g => (cutoffSection hJ ha.continuous).val
      (g * AdelicGL.ofInfinite F (r + t + 2) h.val)) =
      ∑ j, bV.repr a' j • (cutoffSection hJ (hb j)).val := by
    funext g
    rw [cutoffSection_mul_ofInfinite hJ _ h ha' g, cutoffSection_sum hJ _ hb _ ha' hexp g]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  beta_reduce
  rw [e]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

include hJK in
theorem cutoffSection_mem_finiteSmooth (hJ : IsCutoffLevel J x y)
    {a : InfiniteAdelicGL F (r + t + 2) → ℂ} (ha : Continuous a) :
    cutoffSection hJ ha ∈
      FiniteSmoothRealizedSections F (blockShape r t) (blockRealizations T T') := by
  refine ⟨J, fun j => ?_⟩
  apply Subtype.ext
  funext g
  exact cutoffSection_mul_ofFinite hJK hJ ha j.property g

local instance cutoffFiniteSmoothAddCommGroup :
    AddCommGroup (FiniteSmoothRealizedSections F (blockShape r t) (blockRealizations T T')) :=
  Submodule.addCommGroup _

include hJK in
theorem cutoffSection_isFiniteVector (hJ : IsCutoffLevel J x y)
    {a : InfiniteAdelicGL F (r + t + 2) → ℂ} (ha : IsFiniteCompactDatum a) :
    FiniteVectors.IsFiniteVector
      (finiteSmoothCompactAction F (blockShape r t) (blockRealizations T T'))
      ⟨cutoffSection hJ ha.continuous, cutoffSection_mem_finiteSmooth hJK hJ ha.continuous⟩ := by
  have hfin := finiteDimensional_span_cutoffSection_infinite hJ ha
  let incl : FiniteSmoothRealizedSections F (blockShape r t) (blockRealizations T T') →ₗ[ℂ]
      (AdelicGL F (r + t + 2) → ℂ) :=
    (RealizedSections F (blockShape r t) (blockRealizations T T')).subtype.comp
      (FiniteSmoothRealizedSections F (blockShape r t) (blockRealizations T T')).subtype
  have hincl : Function.Injective incl := Subtype.val_injective.comp Subtype.val_injective
  have hle : (FiniteVectors.orbitSpan
      (finiteSmoothCompactAction F (blockShape r t) (blockRealizations T T'))
      ⟨cutoffSection hJ ha.continuous, cutoffSection_mem_finiteSmooth hJK hJ ha.continuous⟩).map
        incl ≤
      Submodule.span ℂ (Set.range fun h : standardInfiniteCompact F (r + t + 2) =>
        fun g => (cutoffSection hJ ha.continuous).val
          (g * AdelicGL.ofInfinite F (r + t + 2) h.val)) := by
    rw [FiniteVectors.orbitSpan, Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨k, rfl⟩
  have : FiniteDimensional ℂ ((FiniteVectors.orbitSpan
      (finiteSmoothCompactAction F (blockShape r t) (blockRealizations T T'))
      ⟨cutoffSection hJ ha.continuous, cutoffSection_mem_finiteSmooth hJK hJ ha.continuous⟩).map
        incl) := Submodule.finiteDimensional_of_le hle
  exact Module.Finite.equiv (Submodule.equivMapOfInjective incl hincl _).symm

theorem hasSmoothCompactSlices_cutoffSection (hJ : IsCutoffLevel J x y)
    {a : InfiniteAdelicGL F (r + t + 2) → ℂ} (ha : IsFiniteCompactDatum a) :
    HasSmoothCompactSlices F (blockShape r t) (blockRealizations T T')
      (cutoffSection hJ ha.continuous) := by
  intro k l m
  obtain ⟨φ, hφ⟩ := cutoffDatum_smooth hJ ha l m
  refine ⟨ArchimedeanGL.coordinateExtension F _ φ,
    ArchimedeanGL.coordinateExtension_contDiffAt F _ φ (archimedeanGLCoordinates F _ k.val),
    Filter.Eventually.of_forall fun X h hX => ?_⟩
  rw [← hX, compactMatrix, ArchimedeanGL.coordinateExtension_apply,
    ContinuousMulEquiv.symm_apply_apply, hφ h, normalizedSlice_cutoffSection]

include hJK in
theorem cutoffSection_smooth (hJ : IsCutoffLevel J x y)
    {a : InfiniteAdelicGL F (r + t + 2) → ℂ} (ha : IsFiniteCompactDatum a)
    (d : FiniteAdelicGL F (r + t + 2)) :
    (fun g => (cutoffSection hJ ha.continuous).val (AdelicGL.pair F (r + t + 2) g d)) ∈
      ArchimedeanGL.smoothFunctions F (r + t + 2) :=
  infiniteSlice_mem_smoothFunctions F (blockShape r t) (blockRealizations T T')
    ⟨⟨cutoffSection hJ ha.continuous, cutoffSection_mem_finiteSmooth hJK hJ ha.continuous⟩,
      cutoffSection_isFiniteVector hJK hJ ha⟩
    (hasSmoothCompactSlices_cutoffSection hJ ha) d

include hJK in
/-- The cut-off section of a finite compact datum is a section of the cuspidal pair. -/
theorem isSection_cutoffSection (hJ : IsCutoffLevel J x y)
    {a : InfiniteAdelicGL F (r + t + 2) → ℂ} (ha : IsFiniteCompactDatum a) :
    IsSection T T' (cutoffSection hJ ha.continuous).val := by
  refine ⟨cutoffSection_smooth hJK hJ ha,
    ⟨J, fun j g => cutoffSection_mul_ofFinite hJK hJ ha.continuous j.property g⟩, ?_,
    fun n g => ?_, fun k => ?_⟩
  · exact finiteDimensional_span_compact_of_infinite (r + t + 2) _ J
      (fun j hj g => cutoffSection_mul_ofFinite hJK hJ ha.continuous hj g)
      (finiteDimensional_span_cutoffSection_infinite hJ ha)
  · obtain ⟨u, hu, e⟩ := Subgroup.mem_map.mp n.property
    have := (cutoffSection hJ ha.continuous).property.1 ⟨u, hu⟩ g
    rw [← e]
    exact this
  · change normalizedSlice F (blockShape r t) (cutoffSection hJ ha.continuous).val k ∈
      pairSpan T T'
    rw [normalizedSlice_cutoffSection]
    exact cutoffDatum_mem_pairSpan hJ ha.continuous k

include hJK in
/-- The cut-off section of cusp forms spherical outside `S`, for a level containing
`GL(𝒪_v)` at every finite place `v ∉ S`, is a section spherical outside `S`. -/
theorem isSphericalSectionOutside_cutoffSection (hJ : IsCutoffLevel J x y)
    {a : InfiniteAdelicGL F (r + t + 2) → ℂ} (ha : Continuous a) {S : Finset (FinitePlace F)}
    (hJS : ∀ v ∉ S, ∀ k ∈ localIntegral F (r + t + 2) v, localInclusion F (r + t + 2) v k ∈ J)
    (hx : RankinSelbergGlobal.IsSphericalOutside F T S x)
    (hy : RankinSelbergGlobal.IsSphericalOutside F (dualRealization T') S y) :
    IsSphericalSectionOutside T T' S (cutoffSection hJ ha).val := by
  refine ⟨fun v hv k hk g => cutoffSection_mul_ofFinite hJK hJ ha (hJS v hv k hk) g, fun k => ?_⟩
  change normalizedSlice F (blockShape r t) (cutoffSection hJ ha).val k ∈ sphericalPairSpan T T' S
  rw [normalizedSlice_cutoffSection]
  exact cutoffDatum_mem_sphericalPairSpan hJ ha hx hy k

end Translates

end Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet
