import Langlands.TraceFormula.BaseChangeGlobalizationTensor
import Langlands.BaseChange.CyclicInductionSmoothArchimedeanMatching
import Langlands.TraceFormula.InfiniteWeilFactorSmoothing
import Langlands.TraceFormula.PositiveSymmetricSmoothKernel
import Langlands.Global.ArchimedeanConvolution
import Langlands.Geometry.Manifold.LinearLieGroup.FiniteDimensionalUnitHomSmooth

/-! # Positive matched archimedean kernels for cyclic automorphic induction -/

noncomputable section

open MeasureTheory
open scoped CompactlySupported ContDiff Manifold Matrix.Norms.Operator

-- The matrix norm and product topology are definitionally compatible, but
-- resolving the units charts needs reduction through the normed-ring instances.
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace Langlands.Global

open NumberField

section Smooth

open scoped Classical

variable (K : Type u) [Field K] [NumberField K] (n : ℕ)

/-- A function on `GL_n(K_∞)` that factors through a continuous homomorphism into the
units of a finite-dimensional real Banach algebra, followed by a function that is
smooth on the units, is smooth. -/
theorem mem_smoothFunctions_of_unitHom {A : Type w} [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] [CompleteSpace A]
    (ρ : InfiniteAdelicGL K n →* Aˣ) (hρ : Continuous ρ) (F : A → ℂ)
    (hF : ContDiffOn ℝ ∞ F {x | IsUnit x}) :
    (fun g => F (ρ g)) ∈ ArchimedeanGL.smoothFunctions K n := by
  let : CompleteSpace (ArchimedeanMatrix K n) :=
    inferInstanceAs (CompleteSpace
      (Fin n → Fin n → NumberField.mixedEmbedding.mixedSpace K))
  have : LocallyCompactSpace (ArchimedeanMatrix K n) :=
    inferInstanceAs (LocallyCompactSpace
      (Fin n → Fin n → NumberField.mixedEmbedding.mixedSpace K))
  change ContMDiff 𝓘(ℝ, ArchimedeanMatrix K n) 𝓘(ℝ, ℂ) ∞
    (fun x : ArchimedeanGL K n => F (ρ ((archimedeanGLCoordinates K n).symm x)))
  let ρ' : ArchimedeanGL K n →* Aˣ :=
    ρ.comp (archimedeanGLCoordinates K n).symm.toMulEquiv.toMonoidHom
  have hρ' : Continuous ρ' := hρ.comp (archimedeanGLCoordinates K n).symm.continuous
  let : MeasurableSpace (ArchimedeanGL K n) := borel _
  have : BorelSpace (ArchimedeanGL K n) := ⟨rfl⟩
  have : LocallyCompactSpace (ArchimedeanGL K n) :=
    (Units.isOpenEmbedding_val (R := ArchimedeanMatrix K n)).locallyCompactSpace
  have hs := LinearLieGroup.finiteDimensionalUnitHomSmooth (ArchimedeanMatrix K n)
    (ArchimedeanGL K n) A Measure.haar ρ' hρ'
  exact (contMDiffOn_iff_contDiffOn.mpr hF).comp_contMDiff (Units.contMDiff_val.comp hs)
    fun x => Units.isUnit _

/-- Finite products of smooth functions on `GL_n(K_∞)` are smooth. -/
theorem prod_mem_smoothFunctions {ι : Type*} (s : Finset ι)
    (f : ι → InfiniteAdelicGL K n → ℂ) (hf : ∀ i ∈ s, f i ∈ ArchimedeanGL.smoothFunctions K n) :
    (fun g => ∏ i ∈ s, f i g) ∈ ArchimedeanGL.smoothFunctions K n := by
  let : CompleteSpace (ArchimedeanMatrix K n) :=
    inferInstanceAs (CompleteSpace
      (Fin n → Fin n → NumberField.mixedEmbedding.mixedSpace K))
  change ContMDiff 𝓘(ℝ, ArchimedeanMatrix K n) 𝓘(ℝ, ℂ) ∞
    (fun x : ArchimedeanGL K n => ∏ i ∈ s, f i ((archimedeanGLCoordinates K n).symm x))
  induction s using Finset.induction_on with
  | empty => simpa using contMDiff_const
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    have h1 : ContMDiff 𝓘(ℝ, ArchimedeanMatrix K n) 𝓘(ℝ, ℂ) ∞
        (fun x : ArchimedeanGL K n => f j ((archimedeanGLCoordinates K n).symm x)) :=
      hf j (Finset.mem_insert_self j s)
    exact ((ContinuousLinearMap.mul ℝ ℂ).isBoundedBilinearMap.contDiff.contMDiff).comp
      (h1.prodMk_space (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

end Smooth

end Langlands.Global

namespace Langlands.BaseChange

open NumberField Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.TraceFormula
open scoped NumberField.LiesOver InfiniteExtension

section Coordinates

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (m : ℕ)

/-- The component of an element of `GL_m(L_∞)` at the infinite places of `L` above an
infinite place `v` of `K`, read in `GL_m(K_v ⊗_K L)`. -/
def infiniteLocalGL (v : NumberField.InfinitePlace K) :
    InfiniteAdelicGL L m →* GeneralLinear m (LocalBaseChangeAlgebra K L (.inl v)) :=
  (infiniteWeilMatrixCoordinates K L v m).symm.toMulEquiv.toMonoidHom.comp
    ((MonoidHom.pi fun q : InfinitePlacesAbove L v =>
      Pi.evalMonoidHom (fun w : NumberField.InfinitePlace L => GeneralLinear m w.Completion) q.1).comp
      (Langlands.TraceFormula.infiniteAdelicGLCoordinates L m).toMulEquiv.toMonoidHom)

theorem continuous_infiniteLocalGL (v : NumberField.InfinitePlace K) :
    Continuous (infiniteLocalGL K L m v) :=
  (infiniteWeilMatrixCoordinates K L v m).symm.continuous.comp
    (continuous_pi fun q => (continuous_apply q.1).comp (Langlands.TraceFormula.infiniteAdelicGLCoordinates L m).continuous)

theorem infiniteWeilMatrixCoordinates_infiniteLocalGL (v : NumberField.InfinitePlace K)
    (g : InfiniteAdelicGL L m) (q : InfinitePlacesAbove L v) :
    infiniteWeilMatrixCoordinates K L v m (infiniteLocalGL K L m v g) q =
      Langlands.TraceFormula.infiniteAdelicGLCoordinates L m g q.1 := by
  change infiniteWeilMatrixCoordinates K L v m
    ((infiniteWeilMatrixCoordinates K L v m).symm _) q = _
  rw [ContinuousMulEquiv.apply_symm_apply]
  rfl

/-- Elements of `GL_m(L_∞)` whose components above every infinite place `v` of `K` lie
in compact sets `C v` form a relatively compact set. -/
theorem exists_isCompact_infiniteLocalGL
    (C : ∀ v : NumberField.InfinitePlace K, Set (GeneralLinear m (LocalBaseChangeAlgebra K L (.inl v))))
    (hC : ∀ v, IsCompact (C v)) :
    ∃ D : Set (InfiniteAdelicGL L m), IsCompact D ∧
      ∀ g, (∀ v, infiniteLocalGL K L m v g ∈ C v) → g ∈ D := by
  let res (w : NumberField.InfinitePlace L) : NumberField.InfinitePlace K := w.comap (algebraMap K L)
  have hlies (w : NumberField.InfinitePlace L) : w.LiesOver (res w) := ⟨rfl⟩
  let D' : ∀ w : NumberField.InfinitePlace L, Set (GeneralLinear m w.Completion) := fun w =>
    (fun x => infiniteWeilMatrixCoordinates K L (res w) m x ⟨w, hlies w⟩) '' C (res w)
  refine ⟨(Langlands.TraceFormula.infiniteAdelicGLCoordinates L m).symm '' Set.univ.pi D', ?_, ?_⟩
  · have h1 : IsCompact (Set.univ.pi D') := isCompact_univ_pi fun w => (hC (res w)).image
      ((continuous_apply (⟨w, hlies w⟩ : InfinitePlacesAbove L (res w))).comp
        (infiniteWeilMatrixCoordinates K L (res w) m).continuous)
    exact h1.image (map_continuous (Langlands.TraceFormula.infiniteAdelicGLCoordinates L m).symm)
  · intro g hg
    refine ⟨Langlands.TraceFormula.infiniteAdelicGLCoordinates L m g, fun w _ => ⟨_, hg (res w), ?_⟩,
      ContinuousMulEquiv.symm_apply_apply _ _⟩
    exact infiniteWeilMatrixCoordinates_infiniteLocalGL K L m _ g ⟨w, hlies w⟩

/-- The product over the infinite places `v` of `K` of local functions on
`GL_m(K_v ⊗_K L)`, read on `GL_m(L_∞)`. -/
def infiniteLocalProduct
    (f : ∀ v : NumberField.InfinitePlace K, GeneralLinear m (LocalBaseChangeAlgebra K L (.inl v)) → ℂ)
    (g : InfiniteAdelicGL L m) : ℂ :=
  ∏ v, f v (infiniteLocalGL K L m v g)

variable {K L m} in
theorem continuous_infiniteLocalProduct
    {f : ∀ v : NumberField.InfinitePlace K, GeneralLinear m (LocalBaseChangeAlgebra K L (.inl v)) → ℂ}
    (hf : ∀ v, Continuous (f v)) : Continuous (infiniteLocalProduct K L m f) :=
  continuous_finsetProd _ fun v _ => (hf v).comp (continuous_infiniteLocalGL K L m v)

variable {K L m} in
theorem hasCompactSupport_infiniteLocalProduct
    {f : ∀ v : NumberField.InfinitePlace K, GeneralLinear m (LocalBaseChangeAlgebra K L (.inl v)) → ℂ}
    (hf : ∀ v, HasCompactSupport (f v)) : HasCompactSupport (infiniteLocalProduct K L m f) := by
  obtain ⟨D, hD, hmem⟩ := exists_isCompact_infiniteLocalGL K L m (fun v => tsupport (f v)) hf
  have : T2Space (InfiniteAdelicGL L m) := ArchimedeanGL.infiniteAdelicGL_t2Space L m
  have : R1Space (InfiniteAdelicGL L m) := @T2Space.r1Space _ _ this
  refine HasCompactSupport.intro hD fun g hg => ?_
  by_contra hne
  exact hg (hmem g fun v => subset_tsupport _
    ((Finset.prod_ne_zero_iff.mp hne) v (Finset.mem_univ v)))

end Coordinates

section SplitPositive

variable {F : Type u} [Field F] [TopologicalSpace F] [instFTopologicalRing : IsTopologicalRing F]
  {E : Type v} [CommRing E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  {A : Type w} [RCLike A] {m d : ℕ}
  [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
  [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)] (hm : 0 < m)

/-- At a split archimedean place with smooth nonnegative matching, every point `h₀` of
the inducing group carries a matched pair: a smooth nonnegative ambient test and a
nonnegative matching test, smooth in the split Levi coordinates, whose real part is
positive at `h₀`. -/
theorem exists_pos_of_smoothSplitArchimedeanMatching (a : F ≃+* A) (ha : Continuous a)
    (ha' : Continuous a.symm) (e : E ≃ₐ[F] (Fin d → F)) (he : Continuous e)
    (he' : Continuous e.symm) (b : Module.Basis (Fin d) F E)
    (ϖ : GeneralLinear (m * d) F →* Circle) (Δ : GeneralLinear m E → ℂ)
    (hM : CyclicInductionSmoothSplitArchimedeanMatchingStatement hm a ha ha' e he he' b ϖ Δ)
    (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
    (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure] (h₀ : GeneralLinear m E) :
    ∃ (φ : C_c(GeneralLinear (m * d) F, ℂ)) (f : C_c(GeneralLinear m E, ℂ)),
      AreWeightedTransferMatching (algebraRestrictionEmbedding b m) ϖ Δ μG μH φ f ∧
      ContMDiff (Archimedean.matrixModel A (m * d)) 𝓘(ℝ, ℂ) ∞
        (fun g => φ ((generalLinearRingEquiv (n := m * d) a ha ha').symm g)) ∧
      (∀ g, 0 ≤ (φ g).re ∧ (φ g).im = 0) ∧
      ContDiffOn ℝ ∞ (leviExtension (cyclicInductionSplitBlockShape m d hm)
        (fun t => f ((cyclicInductionArchimedeanLeviEquiv hm a ha ha' e he he').symm t)))
        (leviUnitTuples (cyclicInductionSplitBlockShape m d hm)) ∧
      (∀ h, 0 ≤ (f h).re ∧ (f h).im = 0) ∧ 0 < (f h₀).re := by
  let k := generalLinearRingEquiv (n := m * d) a ha ha'
  let : LocallyCompactSpace (GeneralLinear (m * d) A) :=
    Units.isOpenEmbedding_val.locallyCompactSpace
  let : SecondCountableTopology (GeneralLinear (m * d) A) :=
    Units.isOpenEmbedding_val.isInducing.secondCountableTopology
  obtain ⟨bump, hSign, -, -, hTarget⟩ :=
    positiveSymmetricSmoothKernel (Matrix (Fin (m * d)) (Fin (m * d)) A)
      (GeneralLinear (m * d) A) {k (algebraRestrictionEmbedding b m h₀)} isCompact_singleton
  let φ : C_c(GeneralLinear (m * d) F, ℂ) :=
    ⟨⟨fun g => bump.val (k g), bump.2.1.continuous.comp k.continuous⟩,
      bump.2.2.comp_homeomorph k.toHomeomorph⟩
  obtain ⟨f, hMatch, hSmooth, hPos⟩ := hM μG μH φ
  have hφSmooth : ContMDiff (Archimedean.matrixModel A (m * d)) 𝓘(ℝ, ℂ) ∞
      (fun g => φ (k.symm g)) := by
    have hfun : (fun g => φ (k.symm g)) = bump.val := by
      funext g
      change bump.val (k (k.symm g)) = bump.val g
      rw [ContinuousMulEquiv.apply_symm_apply]
    rw [hfun]
    exact bump.2.1
  have hφNonneg (g : GeneralLinear (m * d) F) : 0 ≤ (φ g).re ∧ (φ g).im = 0 := hSign (k g)
  obtain ⟨hfNonneg, hfPos⟩ := hPos hφNonneg
  exact ⟨φ, f, hMatch, hφSmooth, hφNonneg, hSmooth hφSmooth, hfNonneg,
    hfPos h₀ (hTarget _ rfl)⟩

end SplitPositive

section Levi

open scoped Langlands.TraceFormula.PlaceCompletion TensorProduct

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {m d : ℕ} (hm : 0 < m)
  (v : NumberField.InfinitePlace K) {A : Type} [RCLike A]

set_option hygiene false in
local notation "Fᵥ" => placeCompletion K (Sum.inl v)
set_option hygiene false in
local notation "Eᵥ" => LocalBaseChangeAlgebra K L (Sum.inl v)
set_option hygiene false in
local notation "S" => cyclicInductionSplitBlockShape m d hm

/-- The component of `GL_m(L_∞)` above an infinite place `v` of `K`, read as a unit
of the algebra of block tuples of the split Levi through a splitting of
`K_v ⊗_K L` and an identification of `K_v` with `ℝ` or `ℂ`. -/
def infiniteLeviUnits (a : Fᵥ ≃+* A) (ha : Continuous a) (ha' : Continuous a.symm)
    (e : Eᵥ ≃ₐ[Fᵥ] (Fin d → Fᵥ)) (he : Continuous e) (he' : Continuous e.symm) :
    InfiniteAdelicGL L m →* (LeviBlocks S A)ˣ :=
  (ContinuousMulEquiv.piUnits (M := fun i : Fin (S).length =>
      Matrix (Fin ((S).size i)) (Fin ((S).size i)) A)).symm.toMulEquiv.toMonoidHom.comp
    ((cyclicInductionArchimedeanLeviEquiv hm a ha ha' e he he').toMulEquiv.toMonoidHom.comp
      (infiniteLocalGL K L m v))

theorem continuous_infiniteLeviUnits (a : Fᵥ ≃+* A) (ha : Continuous a)
    (ha' : Continuous a.symm) (e : Eᵥ ≃ₐ[Fᵥ] (Fin d → Fᵥ)) (he : Continuous e)
    (he' : Continuous e.symm) :
    Continuous (infiniteLeviUnits hm v a ha ha' e he he') :=
  (ContinuousMulEquiv.piUnits (M := fun i : Fin (S).length =>
      Matrix (Fin ((S).size i)) (Fin ((S).size i)) A)).symm.continuous.comp
    ((cyclicInductionArchimedeanLeviEquiv hm a ha ha' e he he').continuous.comp
      (continuous_infiniteLocalGL K L m v))

/-- A function on `GL_m(K_v ⊗_K L)` whose extension by zero is smooth on the invertible
block tuples of the split Levi gives a smooth function on `GL_m(L_∞)`. -/
theorem mem_smoothFunctions_infiniteLocalGL (a : Fᵥ ≃+* A) (ha : Continuous a)
    (ha' : Continuous a.symm) (e : Eᵥ ≃ₐ[Fᵥ] (Fin d → Fᵥ)) (he : Continuous e)
    (he' : Continuous e.symm) (f : GeneralLinear m Eᵥ → ℂ)
    (hf : ContDiffOn ℝ ∞ (leviExtension (S)
      (fun t => f ((cyclicInductionArchimedeanLeviEquiv hm a ha ha' e he he').symm t)))
      (leviUnitTuples (S))) :
    (fun g => f (infiniteLocalGL K L m v g)) ∈ ArchimedeanGL.smoothFunctions L m := by
  have hunits : {x : LeviBlocks (S) A | IsUnit x} = leviUnitTuples (S) := by
    ext x
    exact Pi.isUnit_iff
  have h := mem_smoothFunctions_of_unitHom L m (infiniteLeviUnits hm v a ha ha' e he he')
    (continuous_infiniteLeviUnits hm v a ha ha' e he he') _ (hunits ▸ hf)
  convert h using 2 with g
  change f (infiniteLocalGL K L m v g) = leviExtension (S) _
    (fun i => ((cyclicInductionArchimedeanLeviEquiv hm a ha ha' e he he'
      (infiniteLocalGL K L m v g) i : GeneralLinear ((S).size i) A) :
        Matrix (Fin ((S).size i)) (Fin ((S).size i)) A))
  rw [leviExtension_val, ContinuousMulEquiv.symm_apply_apply]

end Levi

section Upper

open scoped Langlands.TraceFormula.PlaceCompletion

variable {K : Type u} [Field K] [NumberField K] (N : ℕ)

/-- The component at an infinite place `v` of an element of `GL_N(K_∞)`. -/
def infiniteUpperGL (v : NumberField.InfinitePlace K) :
    InfiniteAdelicGL K N →* GeneralLinear N (placeCompletion K (Sum.inl v)) :=
  (Pi.evalMonoidHom (fun w : NumberField.InfinitePlace K => GeneralLinear N w.Completion) v).comp
    (Langlands.TraceFormula.infiniteAdelicGLCoordinates K N).toMulEquiv.toMonoidHom

theorem continuous_infiniteUpperGL (v : NumberField.InfinitePlace K) :
    Continuous (infiniteUpperGL N v) :=
  (continuous_apply v).comp (Langlands.TraceFormula.infiniteAdelicGLCoordinates K N).continuous

/-- A function on `GL_N(K_v)` that is smooth in the coordinates given by an
identification of `K_v` with `ℝ` or `ℂ` gives a smooth function on `GL_N(K_∞)`. -/
theorem mem_smoothFunctions_infiniteUpperGL (v : NumberField.InfinitePlace K) {A : Type}
    [RCLike A] (a : placeCompletion K (Sum.inl v) ≃+* A) (ha : Continuous a)
    (ha' : Continuous a.symm) (φ : GeneralLinear N (placeCompletion K (Sum.inl v)) → ℂ)
    (hφ : ContMDiff (Archimedean.matrixModel A N) 𝓘(ℝ, ℂ) ∞
      (fun g => φ ((generalLinearRingEquiv (n := N) a ha ha').symm g))) :
    (fun g => φ (infiniteUpperGL N v g)) ∈ ArchimedeanGL.smoothFunctions K N := by
  let k := generalLinearRingEquiv (n := N) a ha ha'
  have h := mem_smoothFunctions_of_unitHom K N
    (k.toMulEquiv.toMonoidHom.comp (infiniteUpperGL N v))
    (k.continuous.comp (continuous_infiniteUpperGL N v)) _
    (Archimedean.contDiffOn_unitsExtension hφ)
  convert h using 2 with g
  change φ (infiniteUpperGL N v g) = Archimedean.unitsExtension _
    ((k (infiniteUpperGL N v g) : GeneralLinear N A) : Matrix (Fin N) (Fin N) A)
  rw [Archimedean.unitsExtension_val, ContinuousMulEquiv.symm_apply_apply]

/-- The product over the infinite places `v` of `K` of functions on `GL_N(K_v)`, read
on `GL_N(K_∞)`. -/
def infiniteUpperProduct
    (φ : ∀ v : NumberField.InfinitePlace K, GeneralLinear N (placeCompletion K (Sum.inl v)) → ℂ)
    (g : InfiniteAdelicGL K N) : ℂ :=
  ∏ v, φ v (infiniteUpperGL N v g)

variable {N} in
theorem continuous_infiniteUpperProduct
    {φ : ∀ v : NumberField.InfinitePlace K, GeneralLinear N (placeCompletion K (Sum.inl v)) → ℂ}
    (hφ : ∀ v, Continuous (φ v)) : Continuous (infiniteUpperProduct N φ) :=
  continuous_finsetProd _ fun v _ => (hφ v).comp (continuous_infiniteUpperGL N v)

variable {N} in
theorem hasCompactSupport_infiniteUpperProduct
    {φ : ∀ v : NumberField.InfinitePlace K, GeneralLinear N (placeCompletion K (Sum.inl v)) → ℂ}
    (hφ : ∀ v, HasCompactSupport (φ v)) : HasCompactSupport (infiniteUpperProduct N φ) := by
  let C : ∀ w : NumberField.InfinitePlace K, Set (GeneralLinear N w.Completion) :=
    fun w => tsupport (φ w)
  have hC : IsCompact ((Langlands.TraceFormula.infiniteAdelicGLCoordinates K N).symm '' Set.univ.pi C) :=
    (isCompact_univ_pi fun w => hφ w).image (map_continuous (Langlands.TraceFormula.infiniteAdelicGLCoordinates K N).symm)
  have : T2Space (InfiniteAdelicGL K N) := ArchimedeanGL.infiniteAdelicGL_t2Space K N
  have : R1Space (InfiniteAdelicGL K N) := @T2Space.r1Space _ _ this
  refine HasCompactSupport.intro hC fun g hg => ?_
  by_contra hne
  refine hg ⟨Langlands.TraceFormula.infiniteAdelicGLCoordinates K N g, fun w _ => subset_tsupport _
    ((Finset.prod_ne_zero_iff.mp hne) w (Finset.mem_univ w)),
    ContinuousMulEquiv.symm_apply_apply _ _⟩

end Upper

section Product

/-- A finite product of complex numbers that are nonnegative reals is a nonnegative
real, equal to the product of the real parts. -/
theorem prod_eq_ofReal_prod_re {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (hz : ∀ i ∈ s, (z i).im = 0) : ∏ i ∈ s, z i = ((∏ i ∈ s, (z i).re : ℝ) : ℂ) := by
  rw [Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun i hi => Complex.ext (by simp) (by simp [hz i hi])

end Product

section Assembly

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {m : ℕ}

open scoped Classical in
/-- If at every infinite place `v` of `K` and every point of `GL_m(K_v ⊗_K L)` some
compactly supported continuous test with property `P v` is nonnegative, positive at
the point and smooth when read on `GL_m(L_∞)`, then for every point `g₀` of `GL_m(L_∞)`
the product of such tests is a nonnegative smooth compactly supported kernel on
`GL_m(L_∞)` that is positive at `g₀`. -/
theorem exists_smoothCompactKernel_infiniteLocalProduct
    (P : ∀ v : NumberField.InfinitePlace K,
      C_c(GeneralLinear m (LocalBaseChangeAlgebra K L (.inl v)), ℂ) → Prop)
    (hP : ∀ v (h₀ : GeneralLinear m (LocalBaseChangeAlgebra K L (.inl v))),
      ∃ f, P v f ∧ (fun g => f (infiniteLocalGL K L m v g)) ∈ ArchimedeanGL.smoothFunctions L m ∧
        (∀ h, 0 ≤ (f h).re ∧ (f h).im = 0) ∧ 0 < (f h₀).re)
    (g₀ : InfiniteAdelicGL L m) :
    ∃ (f : ∀ v : NumberField.InfinitePlace K,
        C_c(GeneralLinear m (LocalBaseChangeAlgebra K L (.inl v)), ℂ))
      (κ : ArchimedeanGL.SmoothCompactKernel L m),
      (∀ v, P v (f v)) ∧ (∀ g, κ.val.val g = ∏ v, f v (infiniteLocalGL K L m v g)) ∧
      (∀ g, 0 ≤ (κ.val.val g).re ∧ (κ.val.val g).im = 0) ∧ 0 < (κ.val.val g₀).re := by
  choose f hfP hfSmooth hfNonneg hfPos using fun v => hP v (infiniteLocalGL K L m v g₀)
  let κ : ArchimedeanGL.SmoothCompactKernel L m :=
    ⟨⟨infiniteLocalProduct K L m fun v => f v,
        prod_mem_smoothFunctions L m Finset.univ _ fun v _ => hfSmooth v⟩,
      hasCompactSupport_infiniteLocalProduct fun v => (f v).hasCompactSupport⟩
  have hκ (g : InfiniteAdelicGL L m) :
      κ.val.val g = ((∏ v, (f v (infiniteLocalGL K L m v g)).re : ℝ) : ℂ) :=
    prod_eq_ofReal_prod_re _ _ fun v _ => (hfNonneg v _).2
  refine ⟨f, κ, hfP, fun g => rfl, fun g => ?_, ?_⟩
  · rw [hκ, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨Finset.prod_nonneg fun v _ => (hfNonneg v _).1, rfl⟩
  · rw [hκ, Complex.ofReal_re]
    exact Finset.prod_pos fun v _ => hfPos v

open scoped Classical Langlands.TraceFormula.PlaceCompletion in
/-- Products over the infinite places of `K` of nonnegative compactly supported tests
on `GL_N(K_v)`, each smooth when read on `GL_N(K_∞)`, form a nonnegative smooth
compactly supported kernel on `GL_N(K_∞)`. -/
theorem exists_smoothCompactKernel_infiniteUpperProduct {N : ℕ}
    (φ : ∀ v : NumberField.InfinitePlace K, C_c(GeneralLinear N (placeCompletion K (Sum.inl v)), ℂ))
    (hφSmooth : ∀ v, (fun g => φ v (infiniteUpperGL N v g)) ∈ ArchimedeanGL.smoothFunctions K N)
    (hφNonneg : ∀ v g, 0 ≤ (φ v g).re ∧ (φ v g).im = 0) :
    ∃ Φ : ArchimedeanGL.SmoothCompactKernel K N,
      (∀ g, Φ.val.val g = ∏ v, φ v (infiniteUpperGL N v g)) ∧
      ∀ g, 0 ≤ (Φ.val.val g).re ∧ (Φ.val.val g).im = 0 := by
  let Φ : ArchimedeanGL.SmoothCompactKernel K N :=
    ⟨⟨infiniteUpperProduct N fun v => φ v,
        prod_mem_smoothFunctions K N Finset.univ _ fun v _ => hφSmooth v⟩,
      hasCompactSupport_infiniteUpperProduct fun v => (φ v).hasCompactSupport⟩
  refine ⟨Φ, fun g => rfl, fun g => ?_⟩
  have hΦ : Φ.val.val g = ((∏ v, (φ v (infiniteUpperGL N v g)).re : ℝ) : ℂ) :=
    prod_eq_ofReal_prod_re _ _ fun v _ => (hφNonneg v _).2
  rw [hΦ, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Finset.prod_nonneg fun v _ => (hφNonneg v _).1, rfl⟩

end Assembly

section CyclicInduction

open scoped Langlands.TraceFormula.PlaceCompletion TensorProduct

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {m d : ℕ}

set_option hygiene false in
local notation "Fᵥ" v => placeCompletion K (Sum.inl v)
set_option hygiene false in
local notation "Eᵥ" v => LocalBaseChangeAlgebra K L (Sum.inl v)

variable [∀ v : NumberField.InfinitePlace K, MeasurableSpace (GeneralLinear (m * d) (Fᵥ v))]
  [∀ v : NumberField.InfinitePlace K, BorelSpace (GeneralLinear (m * d) (Fᵥ v))]
  [∀ v : NumberField.InfinitePlace K, MeasurableSpace (GeneralLinear m (Eᵥ v))]
  [∀ v : NumberField.InfinitePlace K, BorelSpace (GeneralLinear m (Eᵥ v))]

/-- If `L/K` is cyclic of degree `d` and splits with the cyclic shift at every infinite
place of `K`, then for every point `g₀` of `GL_m(L_∞)` there are, at every infinite
place `v`, weighted transfer matching tests `φ_v` on `GL_{md}(K_v)` and `f_v` on
`GL_m(K_v ⊗_K L)` for the normalized local factor, such that the products
`Φ = ∏ φ_v` and `κ = ∏ f_v` are nonnegative smooth compactly supported kernels on
`GL_{md}(K_∞)` and `GL_m(L_∞)` and `κ` is positive at `g₀`. -/
theorem cyclicInductionInfinitePositiveKernels (hm : 0 < m)
    (b : Module.Basis (Fin d) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary)
    (hχArch : χ.HasPrescribedInfinityComponent 1) (σ : L ≃ₐ[K] L)
    (hσ : IsCyclicAlgebra σ d)
    (hSplit : ∀ v : NumberField.InfinitePlace K, ∃ e : (Eᵥ v) ≃ₐ[Fᵥ v] (Fin d → Fᵥ v),
      ∀ z, e (tensorFactorAut (Fᵥ v) σ z) = splitCyclicShift (Fᵥ v) d (e z))
    (e₀ : L) (he₀ : e₀ ≠ 0) (hEig : σ e₀ = (-1) ^ (m * (d - 1)) * e₀)
    (ϖ : ∀ v : NumberField.InfinitePlace K, GeneralLinear (m * d) (Fᵥ v) →* Circle)
    (hϖ : ∀ v g, ϖ v g = 1)
    (μG : ∀ v : NumberField.InfinitePlace K, Measure (GeneralLinear (m * d) (Fᵥ v)))
    [∀ v, (μG v).IsHaarMeasure]
    (μH : ∀ v : NumberField.InfinitePlace K, Measure (GeneralLinear m (Eᵥ v)))
    [∀ v, (μH v).IsHaarMeasure] (g₀ : InfiniteAdelicGL L m) :
    ∃ (φ : ∀ v : NumberField.InfinitePlace K, C_c(GeneralLinear (m * d) (Fᵥ v), ℂ))
      (f : ∀ v : NumberField.InfinitePlace K, C_c(GeneralLinear m (Eᵥ v), ℂ))
      (Φ : ArchimedeanGL.SmoothCompactKernel K (m * d))
      (κ : ArchimedeanGL.SmoothCompactKernel L m),
      (∀ v, AreWeightedTransferMatching
        (algebraRestrictionEmbedding
          (show Module.Basis (Fin d) (Fᵥ v) (Eᵥ v) from b.baseChange (Fᵥ v)) m) (ϖ v)
        (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inl v)) (μG v) (μH v) (φ v) (f v)) ∧
      (∀ g, Φ.val.val g = ∏ v, φ v (infiniteUpperGL (m * d) v g)) ∧
      (∀ g, κ.val.val g = ∏ v, f v (infiniteLocalGL K L m v g)) ∧
      (∀ g, 0 ≤ (Φ.val.val g).re ∧ (Φ.val.val g).im = 0) ∧
      (∀ g, 0 ≤ (κ.val.val g).re ∧ (κ.val.val g).im = 0) ∧ 0 < (κ.val.val g₀).re := by
  let P : ∀ v : NumberField.InfinitePlace K, C_c(GeneralLinear m (Eᵥ v), ℂ) → Prop :=
    fun v f => ∃ φ : C_c(GeneralLinear (m * d) (Fᵥ v), ℂ),
      AreWeightedTransferMatching (algebraRestrictionEmbedding
          (show Module.Basis (Fin d) (Fᵥ v) (Eᵥ v) from b.baseChange (Fᵥ v)) m) (ϖ v)
        (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inl v)) (μG v) (μH v) φ f ∧
      (fun g => φ (infiniteUpperGL (m * d) v g)) ∈ ArchimedeanGL.smoothFunctions K (m * d) ∧
      ∀ g, 0 ≤ (φ g).re ∧ (φ g).im = 0
  have hP : ∀ v (h₀ : GeneralLinear m (Eᵥ v)), ∃ f, P v f ∧
      (fun g => f (infiniteLocalGL K L m v g)) ∈ ArchimedeanGL.smoothFunctions L m ∧
      (∀ h, 0 ≤ (f h).re ∧ (f h).im = 0) ∧ 0 < (f h₀).re := by
    intro v h₀
    obtain ⟨e, heShift⟩ := hSplit v
    rcases v.isReal_or_isComplex with hv | hv
    · obtain ⟨φ, f, hMatch, hφSmooth, hφNonneg, hfSmooth, hfNonneg, hfPos⟩ :=
        exists_pos_of_smoothSplitArchimedeanMatching hm _ _ _ e _ _ _ (ϖ v) _
          (cyclicInductionRealPlaceSmoothMatching v hm hv b χ hχ hχArch σ hσ e heShift e₀ he₀
            hEig (ϖ v) (hϖ v)) (μG v) (μH v) h₀
      exact ⟨f, ⟨φ, hMatch, mem_smoothFunctions_infiniteUpperGL (m * d) v _ _ _ φ hφSmooth,
        hφNonneg⟩, mem_smoothFunctions_infiniteLocalGL hm v _ _ _ e _ _ f hfSmooth, hfNonneg,
        hfPos⟩
    · obtain ⟨φ, f, hMatch, hφSmooth, hφNonneg, hfSmooth, hfNonneg, hfPos⟩ :=
        exists_pos_of_smoothSplitArchimedeanMatching hm _ _ _ e _ _ _ (ϖ v) _
          (cyclicInductionComplexPlaceSmoothMatching v hm hv b χ hχ hχArch σ hσ e heShift e₀ he₀
            hEig (ϖ v) (hϖ v)) (μG v) (μH v) h₀
      exact ⟨f, ⟨φ, hMatch, mem_smoothFunctions_infiniteUpperGL (m * d) v _ _ _ φ hφSmooth,
        hφNonneg⟩, mem_smoothFunctions_infiniteLocalGL hm v _ _ _ e _ _ f hfSmooth, hfNonneg,
        hfPos⟩
  obtain ⟨f, κ, hfP, hκ, hκNonneg, hκPos⟩ :=
    exists_smoothCompactKernel_infiniteLocalProduct P hP g₀
  choose φ hφMatch hφSmooth hφNonneg using hfP
  obtain ⟨Φ, hΦ, hΦNonneg⟩ :=
    exists_smoothCompactKernel_infiniteUpperProduct φ hφSmooth hφNonneg
  exact ⟨φ, f, Φ, κ, hφMatch, hΦ, hκ, hΦNonneg, hκNonneg, hκPos⟩

end CyclicInduction

section Statement

open scoped Langlands.TraceFormula.PlaceCompletion TensorProduct

/-- For a cyclic extension `L/K` of number fields of degree `d` that splits with the
cyclic shift at every infinite place of `K`, a unitary Hecke character `χ` of `K`
with trivial infinity component, a nonzero `e₀ ∈ L` with
`σ e₀ = (-1)^(m(d-1)) e₀`, trivial determinant weights and Haar measures at the
infinite places, every point `g₀` of `GL_m(L_∞)` admits weighted transfer matching
tests `φ_v`, `f_v` at all infinite places `v` whose products are nonnegative smooth
compactly supported kernels on `GL_{md}(K_∞)` and `GL_m(L_∞)`, the second positive
at `g₀`. -/
def CyclicInductionInfinitePositiveKernelsStatement : Prop :=
  ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] (m d : ℕ)
    [∀ v : NumberField.InfinitePlace K,
      MeasurableSpace (GeneralLinear (m * d) (placeCompletion K (Sum.inl v)))]
    [∀ v : NumberField.InfinitePlace K,
      BorelSpace (GeneralLinear (m * d) (placeCompletion K (Sum.inl v)))]
    [∀ v : NumberField.InfinitePlace K,
      MeasurableSpace (GeneralLinear m (LocalBaseChangeAlgebra K L (Sum.inl v)))]
    [∀ v : NumberField.InfinitePlace K,
      BorelSpace (GeneralLinear m (LocalBaseChangeAlgebra K L (Sum.inl v)))],
    0 < m → ∀ (b : Module.Basis (Fin d) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary),
    χ.HasPrescribedInfinityComponent 1 → ∀ (σ : L ≃ₐ[K] L), IsCyclicAlgebra σ d →
    (∀ v : NumberField.InfinitePlace K,
      ∃ e : LocalBaseChangeAlgebra K L (Sum.inl v) ≃ₐ[placeCompletion K (Sum.inl v)]
          (Fin d → placeCompletion K (Sum.inl v)),
        ∀ z, e (tensorFactorAut (placeCompletion K (Sum.inl v)) σ z) =
          splitCyclicShift (placeCompletion K (Sum.inl v)) d (e z)) →
    ∀ (e₀ : L), e₀ ≠ 0 → σ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ (ϖ : ∀ v : NumberField.InfinitePlace K,
      GeneralLinear (m * d) (placeCompletion K (Sum.inl v)) →* Circle), (∀ v g, ϖ v g = 1) →
    ∀ (μG : ∀ v : NumberField.InfinitePlace K,
        Measure (GeneralLinear (m * d) (placeCompletion K (Sum.inl v))))
      [∀ v, (μG v).IsHaarMeasure]
      (μH : ∀ v : NumberField.InfinitePlace K,
        Measure (GeneralLinear m (LocalBaseChangeAlgebra K L (Sum.inl v))))
      [∀ v, (μH v).IsHaarMeasure] (g₀ : InfiniteAdelicGL L m),
    ∃ (φ : ∀ v : NumberField.InfinitePlace K,
        C_c(GeneralLinear (m * d) (placeCompletion K (Sum.inl v)), ℂ))
      (f : ∀ v : NumberField.InfinitePlace K,
        C_c(GeneralLinear m (LocalBaseChangeAlgebra K L (Sum.inl v)), ℂ))
      (Φ : ArchimedeanGL.SmoothCompactKernel K (m * d))
      (κ : ArchimedeanGL.SmoothCompactKernel L m),
      (∀ v, AreWeightedTransferMatching
        (algebraRestrictionEmbedding
          (show Module.Basis (Fin d) (placeCompletion K (Sum.inl v))
            (LocalBaseChangeAlgebra K L (Sum.inl v)) from
            b.baseChange (placeCompletion K (Sum.inl v))) m) (ϖ v)
        (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inl v)) (μG v) (μH v) (φ v) (f v)) ∧
      (∀ g, Φ.val.val g = ∏ v, φ v (infiniteUpperGL (m * d) v g)) ∧
      (∀ g, κ.val.val g = ∏ v, f v (infiniteLocalGL K L m v g)) ∧
      (∀ g, 0 ≤ (Φ.val.val g).re ∧ (Φ.val.val g).im = 0) ∧
      (∀ g, 0 ≤ (κ.val.val g).re ∧ (κ.val.val g).im = 0) ∧ 0 < (κ.val.val g₀).re

theorem cyclicInductionInfinitePositiveKernelsStatement :
    CyclicInductionInfinitePositiveKernelsStatement.{u} := by
  intro K L _ _ _ _ _ _ m d _ _ _ _ hm b χ hχ hχArch σ hσ hSplit e₀ he₀ hEig ϖ hϖ μG _ μH _ g₀
  exact cyclicInductionInfinitePositiveKernels hm b χ hχ hχArch σ hσ hSplit e₀ he₀ hEig ϖ hϖ
    μG μH g₀

end Statement

end Langlands.BaseChange
