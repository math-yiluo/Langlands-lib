import Langlands.Covering.BrylinskiDeligne.LocalGlobalLGroup
import Langlands.Covering.BrylinskiDeligne.ArchimedeanLGroup

/-! # The local L-groups at the infinite places of a number field and the global L-group

Let `K` be a number field containing a primitive `n`-th root of unity and `w` an infinite place
of `K`. The completion `K_w` is identified with `ℝ` (`w` real) or `ℂ` (`w` complex) by the
extension of the embedding of `w`.

At a real place the Hilbert symbol of `K_w` used for the idelic Hilbert pairing of `K` is the real
Hilbert symbol carried along `K_w ≃ ℝ`. Hence, for a lattice datum over `K` and a base change of
the pinning to `ℝ` along the real embedding of `w`, the real L-group extension `RealLGroup` of the
base-changed lattice datum, over the real Weil group, maps to the global L-group extension of
Gan–Gao §13.2 of the lattice datum over `K`.

At a complex place both the Hilbert symbol of `K_w` and the one used by `ComplexLGroup` are
trivial, so for any base change of the pinning to `ℂ` the complex L-group extension maps to the
global one. In both cases the map is formed with a homomorphism of dual groups compatible with
the pushouts and a homomorphism of Weil groups compatible with the maps to the power classes and
to the idèle classes. -/

noncomputable section

universe v y

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupTheory
  Langlands.GaloisCohomology Langlands.KTheory Langlands.Weil.Archimedean
open NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Covering.BrylinskiDeligne

section UnitsModPow

variable {R S : Type*} [Field R] [Field S] (n : ℕ)

/-- The homomorphism `Rˣ/Rˣⁿ → Sˣ/Sˣⁿ` induced by a ring homomorphism `f : R → S`. -/
def unitsModPowMapOfRingHom (f : R →+* S) : UnitsModPow R n →* UnitsModPow S n :=
  QuotientGroup.map (unitsPow R n) (unitsPow S n) (Units.map f.toMonoidHom) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨Units.map f.toMonoidHom x, by simp⟩)

@[simp] theorem unitsModPowMapOfRingHom_mk (f : R →+* S) (a : Rˣ) :
    unitsModPowMapOfRingHom n f (a : UnitsModPow R n) =
      (Units.map f.toMonoidHom a : UnitsModPow S n) :=
  rfl

end UnitsModPow

attribute [local instance high] idelesModPowCommGroup

section Real

variable {K : Type} [Field K] [NumberField K] {w : InfinitePlace K} (hw : w.IsReal)
  (n : ℕ) [NeZero n] (hζ : (primitiveRoots n K).Nonempty) (ε : rootsOfUnity n K →* ℂˣ)

/-- The identification `ℝ ≃ K_w` at a real place, inverse to the extension of the real
embedding of `w` to the completion. -/
def realPlaceRingHom : ℝ →+* placeCompletion K (.inr w) :=
  ((InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm : ℝ →+* w.Completion)

/-- The inclusion `ℝˣ/ℝˣⁿ → 𝔸ˣ/𝔸ˣⁿ` at the real place `w`, through `ℝ ≃ K_w`. -/
def realPlaceIdeleModPow : UnitsModPow ℝ n →* IdelesModPow K n :=
  (singlePlaceIdeleModPow (.inr w)).comp (unitsModPowMapOfRingHom n (realPlaceRingHom hw))

/-- The character `ε : μₙ(K) → ℂˣ` transported to `μₙ(ℝ)` along the real embedding of `w`. -/
def realPlaceRootsCharacter : rootsOfUnity n ℝ →* ℂˣ :=
  ε.comp (rootsOfUnityEquivOfRingHom (InfinitePlace.embedding_of_isReal hw) hζ).symm.toMonoidHom

/-- The local Hilbert pairing of `K` at the real place `w`, through `ε`, carried to `ℝˣ/ℝˣⁿ` along
`ℝ ≃ K_w`, is the real Hilbert pairing through the transported character. -/
theorem placeComplexHilbertPairing_realPlace (a b : UnitsModPow ℝ n) :
    placeComplexHilbertPairing K n hζ ε (.inr w)
        (unitsModPowMapOfRingHom n (realPlaceRingHom hw) a)
        (unitsModPowMapOfRingHom n (realPlaceRingHom hw) b) =
      realLGroupPairing n (eq_one_or_eq_two_of_isReal hζ hw)
        (realPlaceRootsCharacter hw n hζ ε) a b := by
  induction a using QuotientGroup.induction_on with
  | H a =>
  induction b using QuotientGroup.induction_on with
  | H b =>
  have hc (x : ℝˣ) :
      Units.map (InfinitePlace.Completion.extensionEmbeddingOfIsReal hw).toMonoidHom
        (Units.map (realPlaceRingHom hw).toMonoidHom x) = x :=
    Units.ext ((InfinitePlace.Completion.ringEquivRealOfIsReal hw).apply_symm_apply (x : ℝ))
  change ε (infinitePlaceSteinbergSymbol hζ w (Units.map (realPlaceRingHom hw).toMonoidHom a)
      (Units.map (realPlaceRingHom hw).toMonoidHom b)) =
    ε ((rootsOfUnityEquivOfRingHom (InfinitePlace.embedding_of_isReal hw) hζ).symm
      (realHilbertSymbol n (eq_one_or_eq_two_of_isReal hζ hw) a b))
  rw [infinitePlaceSteinbergSymbol, dite_eq_left hw]
  change ε ((rootsOfUnityEquivOfRingHom (InfinitePlace.embedding_of_isReal hw) hζ).symm
      (realHilbertSymbol n (eq_one_or_eq_two_of_isReal hζ hw)
        (Units.map (InfinitePlace.Completion.extensionEmbeddingOfIsReal hw).toMonoidHom
          (Units.map (realPlaceRingHom hw).toMonoidHom a))
        (Units.map (InfinitePlace.Completion.extensionEmbeddingOfIsReal hw).toMonoidHom
          (Units.map (realPlaceRingHom hw).toMonoidHom b)))) = _
  rw [hc, hc]

/-- The idelic Hilbert pairing, composed with `ε`, of two classes supported at the real place `w`
is the real Hilbert pairing through the transported character. -/
theorem ideleComplexHilbertPairing_realPlaceIdeleModPow (a b : UnitsModPow ℝ n) :
    ideleComplexHilbertPairing K n hζ ε (realPlaceIdeleModPow hw n a)
        (realPlaceIdeleModPow hw n b) =
      realLGroupPairing n (eq_one_or_eq_two_of_isReal hζ hw)
        (realPlaceRootsCharacter hw n hζ ε) a b :=
  (ideleComplexHilbertPairing_singlePlace n hζ ε (.inr w) _ _).trans
    (placeComplexHilbertPairing_realPlace hw n hζ ε a b)

variable [Algebra K ℝ]
  (halg : ∀ x : K, algebraMap K ℝ x = InfinitePlace.embedding_of_isReal hw x)

include halg in
omit [NeZero n] in
/-- When `K → ℝ` is the real embedding of `w`, the map `Kˣ/Kˣⁿ → ℝˣ/ℝˣⁿ` followed by `ℝ ≃ K_w` is
the map `Kˣ/Kˣⁿ → K_wˣ/K_wˣⁿ`. -/
theorem unitsModPowMapOfRingHom_realPlace_unitsModPowMap (b : UnitsModPow K n) :
    unitsModPowMapOfRingHom n (realPlaceRingHom hw) (unitsModPowMap K ℝ n b) =
      unitsModPowMap K (placeCompletion K (.inr w)) n b := by
  induction b using QuotientGroup.induction_on with
  | H b =>
  change ((Units.map (realPlaceRingHom hw).toMonoidHom
      (Units.map (algebraMap K ℝ).toMonoidHom b) : (placeCompletion K (.inr w))ˣ) :
        UnitsModPow (placeCompletion K (.inr w)) n) =
    ((Units.map (algebraMap K (placeCompletion K (.inr w))).toMonoidHom b :
        (placeCompletion K (.inr w))ˣ) : UnitsModPow (placeCompletion K (.inr w)) n)
  congr 1
  refine Units.ext ((InfinitePlace.Completion.ringEquivRealOfIsReal hw).injective ?_)
  change InfinitePlace.Completion.ringEquivRealOfIsReal hw
      ((InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm (algebraMap K ℝ (b : K))) =
    InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
      (((WithAbs.equiv w.1).symm (b : K) : WithAbs w.1) : w.Completion)
  rw [RingEquiv.apply_symm_apply, InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe,
    RingEquiv.apply_symm_apply, halg]

include halg in
/-- The idelic Hilbert pairing, composed with `ε`, of a principal class and a class supported at
the real place `w` is the real Hilbert pairing of the image of the principal class under the real
embedding of `w`. -/
theorem ideleComplexHilbertPairing_principal_realPlaceIdeleModPow (b : UnitsModPow K n)
    (a : UnitsModPow ℝ n) :
    ideleComplexHilbertPairing K n hζ ε (principalIdeleModPow b) (realPlaceIdeleModPow hw n a) =
      realLGroupPairing n (eq_one_or_eq_two_of_isReal hζ hw)
        (realPlaceRootsCharacter hw n hζ ε) (unitsModPowMap K ℝ n b) a := by
  rw [← placeComplexHilbertPairing_realPlace hw n hζ ε,
    unitsModPowMapOfRingHom_realPlace_unitsModPowMap hw n halg]
  exact ideleComplexHilbertPairing_principal_singlePlace n hζ ε (.inr w) b _

variable {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] {P : SplitPinning G}
  {Q : WeylInvariantQuadraticForm P} {E : Type v} [Group E] (𝔈 : LatticeDatum P Q E)
  (pK : P.BaseChange ℝ)
  (θ : DualGroupPoints (Q.baseChange pK) n →* DualGroupPoints Q n)
  (hθ : ∀ ψ, θ (dualCentreCharacter (Q.baseChange pK) n ψ : DualGroupPoints (Q.baseChange pK) n) =
    (dualCentreCharacter Q n (latticeQuotientCharacterBaseChange pK Q n ψ) : DualGroupPoints Q n))
  {W : Type y} [Group W] (ρ : W →* IdelesModPrincipalPow K n) (τ : RealWeil →* W)
  (hρ : ∀ x, ρ (τ x) =
    QuotientGroup.mk' (principalIdeleModPow (K := K) (n := n)).range
      (realPlaceIdeleModPow hw n (realWeilPowerClass n x)))

/-- The homomorphism from the real L-group of the base change of the lattice datum to `ℝ` along
the real embedding of `w` (`RealLGroup`, over the real Weil group, with the transported character
of `μₙ`) to the global L-group extension over `W` of Gan–Gao §13.2, for a homomorphism `θ` of dual
groups compatible with the inclusions of the character groups into their centres and a
homomorphism `τ` from the real Weil group to `W` with `ρ ∘ τ` equal to the class in `ℝˣ/ℝˣⁿ`
followed by the inclusion at `w`. -/
def realPlaceLGroupLocalGlobal :
    RealLGroup n (eq_one_or_eq_two_of_isReal hζ hw) (realPlaceRootsCharacter hw n hζ ε)
        (𝔈.baseChange pK) →*
      NumberFieldGlobalLGroup 𝔈 n hζ ε ρ :=
  (𝔈.lGroupLocalGlobal pK n (ideleComplexHilbertPairing K n hζ ε)
    (ideleComplexHilbertPairing_pow K n hζ ε) (principalIdeleModPow (K := K) (n := n)).range
    (ideleComplexHilbertPairing_principal K n hζ ε) (ideleComplexHilbertPairing_swap K n hζ ε)
    (principalIdeleModPow (K := K) (n := n)) (principalIdeleModPow_mem_range K n)
    (realLGroupPairing n (eq_one_or_eq_two_of_isReal hζ hw) (realPlaceRootsCharacter hw n hζ ε))
    (realPlaceIdeleModPow hw n)
    (ideleComplexHilbertPairing_realPlaceIdeleModPow hw n hζ ε)
    (ideleComplexHilbertPairing_principal_realPlaceIdeleModPow hw n hζ ε halg)
    (dualCentreCharacter Q n) (dualCentreCharacter (Q.baseChange pK) n) θ hθ ρ
    (realWeilPowerClass n) τ hρ :)

/-- On the dual groups the homomorphism is `θ`. -/
theorem realPlaceLGroupLocalGlobal_inl (c : DualGroupPoints (Q.baseChange pK) n) :
    realPlaceLGroupLocalGlobal hw n hζ ε halg 𝔈 pK θ hθ ρ τ hρ
        ((realLGroupExtension n (eq_one_or_eq_two_of_isReal hζ hw)
          (realPlaceRootsCharacter hw n hζ ε) (𝔈.baseChange pK)).inl c) =
      (numberFieldGlobalLGroupExtension 𝔈 n hζ ε ρ).inl (θ c) :=
  (𝔈.lGroupLocalGlobal_inl pK n (ideleComplexHilbertPairing K n hζ ε)
    (ideleComplexHilbertPairing_pow K n hζ ε) (principalIdeleModPow (K := K) (n := n)).range
    (ideleComplexHilbertPairing_principal K n hζ ε) (ideleComplexHilbertPairing_swap K n hζ ε)
    (principalIdeleModPow (K := K) (n := n)) (principalIdeleModPow_mem_range K n)
    (realLGroupPairing n (eq_one_or_eq_two_of_isReal hζ hw) (realPlaceRootsCharacter hw n hζ ε))
    (realPlaceIdeleModPow hw n)
    (ideleComplexHilbertPairing_realPlaceIdeleModPow hw n hζ ε)
    (ideleComplexHilbertPairing_principal_realPlaceIdeleModPow hw n hζ ε halg)
    (dualCentreCharacter Q n) (dualCentreCharacter (Q.baseChange pK) n) θ hθ ρ
    (realWeilPowerClass n) τ hρ c :)

/-- The homomorphism covers `τ`. -/
theorem realPlaceLGroupLocalGlobal_rightHom
    (z : RealLGroup n (eq_one_or_eq_two_of_isReal hζ hw) (realPlaceRootsCharacter hw n hζ ε)
      (𝔈.baseChange pK)) :
    (numberFieldGlobalLGroupExtension 𝔈 n hζ ε ρ).rightHom
        (realPlaceLGroupLocalGlobal hw n hζ ε halg 𝔈 pK θ hθ ρ τ hρ z) =
      τ ((realLGroupExtension n (eq_one_or_eq_two_of_isReal hζ hw)
        (realPlaceRootsCharacter hw n hζ ε) (𝔈.baseChange pK)).rightHom z) :=
  rfl

/-- The homomorphism carries the canonical splitting of the real L-group extension over the
kernel of `W_ℝ → ℝˣ/ℝˣⁿ` to the canonical splitting of the global L-group extension over the
kernel of `ρ`. -/
theorem realPlaceLGroupLocalGlobal_kerSplitting (x : (realWeilPowerClass n).ker) :
    realPlaceLGroupLocalGlobal hw n hζ ε halg 𝔈 pK θ hθ ρ τ hρ
        (realLGroupKerSplitting n (eq_one_or_eq_two_of_isReal hζ hw)
          (realPlaceRootsCharacter hw n hζ ε) (𝔈.baseChange pK) x) =
      numberFieldGlobalLGroupKerSplitting 𝔈 n hζ ε ρ
        ⟨τ x, pullbackMap_mem_ker (realWeilPowerClass n) ρ τ
          ((QuotientGroup.mk' (principalIdeleModPow (K := K) (n := n)).range).comp
            (realPlaceIdeleModPow hw n)) hρ x⟩ :=
  (𝔈.lGroupLocalGlobal_kerSplitting pK n (ideleComplexHilbertPairing K n hζ ε)
    (ideleComplexHilbertPairing_pow K n hζ ε) (principalIdeleModPow (K := K) (n := n)).range
    (ideleComplexHilbertPairing_principal K n hζ ε) (ideleComplexHilbertPairing_swap K n hζ ε)
    (principalIdeleModPow (K := K) (n := n)) (principalIdeleModPow_mem_range K n)
    (realLGroupPairing n (eq_one_or_eq_two_of_isReal hζ hw) (realPlaceRootsCharacter hw n hζ ε))
    (realPlaceIdeleModPow hw n)
    (ideleComplexHilbertPairing_realPlaceIdeleModPow hw n hζ ε)
    (ideleComplexHilbertPairing_principal_realPlaceIdeleModPow hw n hζ ε halg)
    (dualCentreCharacter Q n) (dualCentreCharacter (Q.baseChange pK) n) θ hθ ρ
    (realWeilPowerClass n) τ hρ x :)

end Real

section Complex

variable {K : Type} [Field K] [NumberField K] {w : InfinitePlace K} (hw : w.IsComplex)
  (n : ℕ) [NeZero n] (hζ : (primitiveRoots n K).Nonempty) (ε : rootsOfUnity n K →* ℂˣ)
  (εC : rootsOfUnity n ℂ →* ℂˣ)

/-- The identification `ℂ ≃ K_w` at a complex place, inverse to the extension of the embedding
of `w` to the completion. -/
def complexPlaceRingHom : ℂ →+* placeCompletion K (.inr w) :=
  ((InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).symm : ℂ →+* w.Completion)

/-- The inclusion `ℂˣ/ℂˣⁿ → 𝔸ˣ/𝔸ˣⁿ` at the complex place `w`, through `ℂ ≃ K_w`. -/
def complexPlaceIdeleModPow : UnitsModPow ℂ n →* IdelesModPow K n :=
  (singlePlaceIdeleModPow (.inr w)).comp (unitsModPowMapOfRingHom n (complexPlaceRingHom hw))

include hw in
/-- The local Hilbert pairing of `K` at a complex place is trivial. -/
theorem placeComplexHilbertPairing_complexPlace
    (a b : UnitsModPow (placeCompletion K (.inr w)) n) :
    placeComplexHilbertPairing K n hζ ε (.inr w) a b = 1 := by
  induction a using QuotientGroup.induction_on with
  | H a =>
  induction b using QuotientGroup.induction_on with
  | H b =>
  change ε (infinitePlaceSteinbergSymbol hζ w a b) = 1
  rw [infinitePlaceSteinbergSymbol,
    dite_eq_right (InfinitePlace.not_isReal_iff_isComplex.mpr hw)]
  exact map_one ε

/-- The idelic Hilbert pairing, composed with `ε`, of two classes supported at the complex place
`w` is the (trivial) complex pairing through any character `εC` of `μₙ(ℂ)`. -/
theorem ideleComplexHilbertPairing_complexPlaceIdeleModPow (a b : UnitsModPow ℂ n) :
    ideleComplexHilbertPairing K n hζ ε (complexPlaceIdeleModPow hw n a)
        (complexPlaceIdeleModPow hw n b) =
      complexLGroupPairing n εC a b := by
  rw [complexLGroupPairing_apply]
  exact (ideleComplexHilbertPairing_singlePlace n hζ ε (.inr w) _ _).trans
    (placeComplexHilbertPairing_complexPlace hw n hζ ε _ _)

/-- The idelic Hilbert pairing, composed with `ε`, of a principal class and a class supported at
the complex place `w` is trivial, as is the complex pairing. -/
theorem ideleComplexHilbertPairing_principal_complexPlaceIdeleModPow [Algebra K ℂ]
    (b : UnitsModPow K n) (a : UnitsModPow ℂ n) :
    ideleComplexHilbertPairing K n hζ ε (principalIdeleModPow b)
        (complexPlaceIdeleModPow hw n a) =
      complexLGroupPairing n εC (unitsModPowMap K ℂ n b) a := by
  rw [complexLGroupPairing_apply]
  exact (ideleComplexHilbertPairing_principal_singlePlace n hζ ε (.inr w) b _).trans
    (placeComplexHilbertPairing_complexPlace hw n hζ ε _ _)

variable [Algebra K ℂ]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] {P : SplitPinning G}
  {Q : WeylInvariantQuadraticForm P} {E : Type v} [Group E] (𝔈 : LatticeDatum P Q E)
  (pK : P.BaseChange ℂ)
  (θ : DualGroupPoints (Q.baseChange pK) n →* DualGroupPoints Q n)
  (hθ : ∀ ψ, θ (dualCentreCharacter (Q.baseChange pK) n ψ : DualGroupPoints (Q.baseChange pK) n) =
    (dualCentreCharacter Q n (latticeQuotientCharacterBaseChange pK Q n ψ) : DualGroupPoints Q n))
  {W : Type y} [Group W] (ρ : W →* IdelesModPrincipalPow K n) (τ : ComplexWeil →* W)
  (hρ : ∀ z, ρ (τ z) =
    QuotientGroup.mk' (principalIdeleModPow (K := K) (n := n)).range
      (complexPlaceIdeleModPow hw n (complexWeilPowerClass n z)))

/-- The homomorphism from the complex L-group of the base change of the lattice datum to `ℂ`
(`ComplexLGroup`, over the complex Weil group `ℂˣ`, with any character `εC` of `μₙ(ℂ)`) to the
global L-group extension over `W` of Gan–Gao §13.2, for a homomorphism `θ` of dual groups
compatible with the inclusions of the character groups into their centres and a homomorphism
`τ : ℂˣ → W` with `ρ ∘ τ` equal to the class in `ℂˣ/ℂˣⁿ` followed by the inclusion at `w`. -/
def complexPlaceLGroupLocalGlobal :
    ComplexLGroup n εC (𝔈.baseChange pK) →* NumberFieldGlobalLGroup 𝔈 n hζ ε ρ :=
  (𝔈.lGroupLocalGlobal pK n (ideleComplexHilbertPairing K n hζ ε)
    (ideleComplexHilbertPairing_pow K n hζ ε) (principalIdeleModPow (K := K) (n := n)).range
    (ideleComplexHilbertPairing_principal K n hζ ε) (ideleComplexHilbertPairing_swap K n hζ ε)
    (principalIdeleModPow (K := K) (n := n)) (principalIdeleModPow_mem_range K n)
    (complexLGroupPairing n εC) (complexPlaceIdeleModPow hw n)
    (ideleComplexHilbertPairing_complexPlaceIdeleModPow hw n hζ ε εC)
    (ideleComplexHilbertPairing_principal_complexPlaceIdeleModPow hw n hζ ε εC)
    (dualCentreCharacter Q n) (dualCentreCharacter (Q.baseChange pK) n) θ hθ ρ
    (complexWeilPowerClass n) τ hρ :)

/-- On the dual groups the homomorphism is `θ`. -/
theorem complexPlaceLGroupLocalGlobal_inl (c : DualGroupPoints (Q.baseChange pK) n) :
    complexPlaceLGroupLocalGlobal hw n hζ ε εC 𝔈 pK θ hθ ρ τ hρ
        ((complexLGroupExtension n εC (𝔈.baseChange pK)).inl c) =
      (numberFieldGlobalLGroupExtension 𝔈 n hζ ε ρ).inl (θ c) :=
  (𝔈.lGroupLocalGlobal_inl pK n (ideleComplexHilbertPairing K n hζ ε)
    (ideleComplexHilbertPairing_pow K n hζ ε) (principalIdeleModPow (K := K) (n := n)).range
    (ideleComplexHilbertPairing_principal K n hζ ε) (ideleComplexHilbertPairing_swap K n hζ ε)
    (principalIdeleModPow (K := K) (n := n)) (principalIdeleModPow_mem_range K n)
    (complexLGroupPairing n εC) (complexPlaceIdeleModPow hw n)
    (ideleComplexHilbertPairing_complexPlaceIdeleModPow hw n hζ ε εC)
    (ideleComplexHilbertPairing_principal_complexPlaceIdeleModPow hw n hζ ε εC)
    (dualCentreCharacter Q n) (dualCentreCharacter (Q.baseChange pK) n) θ hθ ρ
    (complexWeilPowerClass n) τ hρ c :)

/-- The homomorphism covers `τ`. -/
theorem complexPlaceLGroupLocalGlobal_rightHom (z : ComplexLGroup n εC (𝔈.baseChange pK)) :
    (numberFieldGlobalLGroupExtension 𝔈 n hζ ε ρ).rightHom
        (complexPlaceLGroupLocalGlobal hw n hζ ε εC 𝔈 pK θ hθ ρ τ hρ z) =
      τ ((complexLGroupExtension n εC (𝔈.baseChange pK)).rightHom z) :=
  rfl

/-- The homomorphism carries the canonical splitting of the complex L-group extension over the
kernel of `ℂˣ → ℂˣ/ℂˣⁿ` to the canonical splitting of the global L-group extension over the kernel
of `ρ`. -/
theorem complexPlaceLGroupLocalGlobal_kerSplitting (x : (complexWeilPowerClass n).ker) :
    complexPlaceLGroupLocalGlobal hw n hζ ε εC 𝔈 pK θ hθ ρ τ hρ
        (complexLGroupKerSplitting n εC (𝔈.baseChange pK) x) =
      numberFieldGlobalLGroupKerSplitting 𝔈 n hζ ε ρ
        ⟨τ x, pullbackMap_mem_ker (complexWeilPowerClass n) ρ τ
          ((QuotientGroup.mk' (principalIdeleModPow (K := K) (n := n)).range).comp
            (complexPlaceIdeleModPow hw n)) hρ x⟩ :=
  (𝔈.lGroupLocalGlobal_kerSplitting pK n (ideleComplexHilbertPairing K n hζ ε)
    (ideleComplexHilbertPairing_pow K n hζ ε) (principalIdeleModPow (K := K) (n := n)).range
    (ideleComplexHilbertPairing_principal K n hζ ε) (ideleComplexHilbertPairing_swap K n hζ ε)
    (principalIdeleModPow (K := K) (n := n)) (principalIdeleModPow_mem_range K n)
    (complexLGroupPairing n εC) (complexPlaceIdeleModPow hw n)
    (ideleComplexHilbertPairing_complexPlaceIdeleModPow hw n hζ ε εC)
    (ideleComplexHilbertPairing_principal_complexPlaceIdeleModPow hw n hζ ε εC)
    (dualCentreCharacter Q n) (dualCentreCharacter (Q.baseChange pK) n) θ hθ ρ
    (complexWeilPowerClass n) τ hρ x :)

include hρ in
omit [Algebra K ℂ] in
/-- `τ` takes values in the kernel of `ρ`, since `ℂˣ/ℂˣⁿ` is trivial. -/
theorem complexPlace_mem_ker (z : ComplexWeil) : τ z ∈ ρ.ker := by
  have h1 : complexWeilPowerClass n z = 1 := by
    rw [← MonoidHom.mem_ker, complexWeilPowerClass_ker]
    exact Subgroup.mem_top z
  rw [MonoidHom.mem_ker, hρ, h1, map_one, map_one]

/-- The image of the splitting of the complex L-group extension over all of `ℂˣ` is the
canonical splitting of the global L-group extension at `τ`. -/
theorem complexPlaceLGroupLocalGlobal_splitting (z : ComplexWeil) :
    complexPlaceLGroupLocalGlobal hw n hζ ε εC 𝔈 pK θ hθ ρ τ hρ
        (complexLGroupSplitting n εC (𝔈.baseChange pK) z) =
      numberFieldGlobalLGroupKerSplitting 𝔈 n hζ ε ρ
        ⟨τ z, complexPlace_mem_ker hw n ρ τ hρ z⟩ :=
  complexPlaceLGroupLocalGlobal_kerSplitting hw n hζ ε εC 𝔈 pK θ hθ ρ τ hρ
    ⟨z, by rw [complexWeilPowerClass_ker]; exact Subgroup.mem_top z⟩

end Complex

end Langlands.Covering.BrylinskiDeligne
