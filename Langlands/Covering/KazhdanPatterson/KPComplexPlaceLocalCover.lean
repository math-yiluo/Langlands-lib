import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicCover
import Langlands.Covering.KazhdanPatterson.ComplexCover

/-! # The factor of the adelic Kazhdan–Patterson cover at a complex place -/

noncomputable section

namespace Langlands.KazhdanPatterson

open IsDedekindDomain KTheory NumberField
open Matrix (SpecialLinearGroup)
open NormalizedTwoCocycle.Extension (inl)
open CentralTwoCocycle (levelCochain)

attribute [local instance] trivialCoefficientAction

universe u

section TrivialSymbol

variable {F A : Type u} [Field F] [CommGroup A] {r : ℕ}
  (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
  (ρ : (typeASteinbergProjection r F).ker →* A)
  {J : Subgroup (SpecialLinearGroup (Fin (r + 1)) F)}
  (s : J →* (steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ).Extension)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)

/-- The coefficient coordinate of `s`, extended by one outside its level, read on the linear group
through the determinant embedding into the special linear group of rank `r + 1`. -/
def kpLevelLinearCochain (g : GeneralLinear r F) : A :=
  levelCochain (steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ) s (determinantEmbedding g)

theorem kpLevelLinearCochain_one : kpLevelLinearCochain hc ρ s (1 : GeneralLinear r F) = 1 := by
  rw [kpLevelLinearCochain, map_one, CentralTwoCocycle.levelCochain_one]

/-- When the kernel homomorphism and the determinant pairing are trivial, the determinant-twisted
pullback of the level-normalized Steinberg pushout is the coboundary of `kpLevelLinearCochain`. -/
theorem kpPullbackLevelCocycle_of_trivial (hρ : ρ = 1) (hH : H = 1) (g h : GeneralLinear r F) :
    kpPullbackCocycle ((steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ).levelNormalizedCocycle s)
        H c (g, h) =
      kpLevelLinearCochain hc ρ s g * kpLevelLinearCochain hc ρ s h /
        kpLevelLinearCochain hc ρ s (g * h) := by
  subst hρ hH
  simp [kpPullbackCocycle, twistedPullbackCocycle, kpLevelLinearCochain, steinbergPushoutCocycle]
  exact (CentralTwoCocycle.levelNormalizedCocycle_apply _ s _ _).trans (mul_one _)

/-- **The Kazhdan–Patterson cover with trivial symbol data is a product.** When the kernel
homomorphism `ρ` and the determinant pairing `H` are trivial, the determinant-twisted pullback of the
level-normalized Steinberg pushout is isomorphic to the direct product `A × GL_r(F)`: the element
with coordinates `(a, g)` goes to `(a · b(g), g)`, with `b = kpLevelLinearCochain hc ρ s`. The
isomorphism is the identity on `A` and lies over the identity of the linear group. -/
def kpTrivialSymbolCoverEquiv (hρ : ρ = 1) (hH : H = 1) :
    (kpPullbackCocycle
        ((steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ).levelNormalizedCocycle s) H c).Extension ≃*
      A × GeneralLinear r F where
  toFun x := (x.left * kpLevelLinearCochain hc ρ s x.right, x.right)
  invFun p := ⟨p.1 / kpLevelLinearCochain hc ρ s p.2, p.2⟩
  left_inv x := by
    apply NormalizedTwoCocycle.Extension.ext
    · exact mul_div_cancel_right _ _
    · rfl
  right_inv p := by
    apply Prod.ext
    · exact div_mul_cancel _ _
    · rfl
  map_mul' x y := by
    apply Prod.ext
    · change x.left * y.left *
          kpPullbackCocycle ((steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ).levelNormalizedCocycle s)
            H c (x.right, y.right) * kpLevelLinearCochain hc ρ s (x.right * y.right) =
        x.left * kpLevelLinearCochain hc ρ s x.right * (y.left * kpLevelLinearCochain hc ρ s y.right)
      rw [kpPullbackLevelCocycle_of_trivial hc ρ s H c hρ hH, mul_assoc (x.left * y.left),
        div_mul_cancel]
      ac_rfl
    · rfl

@[simp]
theorem kpTrivialSymbolCoverEquiv_apply (hρ : ρ = 1) (hH : H = 1)
    (x : (kpPullbackCocycle
        ((steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ).levelNormalizedCocycle s) H c).Extension) :
    kpTrivialSymbolCoverEquiv hc ρ s H c hρ hH x = (x.left * kpLevelLinearCochain hc ρ s x.right, x.right) :=
  rfl

/-- The product isomorphism carries the central element `a` to `(a, 1)`. -/
theorem kpTrivialSymbolCoverEquiv_inl (hρ : ρ = 1) (hH : H = 1) (a : A) :
    kpTrivialSymbolCoverEquiv hc ρ s H c hρ hH (inl _ a) = (a, 1) := by
  rw [kpTrivialSymbolCoverEquiv_apply]
  change (a * kpLevelLinearCochain hc ρ s 1, 1) = (a, 1)
  rw [kpLevelLinearCochain_one, mul_one]

end TrivialSymbol

section ComplexPlace

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {w : InfinitePlace K} (hw : w.IsComplex)

include hw in
/-- At a complex place the arithmetic place pairing is trivial. -/
theorem kpNumberFieldPlacePairing_of_isComplex :
    kpNumberFieldPlacePairing hζ (.inr w) = 1 := by
  have hr : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr hw
  refine MonoidHom.ext fun a => MonoidHom.ext fun b => ?_
  change infinitePlaceSteinbergSymbol hζ w a b = 1
  simp only [infinitePlaceSteinbergSymbol, dite_eq_right hr]
  rfl

/-- The isomorphism of the `n`-th roots of unity of `K` with those of `ℂ` induced by the complex
embedding attached to `w`. -/
abbrev kpComplexPlaceRootsEquiv (w : InfinitePlace K) : rootsOfUnity n K ≃* rootsOfUnity n ℂ :=
  rootsOfUnityEquivOfRingHom w.embedding hζ

include hw in
/-- The isomorphism of `GL_r` of the completion at the complex place `w` with `GL_r(ℂ)`, induced by
the ring isomorphism `InfinitePlace.Completion.ringEquivComplexOfIsComplex` of the completion with
`ℂ` (the extension of the embedding attached to `w`). -/
def kpComplexPlaceLinearEquiv (r : ℕ) :
    GeneralLinear r (placeCompletion K (.inr w)) ≃* GeneralLinear r ℂ :=
  Units.mapEquiv (RingEquiv.mapMatrix (m := Fin r)
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw)).toMulEquiv

variable {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hρ : ρ (.inr w) = 1)

include hw

/-- **The factor of the adelic cover at a complex place is a product.** At a complex place `w`, if
the supplied kernel homomorphism at `w` is trivial, the factor at `w` of
`kpNumberFieldAdelicCocycleData` with the arithmetic pairings is isomorphic to the direct product of
the `n`-th roots of unity of `K` with `GL_r` of the completion, by `kpTrivialSymbolCoverEquiv`; the
place pairing at `w` is trivial (`kpNumberFieldPlacePairing_of_isComplex`). The isomorphism is the
identity on the roots of unity and lies over the identity of the linear group. -/
def kpComplexPlaceCoverEquiv :
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle (.inr w)).Extension ≃*
      rootsOfUnity n K × GeneralLinear r (placeCompletion K (.inr w)) :=
  kpTrivialSymbolCoverEquiv (hc (.inr w)) (ρ (.inr w)) (s (.inr w))
    (kpNumberFieldPlacePairing hζ (.inr w)) c hρ (kpNumberFieldPlacePairing_of_isComplex hζ hw)

theorem kpComplexPlaceCoverEquiv_inl (a : rootsOfUnity n K) :
    kpComplexPlaceCoverEquiv hζ hw c hc ρ hJ s hs hρ (inl _ a) = (a, 1) :=
  kpTrivialSymbolCoverEquiv_inl _ _ _ _ _ _ _ a

theorem kpComplexPlaceCoverEquiv_snd
    (x : ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle (.inr w)).Extension) :
    (kpComplexPlaceCoverEquiv hζ hw c hc ρ hJ s hs hρ x).2 = x.right :=
  rfl

/-- The homomorphic section of the factor at the complex place `w`: the inverse of
`kpComplexPlaceCoverEquiv` on the elements `(1, g)`. -/
def kpComplexPlaceSplitting :
    GeneralLinear r (placeCompletion K (.inr w)) →*
      ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle (.inr w)).Extension :=
  (kpComplexPlaceCoverEquiv hζ hw c hc ρ hJ s hs hρ).symm.toMonoidHom.comp
    (MonoidHom.inr _ _)

/-- The section lies over the identity of the linear group. -/
theorem kpComplexPlaceSplitting_right (g : GeneralLinear r (placeCompletion K (.inr w))) :
    (kpComplexPlaceSplitting hζ hw c hc ρ hJ s hs hρ g).right = g :=
  rfl

/-- **The factor at a complex place as the split complex cover.** The composite of
`kpComplexPlaceCoverEquiv` with the isomorphisms `kpComplexPlaceRootsEquiv` of the coefficients and
`kpComplexPlaceLinearEquiv` of the linear groups, onto `ComplexCover r n`. -/
def kpComplexPlaceComplexCoverEquiv :
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle (.inr w)).Extension ≃*
      ComplexCover r n :=
  (kpComplexPlaceCoverEquiv hζ hw c hc ρ hJ s hs hρ).trans
    (MulEquiv.prodCongr (kpComplexPlaceRootsEquiv hζ w) (kpComplexPlaceLinearEquiv hw r))

theorem kpComplexPlaceComplexCoverEquiv_inl (a : rootsOfUnity n K) :
    kpComplexPlaceComplexCoverEquiv hζ hw c hc ρ hJ s hs hρ (inl _ a) =
      (kpComplexPlaceRootsEquiv hζ w a, 1) := by
  rw [kpComplexPlaceComplexCoverEquiv, MulEquiv.trans_apply, kpComplexPlaceCoverEquiv_inl]
  exact Prod.ext rfl (map_one (kpComplexPlaceLinearEquiv hw r))

theorem kpComplexPlaceComplexCoverEquiv_snd
    (x : ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle (.inr w)).Extension) :
    (kpComplexPlaceComplexCoverEquiv hζ hw c hc ρ hJ s hs hρ x).2 = kpComplexPlaceLinearEquiv hw r x.right :=
  rfl

end ComplexPlace

namespace WeilHilbertSymbol

section ComplexPlace

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {w : InfinitePlace K} (hw : w.IsComplex)

include hw in
/-- The source Hilbert pairing is trivial at a complex place. -/
theorem kpNumberFieldPlacePairing_of_isComplex :
    kpNumberFieldPlacePairing hζ (.inr w) = 1 := by
  change (KazhdanPatterson.kpNumberFieldPlacePairing hζ (.inr w))⁻¹ = 1
  rw [KazhdanPatterson.kpNumberFieldPlacePairing_of_isComplex hζ hw, inv_one]

variable {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hρ : ρ (.inr w) = 1)

include hw

/-- The complex-place factor of the adelic cocycle with the source Hilbert pairing is a product
when the supplied kernel homomorphism at `w` is trivial. -/
def kpComplexPlaceCoverEquiv :
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle (.inr w)).Extension ≃*
      rootsOfUnity n K × GeneralLinear r (placeCompletion K (.inr w)) :=
  kpTrivialSymbolCoverEquiv (hc (.inr w)) (ρ (.inr w)) (s (.inr w))
    (kpNumberFieldPlacePairing hζ (.inr w)) c hρ (kpNumberFieldPlacePairing_of_isComplex hζ hw)

theorem kpComplexPlaceCoverEquiv_inl (a : rootsOfUnity n K) :
    kpComplexPlaceCoverEquiv hζ hw c hc ρ hJ s hs hρ (inl _ a) = (a, 1) :=
  kpTrivialSymbolCoverEquiv_inl _ _ _ _ _ _ _ a

/-- The product isomorphism preserves the projection to the linear group. -/
theorem kpComplexPlaceCoverEquiv_snd
    (x : ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle (.inr w)).Extension) :
    (kpComplexPlaceCoverEquiv hζ hw c hc ρ hJ s hs hρ x).2 = x.right :=
  rfl

/-- The inverse product isomorphism on `(1, g)` gives the homomorphic section over the complex
place for the source Hilbert pairing. -/
def kpComplexPlaceSplitting :
    GeneralLinear r (placeCompletion K (.inr w)) →*
      ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle (.inr w)).Extension :=
  (kpComplexPlaceCoverEquiv hζ hw c hc ρ hJ s hs hρ).symm.toMonoidHom.comp
    (MonoidHom.inr _ _)

theorem kpComplexPlaceSplitting_right (g : GeneralLinear r (placeCompletion K (.inr w))) :
    (kpComplexPlaceSplitting hζ hw c hc ρ hJ s hs hρ g).right = g :=
  rfl

/-- The complex-place factor of the adelic cover with the source Hilbert pairing, identified with
`ComplexCover r n` using the embedding at `w` on roots of unity and the complex completion
isomorphism on the linear group. -/
def kpComplexPlaceComplexCoverEquiv :
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle (.inr w)).Extension ≃*
      ComplexCover r n :=
  (kpComplexPlaceCoverEquiv hζ hw c hc ρ hJ s hs hρ).trans
    (MulEquiv.prodCongr (kpComplexPlaceRootsEquiv hζ w) (kpComplexPlaceLinearEquiv hw r))

theorem kpComplexPlaceComplexCoverEquiv_inl (a : rootsOfUnity n K) :
    kpComplexPlaceComplexCoverEquiv hζ hw c hc ρ hJ s hs hρ (inl _ a) =
      (kpComplexPlaceRootsEquiv hζ w a, 1) := by
  rw [kpComplexPlaceComplexCoverEquiv, MulEquiv.trans_apply, kpComplexPlaceCoverEquiv_inl]
  exact Prod.ext rfl (map_one (kpComplexPlaceLinearEquiv hw r))

theorem kpComplexPlaceComplexCoverEquiv_snd
    (x : ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle (.inr w)).Extension) :
    (kpComplexPlaceComplexCoverEquiv hζ hw c hc ρ hJ s hs hρ x).2 =
      kpComplexPlaceLinearEquiv hw r x.right :=
  rfl

end ComplexPlace

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
