import Langlands.Covering.KazhdanPatterson.KPAdelicPowerCharacter
import Langlands.Covering.KazhdanPatterson.KPLevelNormalizedBruhat

/-! # Local components of the adelic power-coroot characters -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter NumberField IsDedekindDomain Langlands.Global KTheory
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection sectionMap)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}

local notation "V" => NumberFieldPlace K
local notation "F" => placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

/-- Include the multiplicative group of a Hilbert-symbol completion in the ideles. -/
def kpPlaceIdeleInclusion (v : V) : (F v)ˣ →* Ideles K :=
  Units.map ((kpNumberFieldAdeleEquiv (K := K)).toMonoidHom.comp
    (RestrictedProduct.mulSingleMonoidHom (fun w : V => (O w).toSubmonoid) v))

private theorem eval_kpPlaceIdeleInclusion (v w : V) (a : (F v)ˣ) :
    Units.map ((RestrictedProduct.evalRingHom F w).comp
      (kpNumberFieldAdeleEquiv (K := K)).symm.toRingHom).toMonoidHom (kpPlaceIdeleInclusion v a) =
        Pi.mulSingle (M := fun q : V => (F q)ˣ) v a w := by
  apply Units.ext
  change ((kpNumberFieldAdeleEquiv (K := K)).symm
    (kpNumberFieldAdeleEquiv (RestrictedProduct.mulSingle (fun q : V => (O q).toSubmonoid) v a.val))) w =
      (Pi.mulSingle (M := fun q : V => (F q)ˣ) v a w).val
  rw [RingEquiv.symm_apply_apply]
  by_cases h : w = v
  · subst w
    rw [RestrictedProduct.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h, Pi.mulSingle_eq_of_ne h]
    rfl

/-- At a finite place the inclusion is the usual finite idele inclusion after transporting
the unit through the comparison of the two completion models. -/
theorem kpPlaceIdeleInclusion_inl (v : Langlands.Global.FinitePlace K) (a : (F (.inl v))ˣ) :
    kpPlaceIdeleInclusion (.inl v) a =
      finiteIdeleInclusion K v (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom a) := by
  apply Units.ext
  apply Prod.ext
  · funext w
    change RestrictedProduct.mulSingle (fun q : V => (O q).toSubmonoid) (.inl v) a.val (.inr w) = 1
    rw [RestrictedProduct.mulSingle_eq_of_ne _ _ (by simp)]
  · apply FiniteAdeleRing.ext K
    intro w
    change finitePlaceCompletionRingEquiv w
      (RestrictedProduct.mulSingle (fun q : V => (O q).toSubmonoid) (.inl v) a.val (.inl w)) =
        Pi.mulSingle (M := fun q : Langlands.Global.FinitePlace K => q.adicCompletion K)
          v (finitePlaceCompletionRingEquiv v a.val) w
    by_cases h : w = v
    · subst w
      rw [RestrictedProduct.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ (Sum.inl_injective.ne h),
        Pi.mulSingle_eq_of_ne h]
      exact map_one (finitePlaceCompletionRingEquiv w)

/-- At an archimedean place the two inclusion maps use the same completion. -/
theorem kpPlaceIdeleInclusion_inr (v : Langlands.Global.InfinitePlace K)
    (a : (NumberField.InfinitePlace.Completion v)ˣ) :
    kpPlaceIdeleInclusion (.inr v) a = infiniteIdeleInclusion K v a := by
  apply Units.ext
  apply Prod.ext
  · funext w
    change RestrictedProduct.mulSingle (fun q : V => (O q).toSubmonoid) (.inr v) a.val (.inr w) =
      Pi.mulSingle (M := fun q : Langlands.Global.InfinitePlace K => q.Completion) v a.val w
    by_cases h : w = v
    · subst w
      erw [RestrictedProduct.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · erw [RestrictedProduct.mulSingle_eq_of_ne _ _ (Sum.inr_injective.ne h), Pi.mulSingle_eq_of_ne h]
      rfl
  · apply FiniteAdeleRing.ext K
    intro w
    change finitePlaceCompletionRingEquiv w
      (RestrictedProduct.mulSingle (fun q : V => (O q).toSubmonoid) (.inr v) a.val (.inl w)) = 1
    erw [RestrictedProduct.mulSingle_eq_of_ne _ _ (show (Sum.inl w : V) ≠ .inr v by simp)]
    exact map_one (finitePlaceCompletionRingEquiv w)

section Coroot

variable {A : Type u} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

/-- On a one-place idele the adelic coroot word is the embedded local coroot word if the other
local words at the unit parameter are the identity. -/
theorem kpAdelicCorootLift_placeIdeleInclusion (hA : ∀ a : A, a ^ n = 1)
    {i j : Fin r} (hij : i ≠ j)
    (hone : ∀ w : V, kpLocalCorootLift (D.localCocycle w) n hij 1 = 1)
    (v : V) (a : (F v)ˣ) :
    kpAdelicCorootLift D hij (kpPlaceIdeleInclusion v a) =
      D.localEmbedding v (kpLocalCorootLift (D.localCocycle v) n hij a) := by
  obtain ⟨x, hx, hxv⟩ := exists_kpAdelicCorootLift_family D hA hij (kpPlaceIdeleInclusion v a)
  rw [← hx]
  apply congrArg D.coverMap
  apply RestrictedProduct.ext
  intro w
  change x w = RestrictedProduct.mulSingle D.liftedLevel v
    (kpLocalCorootLift (D.localCocycle v) n hij a) w
  rw [hxv, eval_kpPlaceIdeleInclusion]
  by_cases h : w = v
  · subst w
    rw [Pi.mulSingle_eq_same, RestrictedProduct.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne h, hone w, RestrictedProduct.mulSingle_eq_of_ne _ _ h]

end Coroot

namespace WeilHilbertSymbol

variable (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

private theorem degree_ne_zero (v : V) : (n : F v) ≠ 0 := by
  intro h
  have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  apply hn
  apply (algebraMap K (F v)).injective
  rw [map_natCast, map_zero, h]

omit [NumberField K] [NeZero n] in
private theorem coefficient_pow (a : rootsOfUnity n K) : a ^ n = 1 :=
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)

private theorem placePairing_skew (v : V) (a b : (F v)ˣ) :
    (kpNumberFieldPlacePairing hζ v)⁻¹ a b * (kpNumberFieldPlacePairing hζ v)⁻¹ b a = 1 := by
  simp only [kpNumberFieldPlacePairing, inv_inv]
  change placeSteinbergSymbol hζ v a b * placeSteinbergSymbol hζ v b a = 1
  rw [SteinbergSymbol.swap (placeSteinbergSymbol hζ v) a b, mul_inv_cancel]

/-- The normalized Bruhat cocycle at a place with the common number field coefficient group. -/
def kpNumberFieldLocalBruhatCocycle (v : V) : CentralTwoCocycle (GeneralLinear r (F v)) (rootsOfUnity n K) :=
  steinbergKPCocycle (hc v) (ρ v) n (degree_ne_zero v) coefficient_pow (kpNumberFieldPlacePairing hζ v) c

local notation "Q" => kpNumberFieldLocalBruhatCocycle hζ c hc ρ

/-- The local cocycle of the adelic cover in normalized Bruhat coordinates. -/
def kpNumberFieldLocalBruhatEquiv (v : V) :
    ((D₀).localCocycle v).Extension ≃* (Q v).Extension :=
  kpLevelNormalizedBruhatEquiv (hc v) (ρ v) (s v) (degree_ne_zero v) coefficient_pow
    (kpNumberFieldPlacePairing hζ v) c

local notation "e" => kpNumberFieldLocalBruhatEquiv hζ c hc ρ hJ s hs

include hcoeff in
theorem kpNumberFieldLocalBruhatCocycle_diagonal (v : V) (t u : Fin r → (F v)ˣ) :
    Q v (diagonalUnits t, diagonalUnits u) = torusPairing (kpNumberFieldPlacePairing hζ v) c t u :=
  steinbergKPCocycle_diagonal (hc v) (ρ v) n (degree_ne_zero v) coefficient_pow
    (kpNumberFieldPlacePairing hζ v) c (fun k => hcoeff v (TypeARoot.simple k))
    (placePairing_skew hζ v) t u

include hcoeff in
private theorem localPowerCoroot_section (v : V) {i j : Fin r} (hij : i ≠ j) (a : (F v)ˣ) :
    e v (kpLocalCorootLift ((D₀).localCocycle v) n hij (a ^ n)) =
      sectionMap (Q v) (diagonalUnits (kpRootDiagonal i j a ^ n)) :=
  kpLevelNormalizedBruhatEquiv_powerCoroot (hc v) (ρ v) (s v) (degree_ne_zero v) coefficient_pow
    (kpNumberFieldPlacePairing hζ v) c (hcoeff v) (placePairing_skew hζ v) hij a

include hcoeff in
/-- Evaluation of the adelic power coroot on an idele supported at one place is the image of
the Bruhat torus section at that place. -/
theorem kpAdelicPowerCoroot_placeIdeleInclusion (v : V) {i j : Fin r} (hij : i ≠ j) (a : (F v)ˣ) :
    (kpAdelicPowerCoroot D₀ c hij (kpPlaceIdeleInclusion v a)).val =
      (D₀).localEmbedding v ((e v).symm (sectionMap (Q v) (diagonalUnits (kpRootDiagonal i j a ^ n)))) := by
  have hone (w : V) : kpLocalCorootLift ((D₀).localCocycle w) n hij 1 = 1 := by
    refine (e w).injective ?_
    rw [map_one]
    change _ = sectionMap (Q w) 1
    simpa only [one_pow, map_one] using localPowerCoroot_section hζ c hc ρ hJ s hs hcoeff w hij 1
  change kpAdelicCorootLift D₀ hij (kpPlaceIdeleInclusion v a ^ n) = _
  rw [← map_pow, kpAdelicCorootLift_placeIdeleInclusion D₀ coefficient_pow hij hone]
  apply congrArg ((D₀).localEmbedding v)
  apply (e v).injective
  rw [MulEquiv.apply_symm_apply]
  exact localPowerCoroot_section hζ c hc ρ hJ s hs hcoeff v hij a

include hcoeff in
/-- The local Bruhat section on the powered coroot, embedded in the adelic power-center
preimage. -/
def kpNumberFieldLocalPowerCoroot (v : V) {i j : Fin r} (hij : i ≠ j) (a : (F v)ˣ) :
    kpPowerCenterPreimage D₀ c :=
  ⟨(D₀).localEmbedding v ((e v).symm (sectionMap (Q v) (diagonalUnits (kpRootDiagonal i j a ^ n)))),
    kpAdelicPowerCoroot_placeIdeleInclusion hζ c hc ρ hJ s hs hcoeff v hij a ▸
      (kpAdelicPowerCoroot D₀ c hij (kpPlaceIdeleInclusion v a)).property⟩

section HeckeComponents

variable [∀ v, TopologicalSpace
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
    Set ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v)))
  (σ : RationalGL K r →* (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
    (σ γ) = AdelicGL.rational K r γ)
  (ε : rootsOfUnity n K →* ℂˣ)
  (ω : kpPowerCenterPreimage (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c →* ℂˣ)
  (hω : IsKPEisensteinCharacter (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c σ ε ω)

local notation "χ" => kpAdelicPowerHeckeCharacter hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ ε ω hω

private theorem kpAdelicPowerHeckeCharacter_place (v : V) {i j : Fin r} (hij : i ≠ j) (a : (F v)ˣ) :
    χ hij (ideleClassMap K (kpPlaceIdeleInclusion v a)) =
      ω (kpNumberFieldLocalPowerCoroot hζ c hc ρ hJ s hs hcoeff v hij a) := by
  rw [kpAdelicPowerHeckeCharacter_class]
  exact congrArg ω (Subtype.ext (kpAdelicPowerCoroot_placeIdeleInclusion hζ c hc ρ hJ s hs hcoeff v hij a))

/-- The finite component evaluates the inducing character on the embedded local power
coroot, with the input transported to the finite adele completion model. -/
theorem kpAdelicPowerHeckeCharacter_finiteComponent {i j : Fin r} (hij : i ≠ j)
    (v : Langlands.Global.FinitePlace K) (a : (F (.inl v))ˣ) :
    (χ hij).finiteComponent v (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom a) =
      ω (kpNumberFieldLocalPowerCoroot hζ c hc ρ hJ s hs hcoeff (.inl v) hij a) := by
  change χ hij (ideleClassMap K (finiteIdeleInclusion K v _)) = _
  rw [← kpPlaceIdeleInclusion_inl v a]
  exact kpAdelicPowerHeckeCharacter_place hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ ε ω hω (.inl v) hij a

/-- The archimedean component evaluates the inducing character on the embedded local
power coroot. -/
theorem kpAdelicPowerHeckeCharacter_infiniteComponent {i j : Fin r} (hij : i ≠ j)
    (v : Langlands.Global.InfinitePlace K) (a : (NumberField.InfinitePlace.Completion v)ˣ) :
    (χ hij).infiniteComponent v a =
      ω (kpNumberFieldLocalPowerCoroot hζ c hc ρ hJ s hs hcoeff (.inr v) hij a) := by
  change χ hij (ideleClassMap K (infiniteIdeleInclusion K v a)) = _
  rw [← kpPlaceIdeleInclusion_inr v a]
  exact kpAdelicPowerHeckeCharacter_place hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ ε ω hω (.inr v) hij a

end HeckeComponents

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
