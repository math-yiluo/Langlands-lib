import Langlands.Covering.KazhdanPatterson.AdelicTameLevels
import Langlands.Covering.BrylinskiDeligne.TorusK2Cover
import Langlands.KTheory.NumberFieldHilbertSteinberg

/-! # The adelic Kazhdan–Patterson construction on number field completions -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter IsDedekindDomain KTheory NumberField ValuativeRel
open GlobalClassFieldTheory.Reciprocity
open Langlands.ClassFieldTheory.Local (discreteLocalValuation)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- The valuation subring at a finite place and the whole field at an infinite place. -/
def kpNumberFieldIntegralRings : ∀ v : KTheory.NumberFieldPlace K, Subring (placeCompletion K v)
  | .inl v => (discreteLocalValuation (HeightOneSpectrum.adicAbv K v).Completion).valuationSubring.toSubring
  | .inr _ => ⊤

local notation "V" => KTheory.NumberFieldPlace K
local notation "E" => placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

/-- The scalar diagonal into the restricted product of all completions. -/
def kpNumberFieldAdeleDiagonal : K →+* (Πʳ v : V, [E v, O v]) where
  toFun x := ⟨fun v => algebraMap K (E v) x, by
    by_cases hx : x = 0
    · subst x
      exact Eventually.of_forall fun v => by
        beta_reduce
        rw [map_zero]
        exact (O v).zero_mem
    · rw [eventually_cofinite]
      refine ((eventually_cofinite.mp (eventually_adicAbv_eq_one hx)).image Sum.inl).subset ?_
      rintro (v | w) hv
      · refine ⟨v, fun h => hv ?_, rfl⟩
        change discreteLocalValuation (HeightOneSpectrum.adicAbv K v).Completion
          (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x) ≤ 1
        rw [← map_one (discreteLocalValuation (HeightOneSpectrum.adicAbv K v).Completion),
          ← Valuation.vle_iff_le (discreteLocalValuation (HeightOneSpectrum.adicAbv K v).Completion),
          finitePlaceCompletion_vle_iff, norm_algebraMap_finitePlaceCompletion, norm_one, h]
      · exact (hv (Subring.mem_top _)).elim⟩
  map_one' := by
    apply RestrictedProduct.ext
    exact fun v => map_one (algebraMap K (E v))
  map_mul' x y := by
    apply RestrictedProduct.ext
    exact fun v => map_mul (algebraMap K (E v)) x y
  map_zero' := by
    apply RestrictedProduct.ext
    exact fun v => map_zero (algebraMap K (E v))
  map_add' x y := by
    apply RestrictedProduct.ext
    exact fun v => map_add (algebraMap K (E v)) x y

@[simp]
theorem kpNumberFieldAdeleDiagonal_apply (x : K) (v : V) :
    kpNumberFieldAdeleDiagonal x v = algebraMap K (E v) x := rfl

/-- The finite places at which the degree has absolute value one. -/
def kpNumberFieldTamePlaces (n : ℕ) : Set V :=
  {v | Sum.elim (fun p => HeightOneSpectrum.adicAbv K p (n : K) = 1) (fun _ => False) v}

private theorem eventually_kpNumberFieldTamePlaces (n : ℕ) [NeZero n] :
    ∀ᶠ v : V in cofinite, v ∈ kpNumberFieldTamePlaces n := by
  have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [eventually_cofinite]
  refine (((eventually_cofinite.mp (eventually_adicAbv_eq_one hn)).image Sum.inl).union
    (Set.finite_range Sum.inr)).subset ?_
  rintro (v | w) hv
  · exact Or.inl ⟨v, hv, rfl⟩
  · exact Or.inr ⟨w, rfl⟩

private theorem mem_finitePlaceUnits_of_integral_unit (v : HeightOneSpectrum (𝓞 K))
    (x : (HeightOneSpectrum.adicAbv K v).Completionˣ)
    (hx : x ∈ (O (.inl v)).toSubmonoid.units) : x ∈ finitePlaceUnits v := by
  let d := discreteLocalValuation (HeightOneSpectrum.adicAbv K v).Completion
  have h₁ : d (x : (HeightOneSpectrum.adicAbv K v).Completion) ≤ 1 := hx.1
  have h₂ : d ((x⁻¹ : (HeightOneSpectrum.adicAbv K v).Completionˣ) :
      (HeightOneSpectrum.adicAbv K v).Completion) ≤ 1 := hx.2
  rw [Units.val_inv_eq_inv_val, map_inv₀] at h₂
  have hpos : 0 < d (x : (HeightOneSpectrum.adicAbv K v).Completion) :=
    pos_iff_ne_zero.mpr ((map_ne_zero d).mpr x.ne_zero)
  exact (Valuation.mem_unitGroup_iff (HeightOneSpectrum.adicAbv K v).Completion d x).mpr
    (le_antisymm h₁ ((inv_le_one₀ hpos).mp h₂))

section ArithmeticPairing

variable {n : ℕ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty)

/-- The arithmetic pairing at each place, with common codomain `rootsOfUnity n K`. -/
def kpNumberFieldPlacePairing (v : V) : (E v)ˣ →* (E v)ˣ →* rootsOfUnity n K :=
  (placeSteinbergSymbol hζ v).toPairing

private theorem kpNumberFieldPlacePairing_integral_units (v : V) (hv : v ∈ kpNumberFieldTamePlaces n)
    (a : (E v)ˣ) (ha : a ∈ (O v).toSubmonoid.units)
    (b : (E v)ˣ) (hb : b ∈ (O v).toSubmonoid.units) : kpNumberFieldPlacePairing hζ v a b = 1 := by
  rcases v with v | w
  · exact finitePlaceSteinbergSymbol_units v hζ hv
      (mem_finitePlaceUnits_of_integral_unit v a ha) (mem_finitePlaceUnits_of_integral_unit v b hb)
  · exact False.elim hv

/-- The product formula on rational pairs evaluated at all completions. -/
theorem kpNumberFieldPlacePairing_product (a b : Kˣ) :
    ∏ᶠ v : V,
      kpNumberFieldPlacePairing hζ v
        (Units.map (adeleDiagonalAt O kpNumberFieldAdeleDiagonal v).toMonoidHom a)
        (Units.map (adeleDiagonalAt O kpNumberFieldAdeleDiagonal v).toMonoidHom b) = 1 :=
  finprod_placeSteinbergSymbol hζ a b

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

/-- The determinant-twisted restricted product on all completions, with
    supplied integral special-linear splittings at the tame places. -/
def kpNumberFieldAdelicCocycleData :
    RestrictedProductCocycleData (adelicTameLinearLevel O (kpNumberFieldTamePlaces n) r) (rootsOfUnity n K) :=
  steinbergAdelicKPCocycleData O (kpNumberFieldTamePlaces n) hJ (kpNumberFieldPlacePairing hζ)
    (kpNumberFieldPlacePairing_integral_units hζ) c hc ρ s hs

variable (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
    (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection r K))

/-- The homomorphic lift over the actual rational diagonal. The local
    torus defects have the inverse-symbol values, and the rational
    torus-quotient projection supplies descent. -/
def kpNumberFieldAdelicRationalLift : GeneralLinear r K →*
    (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension :=
  steinbergAdelicKPRationalSplitting O kpNumberFieldAdeleDiagonal (kpNumberFieldTamePlaces n)
    (eventually_kpNumberFieldTamePlaces n) hJ (kpNumberFieldPlacePairing hζ)
    (kpNumberFieldPlacePairing_integral_units hζ) c hc ρ s hs n
    (Nat.cast_ne_zero.mpr (NeZero.ne n))
    (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
    hcoeff (kpNumberFieldPlacePairing_product hζ) hTor

/-- The projection of this splitting is the diagonal of the rational group. -/
theorem kpNumberFieldAdelicRationalLift_right (g : GeneralLinear r K) :
    (kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor g).right =
      adelicLinearDiagonal O kpNumberFieldAdeleDiagonal
        (eventually_le_adelicTameLinearLevel O (kpNumberFieldTamePlaces n)
          (eventually_kpNumberFieldTamePlaces n)) g :=
  rfl

end ArithmeticPairing

namespace WeilHilbertSymbol

variable {n : ℕ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty)

/-- The Hilbert pairing of the Kazhdan–Patterson references at each place,
    with common codomain `rootsOfUnity n K`. It is the inverse of the
    arithmetic pairing: the arithmetic Artin map of the second argument acts
    on an `n`-th root of the first. -/
def kpNumberFieldPlacePairing (v : V) : (E v)ˣ →* (E v)ˣ →* rootsOfUnity n K :=
  (placeSteinbergSymbol hζ v).toPairing⁻¹

/-- The source pairing is the arithmetic symbol with its arguments exchanged. -/
theorem kpNumberFieldPlacePairing_apply (v : V) (a b : (E v)ˣ) :
    kpNumberFieldPlacePairing hζ v a b = placeSteinbergSymbol hζ v b a := by
  rw [SteinbergSymbol.swap]
  rfl

private theorem kpNumberFieldPlacePairing_integral_units (v : V) (hv : v ∈ kpNumberFieldTamePlaces n)
    (a : (E v)ˣ) (ha : a ∈ (O v).toSubmonoid.units)
    (b : (E v)ˣ) (hb : b ∈ (O v).toSubmonoid.units) : kpNumberFieldPlacePairing hζ v a b = 1 := by
  rw [kpNumberFieldPlacePairing_apply]
  rcases v with v | w
  · exact finitePlaceSteinbergSymbol_units v hζ hv
      (mem_finitePlaceUnits_of_integral_unit v b hb) (mem_finitePlaceUnits_of_integral_unit v a ha)
  · exact False.elim hv

/-- The product formula on rational pairs evaluated at all completions,
    from Hilbert reciprocity with the arguments exchanged. -/
theorem kpNumberFieldPlacePairing_product (a b : Kˣ) :
    ∏ᶠ v : V,
      kpNumberFieldPlacePairing hζ v
        (Units.map (adeleDiagonalAt O kpNumberFieldAdeleDiagonal v).toMonoidHom a)
        (Units.map (adeleDiagonalAt O kpNumberFieldAdeleDiagonal v).toMonoidHom b) = 1 := by
  simp only [kpNumberFieldPlacePairing_apply]
  exact finprod_placeSteinbergSymbol hζ b a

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

/-- The determinant-twisted restricted product on all completions, with
    supplied integral special-linear splittings at the tame places. -/
def kpNumberFieldAdelicCocycleData :
    RestrictedProductCocycleData (adelicTameLinearLevel O (kpNumberFieldTamePlaces n) r) (rootsOfUnity n K) :=
  steinbergAdelicKPCocycleData O (kpNumberFieldTamePlaces n) hJ (kpNumberFieldPlacePairing hζ)
    (kpNumberFieldPlacePairing_integral_units hζ) c hc ρ s hs

variable (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
    (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection r K))

/-- The homomorphic lift over the actual rational diagonal. The local
    torus defects have the inverse-symbol values, and the rational
    torus-quotient projection supplies descent. -/
def kpNumberFieldAdelicRationalLift : GeneralLinear r K →*
    (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension :=
  steinbergAdelicKPRationalSplitting O kpNumberFieldAdeleDiagonal (kpNumberFieldTamePlaces n)
    (eventually_kpNumberFieldTamePlaces n) hJ (kpNumberFieldPlacePairing hζ)
    (kpNumberFieldPlacePairing_integral_units hζ) c hc ρ s hs n
    (Nat.cast_ne_zero.mpr (NeZero.ne n))
    (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
    hcoeff (kpNumberFieldPlacePairing_product hζ) hTor

/-- The projection of this splitting is the diagonal of the rational group. -/
theorem kpNumberFieldAdelicRationalLift_right (g : GeneralLinear r K) :
    (kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor g).right =
      adelicLinearDiagonal O kpNumberFieldAdeleDiagonal
        (eventually_le_adelicTameLinearLevel O (kpNumberFieldTamePlaces n)
          (eventually_kpNumberFieldTamePlaces n)) g :=
  rfl

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
