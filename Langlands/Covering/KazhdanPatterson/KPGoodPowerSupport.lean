import Langlands.Covering.KazhdanPatterson.KPArtinianRadical
import Langlands.Covering.KazhdanPatterson.KPGeneralPowerDescent
import Langlands.Covering.KazhdanPatterson.KPRegularPowerFiber

/-! # Good elements and power support in arbitrary Jordan type -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar determinant)
open NormalizedTwoCocycle.Extension (projection)
open BaseChange NumberField IsDedekindDomain Langlands.Global KTheory GlobalClassFieldTheory.Reciprocity
open scoped Classical commutatorElement
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {n r : ℕ} [NeZero n] {c : ℤ}

namespace KPCommutatorData
open private ratio ratio_one from Langlands.Covering.KazhdanPatterson.KPGoodRegularSupportProof

/-- Testing the twisted commutator against scalars first removes the
determinant term under the full rank coprimality. -/
theorem pow_of_good {F A : Type} [Field F] [CharZero F] [CommGroup A] {H : Fˣ →* Fˣ →* A}
    (D : KPCommutatorData H) (hζ : (primitiveRoots n F).Nonempty)
    (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c) (hA : ∀ a : A, a ^ n = 1)
    (hH : ∀ a, (∀ b, H a b = 1) → ∃ w : Fˣ, w ^ n = a)
    (hfield : D.FieldPowerCriterion n) :
    let G := (D.cocycle r).pointwiseMul (determinantTwist H c)
    ∀ γ : G.Extension, IsGoodCoverElement (projection G) γ →
      ∃ x : GeneralLinear r F, x ^ n = projection G γ := by
  intro G γ hgood
  let g := projection G γ
  have hd : determinant g ∈ kpTraceCentralScalars Fˣ n r c := by
    apply mem_kpTraceCentralScalars.mpr
    apply hH
    intro b
    have hb := (ratio D c g (scalar b)).symm.trans
      (ratio_one γ hgood _ (Matrix.GeneralLinearGroup.scalar_commute b g).symm)
    rw [D.swap (scalar b), D.scalar_left, inv_inv, D.skew (determinant g) b,
      determinant_scalar_eq_pow, map_pow, map_zpow, MonoidHom.zpow_apply] at hb
    rw [map_zpow, MonoidHom.zpow_apply,
      show (r : ℤ) - 1 + 2 * r * c = (2*c+1) * r - 1 by ring,
      zpow_sub_one, zpow_mul, zpow_natCast, mul_comm]
    exact hb
  obtain ⟨b, hb⟩ := exists_scalar_root_of_traceCentral hζ hr h1 hd
  apply D.general_root (by omega) h1 hA hfield g
  intro y hy
  have he := (ratio D c g y).symm.trans (ratio_one γ hgood y hy)
  rwa [← hb, map_zpow, MonoidHom.zpow_apply, map_pow, MonoidHom.pow_apply, hA,
    one_zpow, mul_one] at he

end KPCommutatorData

/-- Under Mezo's first assumption and in rank greater than one, a good
local element projects to a power for either Hilbert symbol convention. -/
theorem kpLocalPower_of_good (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (hζ : (primitiveRoots n F).Nonempty)
    (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (hH : H = KTheory.hilbertNormResiduePairing hζ ∨
      H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let G := (steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)
    ∀ γ : G.Extension, IsGoodCoverElement (projection G) γ →
      ∃ x : GeneralLinear r F, x ^ n = projection G γ := by
  have hskew := hilbertParameter_skew hζ hH
  have hstein (a b : Fˣ) (hab : (a : F) + (b : F) = 1) : H⁻¹ a b = 1 := by
    rw [MonoidHom.inv_apply, MonoidHom.inv_apply, kpHilbertPairing_steinberg hζ hH a b hab, inv_one]
  let D := KPCommutatorData.extend n hn hA hskew hstein ψ hψ
  have he : D.cocycle r = steinbergKPCocycle hc ψ n hn hA H 0 :=
    KPCommutatorData.extend_cocycle n hn hA hskew hstein ψ hψ hc
  dsimp only
  rw [← he]
  apply D.pow_of_good hζ hr h1 hA (fun a => (hilbertParameter_radical hζ hA hH a).mp)
  unfold KPCommutatorData.FieldPowerCriterion
  apply KTheory.normCompatibleSteinbergRadical F n hζ (fun E _ _ _ => D.fieldSymbol E)
  · intro a ha
    apply (hilbertParameter_radical hζ hA hH a).mp
    intro b
    have hb : D.fieldPairing F a b = 1 := ha b
    rwa [D.fieldPairing_base, inv_eq_one] at hb
  · intro K E _ _ _ _ _ _ _ _ _ a b
    exact D.fieldPairing_norm a b

namespace KPTraceCoverData

variable {K : Type} [Field K] [NumberField K] {hζ : (primitiveRoots n K).Nonempty}
  (C : KPTraceCoverData hζ r c)
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "hρ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor

theorem charpolyPower_of_good (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (g : GeneralLinear r K) (hγ : IsGoodCoverElement P (C.rationalLift g)) : kpCharpolyPower n g := by
  apply kpCharpolyPower_of_eventually_pow hζ h1 g
  unfold kpAlmostEverywherePower
  apply Filter.Eventually.of_forall
  intro v
  let L := (HeightOneSpectrum.adicAbv K v).Completion
  obtain ⟨t, ht, ht'⟩ := WeilHilbertSymbol.exists_good_twisted_of_good hζ c C.hc C.ρ C.hJ C.s C.hs v
    (C.rationalLift g) hγ (hρ g)
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨x, hx⟩ := kpLocalPower_of_good L (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_natCast_ne_zero v) (kpFinitePlace_rootsOfUnity_pow v)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) (Or.inr rfl) hr h1 (C.hc (.inl v))
    (kpFinitePlaceKernelCharacter hζ v C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff) t ht'
  let f := (finitePlaceCompletionRingEquiv v).toRingHom
  refine ⟨Matrix.GeneralLinearGroup.map f x, ?_⟩
  rw [← map_pow, hx.trans ht]
  apply Units.ext
  apply Matrix.ext
  intro i j
  rw [Matrix.GeneralLinearGroup.map_apply, baseChange_apply_apply, baseChange_apply_apply]
  change finitePlaceCompletionRingEquiv v
    (algebraMap K L (g.val i j)) = _
  rw [finitePlaceCompletionRingEquiv_toCompletion, NumberField.FinitePlace.embedding_apply]
  rfl

open _root_.Algebra _root_.Polynomial

private theorem commute_polynomial {x g : GeneralLinear r K} (hx : x.val ∈ K[g.val])
    {y : AdelicGL K r} (hy : Commute y (AdelicGL.rational K r g)) :
    Commute y (AdelicGL.rational K r x) := by
  apply kpAdelicGL_ext
  intro v
  have hv := hy.map (kpAdelicGLEval r v)
  rw [kpAdelicGLEval_rational] at hv
  rw [map_mul, map_mul, kpAdelicGLEval_rational]
  let L := placeCompletion K v
  let f := Matrix.GeneralLinearGroup.map (algebraMap K L) (n := Fin r)
  have hm : (f x).val ∈ K[(f g).val] := by
    rw [adjoin_singleton_eq_range_aeval] at hx ⊢
    obtain ⟨p, hp⟩ := hx
    refine ⟨p, ?_⟩
    change aeval (g.val.map (algebraMap K L)) p = x.val.map (algebraMap K L)
    rw [← hp]
    exact aeval_algHom_apply (AlgHom.mapMatrix (Algebra.ofId K L)) g.val p
  have he : Commute (kpAdelicGLEval r v y).val (f g).val := congrArg Units.val hv.eq
  exact Units.ext (commute_of_mem_adjoin_singleton_of_commute hm he).eq

/-- A polynomial root of the rational matrix centralizes the entire adelic
centralizer. The kernel exponent therefore makes its power good. -/
theorem good_of_charpolyPower (g : GeneralLinear r K) (hg : kpCharpolyPower n g) :
    IsGoodCoverElement P (C.rationalLift g) := by
  obtain ⟨x, hx, hm, _⟩ := hg.exists_root
  intro y hy
  rw [hρ] at hy
  have hc := commute_polynomial hm hy
  have hk : ⁅C.rationalLift x, y⁆ ∈ (P).ker := by
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute, hρ]
    exact hc.symm
  have hA (z : rootsOfUnity n K) : z ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (z : Kˣ)).mp z.property)
  rw [← hx, map_pow]
  exact (pow_mul_eq_mul_pow_of_commutator_mem_center n
    (kpNumberFieldAdelicProjection_ker_le_center C.datum hk)
    (kpNumberFieldAdelicProjection_ker_pow C.datum hA _ hk)).symm

/-- In rank greater than one, good rational classes are exactly the rational
powers, with no regularity or semisimplicity hypothesis. -/
theorem good_iff_pow (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c) (g : GeneralLinear r K) :
    IsGoodCoverElement P (C.rationalLift g) ↔ ∃ x : GeneralLinear r K, x ^ n = g := by
  rw [← kpCharpolyPower_iff_gl_pow h1 g]
  exact ⟨C.charpolyPower_of_good hr h1 g, C.good_of_charpolyPower g⟩

/-- The rational conjugacy classes admitting a good rational lift. -/
def goodRationalClasses : Set (ConjClasses (GeneralLinear r K)) :=
  ConjClasses.mk '' {g | IsGoodCoverElement P (C.rationalLift g)}

theorem goodRationalClasses_eq_range (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c) :
    C.goodRationalClasses = Set.range (kpClassPower (F := K) (r := r) n) := by
  ext D
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨x, rfl⟩ := (C.good_iff_pow hr h1 g).mp hg
    exact ⟨ConjClasses.mk x, rfl⟩
  · rintro ⟨X, rfl⟩
    refine Quotient.inductionOn X ?_
    intro x
    exact ⟨x ^ n, (C.good_iff_pow hr h1 _).mpr ⟨x, rfl⟩, rfl⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
