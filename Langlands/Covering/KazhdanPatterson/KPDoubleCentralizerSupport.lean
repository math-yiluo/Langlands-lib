import Langlands.Covering.KazhdanPatterson.KPGoodPowerSupport

/-! # Goodness tested on the double centralizer -/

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
open NormalizedTwoCocycle.Extension (inl inl_injective sectionMap)
open _root_.Polynomial _root_.Algebra

/-- Test commutation upstairs only against elements whose projections commute
with the full centralizer of the projected element. -/
def KPGoodOnDoubleCentralizer {E G : Type*} [Group E] [Group G] (p : E →* G) (γ : E) : Prop :=
  ∀ y : E, (∀ z : G, Commute z (p γ) → Commute z (p y)) → Commute y γ

theorem IsGoodCoverElement.on_doubleCentralizer {E G : Type*} [Group E] [Group G]
    {p : E →* G} {γ : E} (h : IsGoodCoverElement p γ) : KPGoodOnDoubleCentralizer p γ :=
  fun y hy => h y (hy _ (Commute.refl _)).symm

namespace KPCommutatorData
open private ratio from Langlands.Covering.KazhdanPatterson.KPGoodRegularSupportProof
variable {F A : Type} [Field F] [CharZero F] [CommGroup A] {H : Fˣ →* Fˣ →* A}

omit [CharZero F] in
private theorem ratio_double {G : CentralTwoCocycle (GeneralLinear r F) A} (γ : G.Extension)
    (h : KPGoodOnDoubleCentralizer (projection G) γ) (y : GeneralLinear r F)
    (hy : ∀ z, Commute z (projection G γ) → Commute z y) :
    G (projection G γ, y) / G (y, projection G γ) = 1 := by
  have he := commutatorElement_eq_one_iff_mul_comm.mpr (h (sectionMap G y) hy).symm.eq
  rw [G.commutator_of_commute γ (sectionMap G y) (hy _ (Commute.refl _)), ← map_one (inl G)] at he
  exact inl_injective G he

private theorem root_double (D : KPCommutatorData H) (hr : 0 < r)
    (h1 : KPMezoAssumptionOne n r c) (hA : ∀ a : A, a ^ n = 1) (hfield : D.FieldPowerCriterion n)
    (g : GeneralLinear r F) (h : ∀ y, (∀ z, Commute z g → Commute z y) → D.adjusted g y = 1) :
    ∃ w : GeneralLinear r F, w ^ n = g := by
  let R := AdjoinRoot g.val.charpoly
  let : Module.Finite F R := g.val.charpoly_monic.finite_adjoinRoot
  let ρ := charpolyRootEvaluation g.val
  let u : Rˣ := (isUnit_charpolyRoot g).unit
  let f := Units.map ρ.toMonoidHom
  have he : f u = g := Units.ext (charpolyRootEvaluation_root _)
  have hh (v : Rˣ) : D.adjusted (f u) (f v) = 1 := by
    rw [he]
    apply h
    intro z hz
    have hm : (f v).val ∈ F[g.val] := by
      change charpolyRootEvaluation g.val v.val ∈ _
      obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective v.val
      rw [← hp, charpolyRootEvaluation_mk, adjoin_singleton_eq_range_aeval]
      exact ⟨p, rfl⟩
    exact Units.ext (commute_of_mem_adjoin_singleton_of_commute hm
      (show Commute z.val g.val from congrArg Units.val hz.eq)).eq
  obtain ⟨w, hw⟩ := D.artinian_root hr h1 hA hfield ρ u hh
  exact ⟨f w, hw.trans he⟩

/-- Scalar and polynomial tests already detect powers via the field criterion. -/
theorem pow_of_doubleCentralizer
    (D : KPCommutatorData H) (hζ : (primitiveRoots n F).Nonempty)
    (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c) (hA : ∀ a : A, a ^ n = 1)
    (hH : ∀ a, (∀ b, H a b = 1) → ∃ w : Fˣ, w ^ n = a)
    (hfield : D.FieldPowerCriterion n) :
    let G := (D.cocycle r).pointwiseMul (determinantTwist H c)
    ∀ γ : G.Extension, KPGoodOnDoubleCentralizer (projection G) γ →
      ∃ x : GeneralLinear r F, x ^ n = projection G γ := by
  intro G γ hgood
  let g := projection G γ
  have hd : determinant g ∈ kpTraceCentralScalars Fˣ n r c := by
    apply mem_kpTraceCentralScalars.mpr
    apply hH
    intro b
    have hb := (ratio D c g (scalar b)).symm.trans
      (ratio_double γ hgood _ (fun z _ => (Matrix.GeneralLinearGroup.scalar_commute b z).symm))
    rw [D.swap (scalar b), D.scalar_left, inv_inv, D.skew (determinant g) b,
      determinant_scalar_eq_pow, map_pow, map_zpow, MonoidHom.zpow_apply] at hb
    rw [map_zpow, MonoidHom.zpow_apply,
      show (r : ℤ) - 1 + 2 * r * c = (2*c+1) * r - 1 by ring,
      zpow_sub_one, zpow_mul, zpow_natCast, mul_comm]
    exact hb
  obtain ⟨b, hb⟩ := exists_scalar_root_of_traceCentral hζ hr h1 hd
  apply D.root_double (by omega) h1 hA hfield g
  intro y hy
  have he := (ratio D c g y).symm.trans (ratio_double γ hgood y hy)
  rwa [← hb, map_zpow, MonoidHom.zpow_apply, map_pow, MonoidHom.pow_apply, hA,
    one_zpow, mul_one] at he

end KPCommutatorData

/-- Under Mezo's first assumption and in rank greater than one, a lift passing the
double centralizer test projects to a power for either Hilbert symbol convention. -/
theorem kpLocalPower_of_doubleCentralizer (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (hζ : (primitiveRoots n F).Nonempty)
    (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (hH : H = KTheory.hilbertNormResiduePairing hζ ∨
      H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let G := (steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)
    ∀ γ : G.Extension, KPGoodOnDoubleCentralizer (projection G) γ →
      ∃ x : GeneralLinear r F, x ^ n = projection G γ := by
  have hskew := hilbertParameter_skew hζ hH
  have hstein (a b : Fˣ) (hab : (a : F) + (b : F) = 1) : H⁻¹ a b = 1 := by
    rw [MonoidHom.inv_apply, MonoidHom.inv_apply, kpHilbertPairing_steinberg hζ hH a b hab, inv_one]
  let D := KPCommutatorData.extend n hn hA hskew hstein ψ hψ
  have he : D.cocycle r = steinbergKPCocycle hc ψ n hn hA H 0 :=
    KPCommutatorData.extend_cocycle n hn hA hskew hstein ψ hψ hc
  dsimp only
  rw [← he]
  apply D.pow_of_doubleCentralizer hζ hr h1 hA (fun a => (hilbertParameter_radical hζ hA hH a).mp)
  unfold KPCommutatorData.FieldPowerCriterion
  apply KTheory.normCompatibleSteinbergRadical F n hζ (fun E _ _ _ => D.fieldSymbol E)
  · intro a ha
    apply (hilbertParameter_radical hζ hA hH a).mp
    intro b
    have hb : D.fieldPairing F a b = 1 := ha b
    rwa [D.fieldPairing_base, inv_eq_one] at hb
  · intro K E _ _ _ _ _ _ _ _ _ a b
    exact D.fieldPairing_norm a b

namespace RestrictedProductCocycleData

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {U : ∀ i, Subgroup (G i)}
  {A : Type*} [CommGroup A] (D : RestrictedProductCocycleData U A)

theorem exists_doubleCentralizer_local (γ : D.cocycle.Extension)
    (hγ : KPGoodOnDoubleCentralizer (projection D.cocycle) γ) (i : ι) :
    ∃ x : (D.localCocycle i).Extension, x.right = γ.right i ∧
      KPGoodOnDoubleCentralizer (projection (D.localCocycle i)) x := by
  obtain ⟨y, hy, x, he, hx⟩ := D.exists_eq_localCommutant_mul_localEmbedding i γ
  refine ⟨x, hx, ?_⟩
  intro t ht
  have hcomm : Commute (D.localEmbedding i t) γ := by
    apply hγ
    intro z hz
    change z * (D.localEmbedding i t).right = (D.localEmbedding i t).right * z
    rw [D.localEmbedding_right]
    apply RestrictedProduct.ext
    intro j
    by_cases hj : j = i
    · subst j
      simp only [RestrictedProduct.mul_apply, RestrictedProduct.mulSingle_eq_same]
      apply (ht (z i) _).eq
      change Commute (z i) x.right
      rw [hx]
      exact congrArg (fun a => a i) hz.eq
    · simp [RestrictedProduct.mulSingle_eq_of_ne _ _ hj]
  rw [he] at hcomm
  apply Commute.of_map (D.localEmbedding_injective i)
  have heq := hcomm.eq
  rw [← mul_assoc, (D.mem_localCommutant.mp hy) t, mul_assoc, mul_assoc] at heq
  exact mul_left_cancel heq

end RestrictedProductCocycleData

namespace KPTraceCoverData

variable {K : Type} [Field K] [NumberField K] {hζ : (primitiveRoots n K).Nonempty}
  (C : KPTraceCoverData hζ r c)
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "hρ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
open WeilHilbertSymbol

private theorem exists_doubleCentralizer_twisted (g : GeneralLinear r K)
    (hγ : KPGoodOnDoubleCentralizer P (C.rationalLift g)) (v : HeightOneSpectrum (𝓞 K)) :
    let T := kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
    ∃ t : T.Extension, t.right = baseChange K (HeightOneSpectrum.adicAbv K v).Completion r g ∧
      KPGoodOnDoubleCentralizer (projection T) t := by
  let γ := C.rationalLift g
  let d := (kpNumberFieldAdelicLinearHomeomorph (K := K) n r).toMulEquiv
  have hgood : KPGoodOnDoubleCentralizer (projection C.datum.cocycle) γ := by
    intro u hu
    apply hγ
    intro z hz
    obtain ⟨w, rfl⟩ := d.surjective z
    exact (hu w (Commute.of_map d.injective hz)).map d.toMonoidHom
  obtain ⟨x, hx, hxg⟩ := C.datum.exists_doubleCentralizer_local γ hgood (.inl v)
  let e := kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v
  have he (z) : (e z).right = z.right := kpTraceTwistedEquiv_right hζ c C.hc C.ρ C.hJ C.s C.hs v z
  refine ⟨e x, ?_, ?_⟩
  · have hK := (eventually_adelicTameLinearLevel_eq (K := K) n r).mono
      (fun _ hv => le_of_eq hv.symm)
    have hp : P γ = AdelicGL.rational K r g := hρ g
    rw [kpNumberFieldAdelicProjection_apply,
      ← kpNumberFieldAdelicLinearHomeomorph_diagonal n r hK g] at hp
    have heq := (kpNumberFieldAdelicLinearHomeomorph (K := K) n r).injective hp
    rw [he, hx, heq]
    rfl
  · intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    intro hz
    refine (hxg z ?_).map e
    intro w hw
    change Commute w z.right
    rw [← he]
    apply hz
    change Commute w (e x).right
    rwa [he]

theorem charpolyPower_of_doubleCentralizer (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (g : GeneralLinear r K) (hγ : KPGoodOnDoubleCentralizer P (C.rationalLift g)) : kpCharpolyPower n g := by
  apply kpCharpolyPower_of_eventually_pow hζ h1 g
  unfold kpAlmostEverywherePower
  apply Filter.Eventually.of_forall
  intro v
  let L := (HeightOneSpectrum.adicAbv K v).Completion
  obtain ⟨t, ht, ht'⟩ := C.exists_doubleCentralizer_twisted g hγ v
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨x, hx⟩ := kpLocalPower_of_doubleCentralizer L (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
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

/-- For rational lifts, testing the double centralizer suffices for goodness. -/
theorem good_iff_doubleCentralizer (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (g : GeneralLinear r K) : IsGoodCoverElement P (C.rationalLift g) ↔
      KPGoodOnDoubleCentralizer P (C.rationalLift g) :=
  ⟨IsGoodCoverElement.on_doubleCentralizer, fun h => C.good_of_charpolyPower g
    (C.charpolyPower_of_doubleCentralizer hr h1 g h)⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
