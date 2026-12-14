import Langlands.Global.FiniteCompletionLocalField
import Langlands.Shimura.Unitary.KottwitzFixedPlaceNorm
import Langlands.Shimura.Unitary.FiniteModels
import Mathlib.FieldTheory.Fixed
import Langlands.Shimura.Unitary.KottwitzSplitChartPoints
import Langlands.Shimura.Unitary.SplitPlaceConjugatePair
import Langlands.Global.AdelicFunctoriality.FinitePlaceDegreeTransfer
import Langlands.BaseChange.Unitary.SimilitudeQuadraticExtension
import Langlands.Galois.Local.AbsoluteDefinitions

/-! # Quadratic CM coordinates in independent universes

This adapts the local arguments of `UnitaryCMCoefficients` and `UnitaryChartDatum`
to the completed conjugation itself, independently of any matrix chart.
-/
noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology
open scoped NumberField Matrix Valued WithZero CategoryTheory.MonObj
  Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

namespace Langlands.Shimura.KottwitzLocal.RelativeCM

open KottwitzLocal KottwitzUnramified Langlands.Global Langlands.Global.AdelicFunctoriality
  Langlands.BaseChange Langlands.BaseChange.Unitary Langlands.LocalGalois

private theorem cyclic_two {F : Type*} {M : Type*} [Field F] [CommRing M] [Nontrivial M] [IsReduced M]
    [Algebra F M] [Module.Finite F M] (σ : M ≃ₐ[F] M) (hd : Module.finrank F M = 2)
    (hs : Function.Involutive σ) (hne : σ ≠ 1) : IsCyclicAlgebra σ 2 := by
  have h2 : σ ^ 2 = 1 := by rw [sq]; exact AlgEquiv.ext hs
  refine ⟨inferInstance, hd, inferInstance, orderOf_eq_prime h2 hne, ?_⟩
  let S := LinearMap.ker (σ.toLinearMap - LinearMap.id)
  have mem (x : M) : x ∈ S ↔ σ x = x := LinearMap.mem_ker.trans sub_eq_zero
  have hlt : S < ⊤ := lt_top_iff_ne_top.mpr fun h => hne (AlgEquiv.ext fun x =>
    (mem x).mp (by rw [h]; trivial))
  let f := Algebra.linearMap F M
  have hf : LinearMap.range f = S := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨a, rfl⟩
      exact (mem _).mpr (σ.commutes a)
    · have h := Submodule.finrank_lt_finrank_of_lt hlt
      rw [finrank_top, hd] at h
      rw [LinearMap.finrank_range_of_inj (show Function.Injective f from (algebraMap F M).injective),
        Module.finrank_self]
      omega
  intro x hx
  change x ∈ LinearMap.range f
  rw [hf]
  exact (mem x).mpr hx

private theorem scalar_closed {F : Type*} {M : Type*} [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [CommRing M] [Nontrivial M] [TopologicalSpace M]
    [IsTopologicalRing M] [T2Space M] [Algebra F M] (h : Continuous (algebraMap F M)) :
    IsClosedEmbedding (algebraMap F M) := by
  let : NontriviallyNormedField F := localNormedField F
  have : CompleteSpace F := localNormedField_complete F
  have : ContinuousSMul F M := ⟨by
    simp only [Algebra.smul_def]
    exact (h.comp continuous_fst).mul continuous_snd⟩
  exact LinearMap.isClosedEmbedding_of_injective (f := Algebra.linearMap F M)
    (LinearMap.ker_eq_bot.mpr (algebraMap F M).injective)

private theorem normalized_completion {F : Type*} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) :
    letI := FiniteCompletion.valuativeRel w
    letI := FiniteCompletion.isNonarchimedeanLocalField w
    (LocalFieldData.ofInstances (w.adicCompletion F)).discreteValuation =
      (Valued.v : Valuation (w.adicCompletion F) ℤᵐ⁰) := by
  let : ValuativeRel (w.adicCompletion F) := FiniteCompletion.valuativeRel w
  let : IsNonarchimedeanLocalField (w.adicCompletion F) := FiniteCompletion.isNonarchimedeanLocalField w
  apply LocalField.valuation_eq_of_isEquiv_of_surjective
  · intro x y
    change FML.normalizedMultiplicativeValuation (w.adicCompletion F) x ≤
      FML.normalizedMultiplicativeValuation (w.adicCompletion F) y ↔ Valued.v x ≤ Valued.v y
    simp only [FML.normalizedMultiplicativeValuation, Valuation.map_apply]
    change (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (w.adicCompletion F)) _ ≤
      (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (w.adicCompletion F)) _ ↔
        Valued.v x ≤ Valued.v y
    exact (OrderIsoClass.map_le_map_iff _).trans
      ((Valuation.vle_iff_le (ValuativeRel.valuation (w.adicCompletion F))).symm.trans
        (FiniteCompletion.valuativeRel_vle w x y))
  · exact FML.normalizedMultiplicativeValuation_surjective (w.adicCompletion F)
  · exact w.valuedAdicCompletion_surjective F

universe u v
variable {E : Type u} {K : Type v} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] {p : ℕ} [Fact p.Prime]

local notation "P" => rationalPrimePlace p
local notation "ChartPlaces" => FinitePlacesAbove K P
local notation "barₚ" => placeConj (E := E) P
local notation "L" => fun w : ChartPlaces => adicCompletion K (Subtype.val w)

private def completionData (w : ChartPlaces) : LocalFieldData (L w) where
  topology := inferInstance
  valuativeRel := FiniteCompletion.valuativeRel w.1
  localField := FiniteCompletion.isNonarchimedeanLocalField w.1

omit [NumberField E] in
private theorem completedConj_cast (w v : ChartPlaces) (h : barₚ w = v) :
    ((RingEquiv.cast (R := L) h.symm).trans (completedConj (E := E) w)) =
      completedConjTo w v h := by
  subst v
  rfl

omit [NumberField E] in
private theorem completedConj_unramifiedQuadratic (hp : IsUnramifiedAt P K)
    (w : ChartPlaces) (h : barₚ w = w) :
    IsUnramifiedQuadratic (completionData w) (completedConjTo w w h) := by
  let s := completedConjTo w w h
  let T := Subgroup.zpowers s
  obtain ⟨a, ha⟩ := exists_fixedPlaceConj_ne w h
  have hs : s ≠ 1 := fun e => ha (DFunLike.congr_fun e a)
  have hs2 : s ^ 2 = 1 := by
    apply RingEquiv.ext
    intro x
    exact fixedPlaceConj_involutive w h x
  have hcard : Nat.card T = 2 := (Nat.card_zpowers s).trans (orderOf_eq_prime hs2 hs)
  let : Finite T := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  let : Fintype T := Fintype.ofFinite T
  have hf : FixedPoints.subfield T (L w) = fixedField s := by
    ext x
    change (∀ g : T, g • x = x) ↔ s x = x
    exact ⟨fun hx => hx ⟨s, Subgroup.mem_zpowers s⟩,
      fun hx g => smul_eq_self_of_mem_zpowers g.property hx⟩
  refine ⟨?_, ?_⟩
  · rw [← hf, FixedPoints.finrank_eq_card, ← Nat.card_eq_fintype_card, hcard]
  · obtain ⟨x, hx⟩ := (P).valuedAdicCompletion_surjective ℚ (WithZero.exp (-1))
    let y := FiniteExtension.completionMap P w.1 x
    have hy : s y = y := completedConjTo_completionMap P w w h
      (fun a => DFunLike.congr_fun (RingHom.ext_rat
        ((cmConjugation E K).toRingEquiv.toRingHom.comp (algebraMap ℚ K)) _) a) x
    refine ⟨⟨y, hy⟩, ?_⟩
    rw [show (completionData w).discreteValuation = (Valued.v : Valuation (L w) ℤᵐ⁰) from normalized_completion w.1]
    change Valued.v (FiniteExtension.completionMap P w.1 x) = WithZero.exp (-1)
    rw [FiniteExtension.valuation_completionMap, hp w, pow_one, hx]

local notation "V" => FinitePlacesAbove E P
local notation "FibrePlaces" => fun v : V => FinitePlacesAbove K (Subtype.val v)
local notation "T" => FinitePlacesAbove K P

/-- Group the places in the chart by their restrictions to the real subfield. -/
def cmLabel : (Σ v : V, FibrePlaces v) ≃ T where
  toFun q := ⟨q.2.1, by
    have := q.1.2
    have := q.2.2
    exact Ideal.LiesOver.trans q.2.1.asIdeal q.1.1.asIdeal (P).asIdeal⟩
  invFun u := ⟨placeBelowSplit E u, ⟨u.1, liesOver_under u.1⟩⟩
  left_inv q := Sigma.subtype_ext (Subtype.ext (finitePlacesAbove_under q.1.1 q.2)) rfl
  right_inv _ := rfl

omit [IsTotallyReal E] [IsTotallyComplex K] [Algebra.IsQuadraticExtension E K] in
theorem cmLabel_below (v : V) (w : FibrePlaces v) : placeBelowSplit E (cmLabel ⟨v,w⟩) = v :=
  Subtype.ext (finitePlacesAbove_under v.1 w)

variable (v : FinitePlacesAbove E (rationalPrimePlace p))
local notation "cmIncl" => fun w : FibrePlaces v => cmLabel (Sigma.mk v w)

/-- CM conjugation within a fibre. -/
def cmBar (w : FibrePlaces v) : FibrePlaces v := ⟨(placeConj (E := E) P (cmIncl w)).1, by
  let : IsCMField K := IsCMField.ofCMExtension E K
  have := w.2
  rw [placeConj_val_eq_conjPlace]
  exact FiniteUnitary.conjPlace_liesOver_of_liesOver (E := E) v.1 w.1⟩

theorem cmBar_involutive : Function.Involutive (cmBar (K := K) v) := fun w =>
  Subtype.ext (congrArg (fun z : T => z.1) (placeConj_placeConj (E := E) P (cmIncl w)))

variable (n : ℕ) (hp : IsUnramifiedAt (rationalPrimePlace p) K)
open FiniteUnitary
private theorem cast_fibre {I J : Type*} (f : I → J) (B : J → Type*) [∀ j, Field (B j)]
    {a b : I} (h : a = b) : RingEquiv.cast (R := fun i => B (f i)) h =
      RingEquiv.cast (R := B) (congrArg f h) := by subst b; rfl

/-- The subproduct of the chart over one real-subfield place. -/
abbrev cmFibre : UnramifiedUnitaryDatum n where
  W := FibrePlaces v
  finite := inferInstance
  bar := cmBar v
  bar_involutive := cmBar_involutive v
  B w := w.1.adicCompletion K
  field := fun _ => inferInstance
  charZero := fun w => Algebra.charZero_of_charZero K _
  localData w := completionData (cmIncl w)
  c w := completedConj (E := E) (cmIncl w)
  continuous_c w := continuous_completedConjTo (cmIncl w) (barₚ (cmIncl w)) rfl
  continuous_c_symm w := continuous_finiteCompletionEquiv_symm (cmConjugation E K).toRingEquiv w.1
  c_involutive x w := by
    classical
    let y : ∀ q : ChartPlaces, L q := Function.update (fun _ => 0) (cmIncl w) (x w)
    have he (z : FibrePlaces v) (hz : z = w) : y (cmIncl z) = x z := by subst z; exact Function.update_self _ _ _
    have h := completedConj_cycle (E := E) y (cmIncl w)
    rw [he w rfl] at h
    change completedConj (E := E) (cmIncl w) (completedConj (E := E) (cmIncl (cmBar v w))
      (y (cmIncl (cmBar v (cmBar v w))))) = _ at h
    rwa [he _ (cmBar_involutive v w)] at h
  unramified w h := by
    erw [cast_fibre cmIncl (L) h.symm, completedConj_cast]
    exact completedConj_unramifiedQuadratic hp (cmIncl w) (congrArg cmIncl h)
  J w := maxWittUnit (C := (completionData (cmIncl w)).Integers) n
  J_hermitian w i j := by
    change completedConj (E := E) (cmIncl w)
      ((if j.rev = i then 1 else 0 : (completionData (barₚ (cmIncl w))).Integers) : L (barₚ (cmIncl w))) =
      ((if i.rev = j then 1 else 0 : (completionData (cmIncl w)).Integers) : L (cmIncl w))
    have h : j.rev = i ↔ i.rev = j := by
      constructor <;> intro h <;> simpa using (congrArg Fin.rev h).symm
    simp only [h]
    split_ifs <;> simp

local instance cmCharZero : CharZero (v.1.adicCompletion E) := Algebra.charZero_of_charZero E _
local instance cmValRel : ValuativeRel (v.1.adicCompletion E) := FiniteCompletion.valuativeRel v.1
local instance cmLocal : IsNonarchimedeanLocalField (v.1.adicCompletion E) :=
  FiniteCompletion.isNonarchimedeanLocalField v.1

local notation "Ev" => adicCompletion E (Subtype.val v)
local notation "Fibre" => cmFibre v n hp

/-- Conjugation of the coefficient product as an algebra over the real-subfield completion. -/
def cmGenerator : (Fibre).Coefficients ≃ₐ[Ev] (Fibre).Coefficients where
  __ := (Fibre).coefficientConjugation
  commutes' a := by
    funext w
    change (Fibre).c w _ = _
    let q := cmIncl w
    have : q.1.asIdeal.LiesOver v.1.asIdeal := w.2
    have : (placeConj (E := E) P q).1.asIdeal.LiesOver v.1.asIdeal := (cmBar v w).2
    exact completedConj_completionMap v.1 q (fun b => (cmConjugation E K).commutes b) a

/-- The quadratic extension for one factor of the unitary chart. -/
abbrev cmCoordinates : QuadraticUnitaryCoordinates Ev n where
  U := Fibre
  nonempty := inferInstanceAs (Nonempty (FibrePlaces v))
  algebra := fun w => inferInstanceAs (Algebra Ev (w.1.adicCompletion K))
  finiteOver := fun w => inferInstanceAs (Module.Finite Ev (w.1.adicCompletion K))
  unramified w a := by
    have h : ((Fibre).localData w).discreteValuation =
        (Valued.v : Valuation (w.1.adicCompletion K) ℤᵐ⁰) := normalized_completion w.1
    rw [h, show (LocalFieldData.ofInstances Ev).discreteValuation =
      (Valued.v : Valuation Ev ℤᵐ⁰) from normalized_completion v.1]
    change Valued.v (FiniteExtension.completionMap v.1 w.1 a) = _
    rw [FiniteExtension.valuation_completionMap,
      show w.1.asIdeal.ramificationIdx (𝓞 E) = 1 from
        ramificationIdx_under_eq_one (E := E) (cmIncl w) (hp (cmIncl w)), pow_one]
  standard w i j := by
    change ((if i.rev = j then 1 else 0 : ((Fibre).localData w).Integers) : (Fibre).B w) = _
    split_ifs <;> rfl
  embedded := scalar_closed (F := Ev) (M := ∀ w : FibrePlaces v, w.1.adicCompletion K)
    (continuous_pi fun w => FiniteExtension.continuous_completionMap v.1 w.1)
  σ := cmGenerator v n hp
  conjugation := rfl
  cyclic := by
    classical
    apply cyclic_two
    · change Module.finrank Ev (∀ w : FibrePlaces v, w.1.adicCompletion K) = 2
      rw [Module.finrank_pi_fintype, finiteLocalDegree_sum, Algebra.IsQuadraticExtension.finrank_eq_two]
    · exact fun x => funext ((Fibre).c_involutive x)
    · intro he
      apply cmConjugation_ne_one E K
      apply AlgEquiv.ext
      intro a
      let w := Classical.arbitrary (FibrePlaces v)
      apply (algebraMap K (w.1.adicCompletion K)).injective
      have h := congrFun (DFunLike.congr_fun he
        (fun z : FibrePlaces v => algebraMap K (z.1.adicCompletion K) a)) w
      change (Fibre).c w _ = _ at h
      exact (completedConj_algebraMap (E := E) (cmIncl w) a).symm.trans h

end Langlands.Shimura.KottwitzLocal.RelativeCM
