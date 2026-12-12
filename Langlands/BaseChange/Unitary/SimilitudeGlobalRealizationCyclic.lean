import Langlands.BaseChange.Unitary.SimilitudeGlobalRealizationQuadratic
import Langlands.ClassFieldTheory.Local.FiniteUnramifiedFrobenius
import Langlands.ClassFieldTheory.Local.FiniteUnramifiedLocalField
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Langlands.Global.FiniteAdeleSplit
import Langlands.LocalField.RingEquivTransport

/-!
# Prescribing cyclic local algebras for unitary similitude realization
-/

noncomputable section

open NumberField (IsTotallyReal InfinitePlace)
open Langlands.BaseChange Langlands.Global Langlands.TraceFormula
open Langlands.ClassFieldTheory.Local
open Langlands.LocalField Langlands.LocalGalois.Separable
open scoped NumberField TensorProduct WithZero

namespace Langlands.BaseChange.Unitary

section Transport

variable {F K A B : Type} [Field F] [Field K]
  [CommRing A] [CommRing B] [Algebra F A] [Algebra K B]

/-- Transport scalar-linear automorphisms along a scalar-compatible ring equivalence. -/
def semilinearCyclicAut (α : F ≃+* K) (e : A ≃+* B)
    (he : ∀ x : F, e (algebraMap F A x) = algebraMap K B (α x)) :
    (A ≃ₐ[F] A) →* (B ≃ₐ[K] B) where
  toFun g := AlgEquiv.ofRingEquiv (f := e.symm.trans (g.toRingEquiv.trans e)) fun x => by
    change e (g (e.symm (algebraMap K B x))) = algebraMap K B x
    rw [← α.apply_symm_apply x, ← he, e.symm_apply_apply, g.commutes]
  map_one' := by
    ext x
    exact e.apply_symm_apply x
  map_mul' g h := by
    ext x
    change e (g (h (e.symm x))) = e (g (e.symm (e (h (e.symm x)))))
    rw [e.symm_apply_apply]

@[simp]
theorem semilinearCyclicAut_apply (α : F ≃+* K) (e : A ≃+* B)
    (he : ∀ x : F, e (algebraMap F A x) = algebraMap K B (α x))
    (g : A ≃ₐ[F] A) (x : B) :
    semilinearCyclicAut α e he g x = e (g (e.symm x)) := rfl

theorem isCyclicAlgebra_semilinear [Module.Finite K B] [IsReduced B]
    (α : F ≃+* K) (e : A ≃+* B)
    (he : ∀ x : F, e (algebraMap F A x) = algebraMap K B (α x))
    {g : A ≃ₐ[F] A} {l : ℕ} (hg : IsCyclicAlgebra g l) :
    IsCyclicAlgebra (semilinearCyclicAut α e he g) l := by
  have hr := Algebra.finrank_eq_of_equiv_equiv α e (RingHom.ext fun x => (he x).symm)
  refine ⟨inferInstance, hr.symm.trans hg.2.1, inferInstance, ?_, ?_⟩
  · rw [orderOf_injective _ _ g, hg.2.2.2.1]
    intro g₁ g₂ h
    ext x
    have hx := congrArg (fun t : B ≃ₐ[K] B => t (e x)) h
    exact e.injective (by simpa only [semilinearCyclicAut_apply, e.symm_apply_apply] using hx)
  · intro y hy
    have hx : g (e.symm y) = e.symm y := e.injective (by simpa using hy)
    obtain ⟨x, hx⟩ := hg.2.2.2.2 _ hx
    exact ⟨α x, (he x).symm.trans (by rw [hx, e.apply_symm_apply])⟩

end Transport

section Coordinates

variable {F K : Type} [Field F] [Field K] [CharZero F] [CharZero K]
  [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
  [TopologicalSpace K] [ValuativeRel K] [IsNonarchimedeanLocalField K]

/-- Change the scalar field of unramified coordinates along a topological field isomorphism. -/
def unramifiedCoordinatesOfBaseEquiv (P : UnramifiedEtaleCoordinates.{0, 0} F)
    (α : F ≃+* K) (hα : Continuous α) (hα' : Continuous α.symm) :
    UnramifiedEtaleCoordinates.{0, 0} K where
  I := P.I
  B := P.B
  algebra i := ((algebraMap F (P.B i)).comp α.symm.toRingHom).toAlgebra
  finiteOver i := by
    let : Algebra K (P.B i) := ((algebraMap F (P.B i)).comp α.symm.toRingHom).toAlgebra
    let f : P.B i →ₛₗ[α.toRingHom] P.B i :=
      { toFun := id
        map_add' := fun _ _ => rfl
        map_smul' := fun x y => by
          change x • y = α x • y
          rw [Algebra.smul_def, Algebra.smul_def]
          change algebraMap F (P.B i) x * y = algebraMap F (P.B i) (α.symm (α x)) * y
          rw [α.symm_apply_apply] }
    exact Module.Finite.of_surjective f Function.surjective_id
  localData := P.localData
  unramified i x := by
    change (P.localData i).discreteValuation (algebraMap F (P.B i) (α.symm x)) = _
    rw [P.unramified]
    exact LocalField.normalizedMultiplicativeValuation_map α.symm hα' hα x

theorem unramifiedCoordinatesOfBaseEquiv_commutes
    (P : UnramifiedEtaleCoordinates.{0, 0} F)
    (α : F ≃+* K) (hα : Continuous α) (hα' : Continuous α.symm)
    (x : F) :
    algebraMap F P.L x = algebraMap K (unramifiedCoordinatesOfBaseEquiv P α hα hα').L (α x) := by
  funext i
  change algebraMap F (P.B i) x = algebraMap F (P.B i) (α.symm (α x))
  rw [α.symm_apply_apply]

end Coordinates

section UnramifiedField

variable (K : Type) [Field K] [CharZero K] [TopologicalSpace K] [ValuativeRel K]
  [IsNonarchimedeanLocalField K]

private abbrev unramifiedField (l : ℕ) (hl : 0 < l) := finiteUnramifiedFieldOfDegree K l hl

/-- The spectral local data on an arithmetic-unramified extension of given degree. -/
def unramifiedFieldLocalData (l : ℕ) (hl : 0 < l) : LocalFieldData (unramifiedField K l hl) := by
  let := FiniteExtension.normedField K (unramifiedField K l hl)
  let := FiniteExtension.valuativeRel K (unramifiedField K l hl)
  let := FiniteExtension.isLocalField K (unramifiedField K l hl)
  exact LocalFieldData.ofInstances _

omit [CharZero K] in
theorem unramifiedFieldLocalData_map (l : ℕ) (hl : 0 < l) (x : K) :
    (unramifiedFieldLocalData K l hl).discreteValuation (algebraMap K _ x) =
      (LocalFieldData.ofInstances K).discreteValuation x := by
  let E := unramifiedField K l hl
  let := FiniteExtension.normedField K E
  let := FiniteExtension.valuativeRel K E
  let := FiniteExtension.isLocalField K E
  let := spectralFiniteExtension_valuativeExtension K E
  change discreteLocalValuation E (algebraMap K E x) = discreteLocalValuation K x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  let u := Units.mk0 x hx
  have h := localRamificationFactor_eq_one_of_arithmeticUnramified K E
    (finiteUnramifiedFieldOfDegree_unramified K l hl)
  change localRamificationFactor K E = 1 at h
  change discreteLocalValuation E (Units.val (Units.map (algebraMap K E) u)) =
    discreteLocalValuation K (Units.val u)
  rw [discreteLocalValuation_of_unit, discreteLocalValuation_of_unit, normalizedUnitOrder_map,
    h, Nat.cast_one, one_mul]

/-- The unramified field of given degree, viewed as an étale algebra with one factor. -/
def unramifiedCyclicFieldCoordinates (l : ℕ) (hl : 0 < l) :
    UnramifiedEtaleCoordinates.{0, 0} K where
  I := Unit
  B _ := unramifiedField K l hl
  localData _ := unramifiedFieldLocalData K l hl
  unramified _ := unramifiedFieldLocalData_map K l hl

/-- The one-factor coordinates identify with the unramified field itself. -/
def unramifiedCyclicFieldEquiv (l : ℕ) (hl : 0 < l) :
    (unramifiedCyclicFieldCoordinates K l hl).L ≃ₐ[K] unramifiedField K l hl := by
  let e : (Unit → unramifiedField K l hl) ≃+* unramifiedField K l hl := RingEquiv.piUnique _
  exact AlgEquiv.ofRingEquiv (f := e) fun _ => rfl

theorem unramifiedCyclicFieldCoordinates_isField (l : ℕ) (hl : 0 < l) :
    IsField (unramifiedCyclicFieldCoordinates K l hl).L :=
  (unramifiedCyclicFieldEquiv K l hl).toRingEquiv.toMulEquiv.isField (Field.toIsField _)

/-- Arithmetic Frobenius in the one-factor unramified coordinates. -/
def unramifiedCyclicFieldAut (l : ℕ) (hl : 0 < l) :
    (unramifiedCyclicFieldCoordinates K l hl).L ≃ₐ[K] (unramifiedCyclicFieldCoordinates K l hl).L :=
  (unramifiedCyclicFieldEquiv K l hl).symm.autCongr
    (finiteUnramifiedFrobenius K _ (finiteUnramifiedFieldOfDegree_unramified K l hl))

theorem isCyclicAlgebra_unramifiedCyclicFieldAut (l : ℕ) (hl : 0 < l) :
    IsCyclicAlgebra (unramifiedCyclicFieldAut K l hl) l := by
  let E := unramifiedField K l hl
  let ε := unramifiedCyclicFieldEquiv K l hl
  let hE : ArithmeticUnramified K E := finiteUnramifiedFieldOfDegree_unramified K l hl
  let g := finiteUnramifiedFrobenius K E hE
  have hgen : ∀ s : Gal(E/K), s ∈ Subgroup.zpowers g := finiteUnramifiedFrobenius_generates K E hE
  have hdeg : Module.finrank K E = l := finiteUnramifiedFieldOfDegree_finrank K l hl
  refine ⟨inferInstance, ε.toLinearEquiv.finrank_eq.trans hdeg, inferInstance, ?_, ?_⟩
  · change orderOf (ε.symm.autCongr g) = l
    rw [MulEquiv.orderOf_eq, orderOf_eq_card_of_forall_mem_zpowers hgen,
      IsGalois.card_aut_eq_finrank, hdeg]
  · intro x hx
    have hfix : g (ε x) = ε x := by
      have h := congrArg ε hx
      simpa only [unramifiedCyclicFieldAut, AlgEquiv.autCongr_apply, AlgEquiv.trans_apply,
        AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply, ε, E, g, hE] using h
    have hbot : ε x ∈ (⊥ : IntermediateField K E) := by
      apply (IsGalois.mem_bot_iff_fixed _).mpr
      intro s
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen s)
      exact MulAction.mem_fixedBy_zpow (show ε x ∈ MulAction.fixedBy E g from hfix) i
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hbot
    exact ⟨a, ε.injective ((ε.commutes a).trans ha)⟩

end UnramifiedField

section Places

variable {k : Type} [Field k] [NumberField k]

attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField

private theorem mem_of_two_adic (v : FinitePlace k) :
    (2 : 𝓞 k) ∈ v.asIdeal ↔ (Valued.v (2 : FiniteCompletion k v) : ℤᵐ⁰) < 1 := by
  have h : (Valued.v (algebraMap k (FiniteCompletion k v) (2 : k)) : ℤᵐ⁰) =
      v.valuation k (2 : k) := v.valuedAdicCompletion_eq_valuation' (2 : k)
  rw [map_ofNat] at h
  rw [h]
  simpa only [map_ofNat] using (v.valuation_lt_one_iff_mem (K := k) (2 : 𝓞 k)).symm

/-- The normalized discrete valuation agrees with the valuation of the actual completion. -/
theorem finiteCompletion_discreteValuation (v : FinitePlace k) :
    (LocalFieldData.ofInstances (FiniteCompletion k v)).discreteValuation = Valued.v := by
  change discreteLocalValuation (FiniteCompletion k v) = Valued.v
  apply LocalField.valuation_eq_of_isEquiv_of_surjective
  · intro x y
    exact (Valuation.Compatible.vle_iff_le (v := discreteLocalValuation _) x y).symm
  · exact discreteLocalValuation_surjective _
  · exact v.valuedAdicCompletion_surjective k

/-- A topological isomorphism of two completions preserves dyadic membership. -/
theorem two_mem_iff_of_completionEquiv (v w : FinitePlace k)
    (e : FiniteCompletion k v ≃+* FiniteCompletion k w)
    (h : Continuous e) (h' : Continuous e.symm) :
    (2 : 𝓞 k) ∈ v.asIdeal ↔ (2 : 𝓞 k) ∈ w.asIdeal := by
  have h2 := LocalField.normalizedMultiplicativeValuation_map e h h' 2
  change (LocalFieldData.ofInstances (FiniteCompletion k w)).discreteValuation (e 2) =
    (LocalFieldData.ofInstances (FiniteCompletion k v)).discreteValuation 2 at h2
  rw [map_ofNat, finiteCompletion_discreteValuation, finiteCompletion_discreteValuation] at h2
  rw [mem_of_two_adic, mem_of_two_adic, h2]

/-- There are arbitrarily many unprescribed nondyadic finite places. -/
theorem exists_nondyadic_notMem (S : Finset (FinitePlace k)) :
    ∃ v : FinitePlace k, v ∉ S ∧ (2 : 𝓞 k) ∉ v.asIdeal := by
  classical
  let : Infinite (FinitePlace k) := numberField_finitePlaces_infinite k
  have hT : {v : FinitePlace k | (2 : 𝓞 k) ∈ v.asIdeal}.Finite :=
    Set.finite_coe_iff.mp (finite_natCast_mem_asIdeal k 2 (by decide))
  let T := hT.toFinset
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset (S ∪ T)
  exact ⟨v, fun h => hv (Finset.mem_union_left _ h), fun h =>
    hv (Finset.mem_union_right _ ((Set.Finite.mem_toFinset hT).mpr h))⟩

/-- A free place with completion isomorphic to the one prescribed dyadic completion
ensures the exceptional-place condition. -/
theorem hasFreeGrunwaldWangPlace_of_completionEquiv (S : Finset (FinitePlace k))
    (v w : FinitePlace k) (hw : w ∉ S)
    (e : FiniteCompletion k v ≃+* FiniteCompletion k w)
    (h : Continuous e) (h' : Continuous e.symm)
    (hS : ∀ q ∈ S, (2 : 𝓞 k) ∈ q.asIdeal → q = v) (l : ℕ) :
    HasFreeGrunwaldWangPlace k S l := by
  classical
  rintro r - - - - ⟨q, hq₂, hqdeg⟩
  by_cases hq : q ∈ S
  · obtain rfl := hS q hq hq₂
    exact ⟨w, hw, (two_mem_iff_of_completionEquiv q w e h h').mp hq₂,
      (twoPowerCyclotomicDegree_congr e r).symm.trans hqdeg⟩
  · exact ⟨q, hq, hq₂, hqdeg⟩

end Places

end Langlands.BaseChange.Unitary
