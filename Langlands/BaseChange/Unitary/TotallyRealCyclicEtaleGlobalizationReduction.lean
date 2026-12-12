import Langlands.Global.Arithmetic.TotallyRealGrunwaldWangStatement
import Langlands.Global.Arithmetic.ClassFieldProof
import Langlands.BaseChange.Unitary.FrobeniusEtaleCycle
import Langlands.BaseChange.Unitary.UnramifiedCompletionFrobeniusEmbeddingStatement
import Langlands.ClassFieldTheory.Global.Artin.FiniteArtinUnramified
import Langlands.ClassFieldTheory.Local.WeilReciprocityExistenceAssembly
import Langlands.Global.AdelicFunctoriality.CompletedTensorComparisonProof
import Langlands.Global.AdelicFunctoriality.LocalDegree
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Langlands.Global.GlobalPlaceTopologyFacts
import Langlands.TraceFormula.UnramifiedInfiniteCyclicSplit
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Cyclic globalization from exact-exponent character prescription -/

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.BaseChange Langlands.Global
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Global.Artin
open Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic
open Langlands.TraceFormula
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension NumberField TensorProduct

namespace Langlands.BaseChange.Unitary

set_option maxHeartbeats 1400000

variable {K : Type} [Field K] [NumberField K]

attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField

local instance globalizationCompletionCharZero (p : FinitePlace K) : CharZero (FiniteCompletion K p) :=
  charZero_of_injective_algebraMap (algebraMap K (FiniteCompletion K p)).injective

private def valuationCharacter (v : FinitePlace K) (ζ : ℂˣ) :
    (FiniteCompletion K v)ˣ →ₜ* ℂˣ :=
  ⟨(zpowersHom ℂˣ ζ).comp (topologicalData v).orderHom,
    (continuous_of_discreteTopology (f := zpowersHom ℂˣ ζ)).comp
      (Langlands.LocalClassField.WeilReciprocityExistence.orderHom_continuous_isCompact_ker
        (padicField v) (topologicalData v)).1⟩

private theorem valuationCharacter_apply (v : FinitePlace K) (ζ : ℂˣ)
    (x : (FiniteCompletion K v)ˣ) :
    valuationCharacter v ζ x = ζ ^ (FiniteIdeleGroup.localOrder v x).toAdd := by
  change ζ ^ (-WithZero.log ((topologicalData v).discreteValuation (x : FiniteCompletion K v))) = _
  rw [FiniteExtension.topologicalData_discreteValuation, FiniteIdeleGroup.localOrder_apply]

private theorem valuation_chosenUniformizer (v : FinitePlace K) :
    Valued.v (FiniteIdeleGroup.chosenLocalOrderSection v 1 : FiniteCompletion K v) =
      WithZero.exp (-1 : ℤ) := by
  have h := FiniteIdeleGroup.localOrder_chosenLocalOrderSection v 1
  rw [FiniteIdeleGroup.localOrder_apply] at h
  have hlog :
      WithZero.log (Valued.v (FiniteIdeleGroup.chosenLocalOrderSection v 1 : FiniteCompletion K v)) =
        -1 := by omega
  rw [← hlog, WithZero.exp_log]
  exact (Valuation.ne_zero_iff _).2 (Units.ne_zero _)

private theorem exists_place_away_from_two (S : Finset (FinitePlace K)) :
    ∃ v : FinitePlace K, v ∉ S ∧ (2 : 𝓞 K) ∉ v.asIdeal := by
  have htwo :
      {v : FinitePlace K | (2 : 𝓞 K) ∈ v.asIdeal}.Finite := by
    rw [show {v : FinitePlace K | (2 : 𝓞 K) ∈ v.asIdeal} =
        {v : FinitePlace K | v.asIdeal ∣ Ideal.span {(2 : 𝓞 K)}} by
      ext v
      rw [Set.mem_ofPred, Set.mem_ofPred, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]]
    exact Ideal.finite_factors (by simp)
  let : Infinite (FinitePlace K) := numberField_finitePlaces_infinite K
  obtain ⟨v, hv⟩ := (S.finite_toSet.union htwo).exists_notMem
  exact ⟨v, fun h => hv (Or.inl h), fun h => hv (Or.inr h)⟩

/-- Exact-exponent prescription realizes specified powers of one generator as
arithmetic Frobenius elements. The resulting Artin map is trivial on the
archimedean idèles. -/
private theorem exists_cyclicExtension_of_frobeniusPowers [NumberField.IsTotallyReal K]
    (hGW : TotallyRealGrunwaldWangStatement) (S : Finset (FinitePlace K))
    (n : ℕ) (hn : 0 < n) (hfree : HasFreeGrunwaldWangPlace K S n) (j : S → Fin n) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (_ : FiniteDimensional K L) (_ : IsAbelianGalois K L) (g : L ≃ₐ[K] L),
      IsCyclicAlgebra g n ∧
      (∀ a : (InfiniteAdeles K)ˣ,
        arithmeticFiniteArtin K L (ideleClassMap K (infiniteIdelesInclusion K a)) = 1) ∧
      ∀ (v : S) (w : FinitePlace L) (_ : w.asIdeal.LiesOver v.val.asIdeal),
        Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal ∧
        arithFrobAt (𝓞 K) (L ≃ₐ[K] L) w.asIdeal = g ^ (j v).val := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨v₀, hv₀, hv₀two⟩ := exists_place_away_from_two S
  let T := insert v₀ S
  have hfreeT : HasFreeGrunwaldWangPlace K T n := by
    intro r hr hrn hdegree hmin hnonempty
    obtain ⟨v, hv, htwo, hlocal⟩ := hfree r hr hrn hdegree hmin hnonempty
    refine ⟨v, ?_, htwo, hlocal⟩
    rw [Finset.mem_insert, not_or]
    exact ⟨fun h => hv₀two (h ▸ htwo), hv⟩
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn.ne'
  let ζ := Units.mk0 z (hz.ne_zero hn.ne')
  have hζ : IsPrimitiveRoot ζ n := IsPrimitiveRoot.coe_units_iff.mp hz
  let exponent (v : T) : ℕ := if hv : v.val ∈ S then (j ⟨v.val, hv⟩).val else 1
  let η (v : T) := valuationCharacter v.val (ζ ^ exponent v)
  have hη (v : T) : η v ^ n = 1 := by
    apply DFunLike.ext
    intro a
    rw [ContinuousMonoidHom.pow_apply, ContinuousMonoidHom.one_toFun]
    change (valuationCharacter v.val (ζ ^ exponent v) a) ^ n = 1
    rw [valuationCharacter_apply, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, one_zpow]
  obtain ⟨χ, hχ, hχv, hχInf⟩ := hGW K T n hn hfreeT η hη
  have hχv_apply (v : T) (a : (FiniteCompletion K v.val)ˣ) :
      χ (finiteClassInclusion K v.val a) = (ζ ^ exponent v) ^
        (FiniteIdeleGroup.localOrder v.val a).toAdd := by
    exact (DFunLike.congr_fun (hχv v) a).trans (valuationCharacter_apply _ _ _)
  have hχn (a : IdeleClasses K) : χ a ^ n = 1 := by
    simpa only [ContinuousMonoidHom.pow_apply, ContinuousMonoidHom.one_toFun, Pi.one_apply] using
      DFunLike.congr_fun hχ a
  obtain ⟨L, hfin, hgal, hcomm, hdata⟩ :=
    finiteOrderHeckeArtinRealization K χ ⟨n, hn, hχ⟩
  let : NumberField L := NumberField.of_module_finite K L
  let : TopologicalSpace (L ≃ₐ[K] L) := ⊥
  let : IsAbelianGalois K L := { toIsMulCommutative := IsMulCommutative.of_comm hcomm }
  obtain ⟨ρ, θ, hρ, hθ, hNorm, hθρ⟩ := hdata
  have hρeq := eq_of_hasArithmeticArtinNormalization ρ (arithmeticFiniteArtinBot K L)
    hNorm arithmeticFiniteArtin_hasArithmeticArtinNormalization
  have hArtin (a : IdeleClasses K) : θ (arithmeticFiniteArtin K L a) = χ a := by
    rw [hρeq] at hθρ
    exact hθρ a
  let g := ρ (finiteClassInclusion K v₀ (FiniteIdeleGroup.chosenLocalOrderSection v₀ 1))
  have hg : θ g = ζ := by
    let v : T := ⟨v₀, Finset.mem_insert_self _ _⟩
    change θ (ρ (finiteClassInclusion K v.val (FiniteIdeleGroup.chosenLocalOrderSection v.val 1))) = ζ
    rw [hθρ, hχv_apply v, FiniteIdeleGroup.localOrder_chosenLocalOrderSection, zpow_one]
    simp [exponent, v, hv₀]
  have hgen (τ : L ≃ₐ[K] L) : τ ∈ Submonoid.powers g := by
    obtain ⟨a, ha⟩ := hρ τ
    have hτ : θ τ ^ n = 1 := by rw [← ha, hθρ, hχn]
    obtain ⟨m, _, hm⟩ := hζ.eq_pow_of_mem_rootsOfUnity ((mem_rootsOfUnity n _).2 hτ)
    exact ⟨m, hθ (by rw [map_pow, hg, hm])⟩
  have hord : orderOf g = n := by
    rw [← orderOf_injective θ.toMonoidHom hθ g]
    exact (congrArg orderOf hg).trans (IsPrimitiveRoot.iff_orderOf.mp hζ)
  have hrank : Module.finrank K L = n :=
    (IsGalois.card_aut_eq_finrank K L).symm.trans
      ((orderOf_eq_card_of_forall_mem_powers hgen).symm.trans hord)
  refine ⟨L, inferInstance, inferInstance, inferInstance, hfin, inferInstance, g,
    ⟨inferInstance, hrank, inferInstance, hord, ?_⟩, ?_, ?_⟩
  · intro x hx
    apply IntermediateField.mem_bot.mp
    apply (IsGalois.mem_bot_iff_fixed x).2
    intro τ
    obtain ⟨m, rfl⟩ := hgen τ
    change (g ^ m) x = x
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hx]
  · intro a
    apply hθ
    rw [map_one, hArtin]
    exact DFunLike.congr_fun hχInf a
  · intro v w hw
    let v' : T := ⟨v.val, Finset.mem_insert_of_mem v.property⟩
    have hu : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
      refine isUnramifiedAt_of_arithmeticFiniteArtin_finiteClassInclusion_eq_one v.val ?_ w hw
      intro a ha
      apply hθ
      rw [map_one, hArtin, hχv_apply v' a,
        (FiniteIdeleGroup.localOrder_eq_zero_iff v.val a).2 ha, zpow_zero]
    refine ⟨hu, hθ ?_⟩
    rw [← arithmeticFiniteArtin_finiteClassInclusion_eq_arithFrobAt v.val w hw hu _
      (valuation_chosenUniformizer v.val), hArtin,
      hχv_apply v', FiniteIdeleGroup.localOrder_chosenLocalOrderSection, zpow_one, map_pow, hg]
    simp [exponent, v', v.property]

private theorem isUnramifiedAtInfinitePlaces_of_artin_infinity
    {L : Type} [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    [IsAbelianGalois K L]
    (h : ∀ a : (InfiniteAdeles K)ˣ,
      arithmeticFiniteArtin K L (ideleClassMap K (infiniteIdelesInclusion K a)) = 1) :
    IsUnramifiedAtInfinitePlaces K L := by
  classical
  open GlobalClassFieldTheory.Reciprocity in
  have local_eq_one (v : InfinitePlace K) (x : v.Completionˣ) :
      chosenInfinitePlaceArtinMonoidHom (K := K) (L := L) v x = 1 := by
    let a : (InfiniteAdeles K)ˣ := (_root_.IdeleGroup.infinitePlaceIdele v x).1
    have hclass : nyllIdeleClassEquiv K (_root_.IdeleGroup.infinitePlaceIdeleClass v x) =
        ideleClassMap K (infiniteIdelesInclusion K a) := by
      rw [nyllIdeleClassEquiv_apply]
      change ideleClassMap K
        (_root_.IdeleGroup.equivAdeleRingUnits (_root_.IdeleGroup.infinitePlaceIdele v x)) =
          ideleClassMap K (infiniteIdelesInclusion K a)
      apply congrArg (ideleClassMap K)
      apply (ideleProductEquiv K).injective
      change (ideleProductEquiv K)
        (_root_.IdeleGroup.equivAdeleRingUnits (_root_.IdeleGroup.infinitePlaceIdele v x)) =
          (ideleProductEquiv K) ((ideleProductEquiv K).symm (a, 1))
      rw [ContinuousMulEquiv.apply_symm_apply]
      apply Prod.ext
      · rfl
      · exact map_one (_root_.IdeleGroup.finiteEquivFiniteAdeleUnits (K := K))
    have h₁ := h a
    rw [← hclass, arithmeticFiniteArtin_apply, ContinuousMulEquiv.symm_apply_apply] at h₁
    change (arithmeticGlobalNormResidueMonoidHom K L).comp
      (_root_.IdeleGroup.infinitePlaceIdeleClass v) x = 1 at h₁
    rwa [arithmeticGlobalNormResidueMonoidHom_comp_infinitePlaceIdeleClass,
      arithmeticChosenInfinitePlaceArtinMonoidHom_apply, inv_eq_one] at h₁
  refine ⟨fun w => ?_⟩
  let v := w.comap (algebraMap K L)
  let w₀ := chosenInfinitePlaceAbove (L := L) v
  have hw₀ : w₀.comap (algebraMap K L) = v :=
    chosenInfinitePlaceAbove_comap (L := L) v
  obtain ⟨τ, hτ⟩ := NumberField.InfinitePlace.exists_smul_eq_of_comap_eq
    (w := w₀) (w' := w) hw₀
  rw [← hτ, NumberField.InfinitePlace.isUnramified_smul_iff]
  by_contra hram
  have hConj :=
    GlobalClassFieldTheory.Reciprocity.chosenInfinitePlaceArtinMonoidHom_neg_one_isConj_of_ramified
      (K := K) (L := L) v hram
  have hu := hConj.isUnramified_mk_iff.mpr (local_eq_one v (-1))
  rw [NumberField.InfinitePlace.mk_embedding] at hu
  exact hram hu

private theorem equiv_of_frobeniusFieldEmbeddings
    {F A B : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field A] [Algebra F A] [ValuativeRel A] [TopologicalSpace A]
    [Field B] [Algebra F B] [ValuativeRel B] [TopologicalSpace B]
    {dA dB : ℕ} {a : A ≃ₐ[F] A} {b : B ≃ₐ[F] B}
    (TA : FrobeniusFieldEmbedding F A dA a.toRingEquiv)
    (TB : FrobeniusFieldEmbedding F B dB b.toRingEquiv) (hd : dA = dB)
    (hA : ∀ x : F, TA.fieldMap (algebraMap F A x) = completedBaseFieldMap F x)
    (hB : ∀ x : F, TB.fieldMap (algebraMap F B x) = completedBaseFieldMap F x) :
    ∃ e : A ≃ₐ[F] B, ∀ x, e (a x) = b (e x) := by
  subst dB
  have hrange : TA.fieldMap.range = TB.fieldMap.range :=
    SetLike.coe_injective (TA.fixedField.symm.trans TB.fixedField)
  let eA := RingEquiv.ofLeftInverse (Function.leftInverse_invFun TA.fieldMap.injective)
  let eB := RingEquiv.ofLeftInverse (Function.leftInverse_invFun TB.fieldMap.injective)
  let er := eA.trans ((RingEquiv.subringCongr hrange).trans eB.symm)
  have her (x : A) : TB.fieldMap (er x) = TA.fieldMap x := by
    have he : eB (er x) = RingEquiv.subringCongr hrange (eA x) := eB.apply_symm_apply _
    exact congrArg Subtype.val he
  let e : A ≃ₐ[F] B :=
    { er with
      commutes' := fun x => TB.fieldMap.injective
        ((her (algebraMap F A x)).trans ((hA x).trans (hB x).symm)) }
  refine ⟨e, fun x => TB.fieldMap.injective ?_⟩
  change TB.fieldMap (er (a x)) = TB.fieldMap (b (er x))
  exact (her (a x)).trans ((TA.map_frobenius x).symm.trans
    ((congrArg _ (her x)).symm.trans (TB.map_frobenius (er x))))

/-- The globalization follows from exact-exponent character prescription and
the arithmetic Frobenius comparison for completions. -/
def TotallyRealCyclicEtaleGlobalizationReductionStatement : Prop :=
  TotallyRealGrunwaldWangStatement →
    UnramifiedCompletionFrobeniusEmbeddingStatement.{0, 0} →
      TotallyRealCyclicEtaleGlobalizationStatement

/-- Realize the prescribed local cyclic generators using the arithmetic
character and completion inputs. -/
theorem totallyRealCyclicEtaleGlobalization_of_grunwaldWang :
    TotallyRealCyclicEtaleGlobalizationReductionStatement := by
  classical
  intro hGW hFrob K _ _ _ S n hn P σ hσ hfree
  have cycles (v : S) := (P v).exists_frobeniusCycle (hσ v)
  choose i m d a cA TA coordsA hdeg hcop hbase hcoordA hshiftA hwrapA using cycles
  let j (v : S) : Fin n := ⟨(a v * (m v + 1)) % n, Nat.mod_lt _ hn⟩
  obtain ⟨L, _, _, _, _, _, g, hg, hinf, hfinite⟩ :=
    exists_cyclicExtension_of_frobeniusPowers hGW S n hn hfree j
  let : IsUnramifiedAtInfinitePlaces K L := isUnramifiedAtInfinitePlaces_of_artin_infinity hinf
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, g, hg,
    unramifiedInfiniteCyclicSplit K L g n hg, fun v => ?_⟩
  let F := FiniteCompletion K v.val
  let q := placeAbove L v.val
  let B := FiniteCompletion L q.val
  let toLocal : (L ≃ₐ[K] L) →* ((F ⊗[K] L) ≃ₐ[F] (F ⊗[K] L)) :=
    localGaloisHom K L (.inr v.val)
  let ψ := toLocal g
  have hψ : IsCyclicAlgebra ψ n := isCyclicAlgebra_localGalois K L g n (.inr v.val) hg
  have htmul (t : L ≃ₐ[K] L) (x : F) (y : L) :
      toLocal t (x ⊗ₜ[K] y) = x ⊗ₜ[K] t y := rfl
  obtain ⟨hunram, hqFrob⟩ := hfinite v q.val q.property
  obtain ⟨cB, TB, horderB, hbaseB, hglobal⟩ := hFrob K L v.val q hunram
  let τ := (g ^ a v) ^ (m v + 1)
  have hτ : arithFrobAt (𝓞 K) (L ≃ₐ[K] L) q.val.asIdeal = τ := by
    rw [hqFrob]
    change g ^ ((a v * (m v + 1)) % n) = (g ^ a v) ^ (m v + 1)
    rw [← pow_mul, ← hg.2.2.2.1, pow_mod_orderOf]
  rw [hτ] at hglobal
  let π := (Pi.evalAlgHom F (fun w : FinitePlacesAbove L v.val => FiniteCompletion L w.val) q).comp
    (finiteTensorMap (L := L) v.val)
  have hπ : Function.Surjective π := by
    intro x
    obtain ⟨s, hs⟩ := ((completedTensorComparison K L).1 v.val).2 (Pi.single q x)
    refine ⟨s, ?_⟩
    change finiteTensorMap v.val s q = x
    rw [hs, Pi.single_eq_same]
  have haction (s : F ⊗[K] L) : π (toLocal τ s) = cB (π s) := by
    have hhom : π.comp (toLocal τ).toAlgHom = cB.toAlgHom.comp π := by
      apply Algebra.TensorProduct.ext'
      intro x y
      change finiteTensorMap v.val (toLocal τ (x ⊗ₜ[K] y)) q =
        cB (finiteTensorMap v.val (x ⊗ₜ[K] y) q)
      rw [htmul, finiteTensorMap_tmul, finiteTensorMap_tmul, map_mul]
      change algebraMap F B x * algebraMap L B (τ y) =
        cB (algebraMap F B x) * cB (algebraMap L B y)
      rw [cB.commutes, hglobal]
    exact DFunLike.congr_fun hhom s
  have hactionPow (k : ℕ) (s : F ⊗[K] L) :
      π ((toLocal τ ^ k) s) = (cB ^ k) (π s) := by
    induction k generalizing s with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, haction, ih]
  have hord : orderOf τ = orderOf cB := by
    apply orderOf_eq_orderOf_iff.mpr
    intro k
    constructor
    · intro h
      apply AlgEquiv.ext
      intro y
      obtain ⟨s, rfl⟩ := hπ y
      simpa only [← map_pow, h, map_one, AlgEquiv.one_apply] using
        (hactionPow k s).symm
    · intro h
      apply AlgEquiv.ext
      intro y
      apply (algebraMap L B).injective
      have he := hactionPow k ((1 : F) ⊗ₜ[K] y)
      rw [← map_pow, htmul, h, AlgEquiv.one_apply] at he
      exact (finiteTensorMap_one_tmul v.val ((τ ^ k) y) q).symm.trans
        (he.trans (finiteTensorMap_one_tmul v.val y q))
  have hdegreeB : Module.finrank F B = d v := by
    have horderG : orderOf (g ^ a v) = n := by
      refine (Nat.Coprime.orderOf_pow ?_).trans hg.2.2.2.1
      rw [hg.2.2.2.1]
      exact (hcop v).symm
    have hdiv : m v + 1 ∣ orderOf (g ^ a v) := ⟨d v, horderG.trans (hdeg v).symm⟩
    rw [← horderB, ← hord]
    change orderOf ((g ^ a v) ^ (m v + 1)) = d v
    rw [orderOf_pow_of_dvd (Nat.succ_ne_zero _) hdiv, horderG, ← hdeg v,
      Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
  let α := ψ ^ a v
  have hα : IsCyclicAlgebra α n := hψ.pow_of_coprime (hcop v)
  obtain ⟨m', d', coordsB, b', hdeg', hcyc', hcoordB, hshiftB, _⟩ :=
    exists_cyclicCoordinates (ι := π) hα hπ
  have hd' : d' = d v := hcyc'.2.1.symm.trans hdegreeB
  have hm' : m' = m v := by
    have hdpos : 0 < d v := hdegreeB ▸ (Module.finrank_pos : 0 < Module.finrank F B)
    have hmul := (congrArg ((m' + 1) * ·) hd'.symm).trans (hdeg'.trans (hdeg v).symm)
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hdpos hmul)
  subst m'
  have hwrapB (s : F ⊗[K] L) : coordsB (α s) (Fin.last (m v)) = cB (coordsB s 0) := by
    rw [hcoordB, hcoordB, Fin.val_last, Fin.val_zero, pow_zero, AlgEquiv.one_apply,
      ← AlgEquiv.mul_apply, ← pow_succ]
    have he : α ^ (m v + 1) = toLocal τ := by
      change (toLocal g ^ a v) ^ (m v + 1) = toLocal ((g ^ a v) ^ (m v + 1))
      rw [map_pow, map_pow]
    rw [he, haction]
  have hTA := FrobeniusFieldEmbedding.fieldMap_algebraMap F (TA v) (hbase v)
  obtain ⟨eB, heB⟩ := equiv_of_frobeniusFieldEmbeddings (TA v) TB hdegreeB.symm hTA hbaseB
  let e := (coordsA v).trans ((AlgEquiv.piCongrRight fun _ => eB).trans coordsB.symm)
  have he (x : (P v).L) (r : Fin (m v + 1)) : coordsB (e x) r = eB (coordsA v x r) := by
    change coordsB (coordsB.symm _) r = _
    rw [coordsB.apply_symm_apply]
    rfl
  have hePow (x : (P v).L) : e (((σ v) ^ a v) x) = α (e x) := by
    apply coordsB.injective
    funext r
    refine Fin.lastCases ?_ (fun t => ?_) r
    · rw [he, hwrapA v, hwrapB, he, heB]
    · rw [he, hshiftA v, hshiftB, he]
  have heAut : e.autCongr ((σ v) ^ a v) = α := by
    apply AlgEquiv.ext
    intro x
    change e (((σ v) ^ a v) (e.symm x)) = α x
    rw [hePow, e.apply_symm_apply]
  obtain ⟨b, hb⟩ := exists_pow_eq_self_of_coprime (x := σ v)
    (show (a v).Coprime (orderOf (σ v)) from (hσ v).2.2.2.1 ▸ hcop v)
  have hmod : a v * b ≡ 1 [MOD n] := by
    rw [← (hσ v).2.2.2.1, ← pow_eq_pow_iff_modEq (x := σ v), pow_mul, pow_one]
    exact hb
  have hpowB : α ^ b = ψ := by
    change (ψ ^ a v) ^ b = ψ
    rw [← pow_mul]
    have h := pow_eq_pow_iff_modEq.mpr (hψ.2.2.2.1.symm ▸ hmod : a v * b ≡ 1 [MOD orderOf ψ])
    exact h.trans (pow_one ψ)
  have heG : e.autCongr (σ v) = ψ := by rw [← hb, map_pow, heAut, hpowB]
  refine ⟨⟨e, fun x => ?_⟩, fun hfield => ?_⟩
  · have hh := DFunLike.congr_fun heG (e x)
    change e (σ v (e.symm (e x))) = ψ (e x) at hh
    rwa [e.symm_apply_apply] at hh
  · let : Field (P v).L := hfield.toField
    let c := AlgEquiv.ofBijective (finiteTensorMap (L := L) v.val)
      ((completedTensorComparison K L).1 v.val)
    let : NoZeroDivisors (∀ w : FinitePlacesAbove L v.val, FiniteCompletion L w.val) :=
      (e.trans c).symm.toRingEquiv.toMulEquiv.noZeroDivisors _
    have hq (w : FinitePlacesAbove L v.val) : w = q := by
      by_contra hne
      let x : ∀ t : FinitePlacesAbove L v.val, FiniteCompletion L t.val := Pi.single w 1
      let y : ∀ t : FinitePlacesAbove L v.val, FiniteCompletion L t.val := Pi.single q 1
      have hz : x * y = 0 := by
        funext t
        by_cases ht : t = w
        · subst t
          simp [x, y, Pi.single_eq_of_ne hne]
        · simp [x, y, Pi.single_eq_of_ne ht]
      rcases mul_eq_zero.mp hz with hx | hy
      · exact one_ne_zero (α := FiniteCompletion L w.val) (by simpa [x] using congrFun hx w)
      · exact one_ne_zero (α := B) (by simpa [y] using congrFun hy q)
    have hπinj : Function.Injective π := by
      intro s t h
      apply c.injective
      funext w
      rw [hq w]
      exact h
    exact ⟨q, hq, hunram,
      (AlgEquiv.ofBijective π ⟨hπinj, hπ⟩).toLinearEquiv.finrank_eq.symm.trans hψ.2.1⟩

end Langlands.BaseChange.Unitary
