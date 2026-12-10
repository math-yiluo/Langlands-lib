import Langlands.BaseChange.Unitary.SimilitudeSplitBorelHaar
import Langlands.BaseChange.Unitary.SimilitudeSplitTorusNorm
import Langlands.Analysis.Local.ProductAutomorphismModulus

/-! # Borel factors of a split similitude over a coefficient cycle -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology

namespace Langlands.BaseChange.Unitary.UnramifiedEtaleCoordinates.Cycle

open GeneralLinear TwistedVanDijk RankinSelberg

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {E : UnramifiedEtaleCoordinates F} {σ : E.L ≃ₐ[F] E.L}
  {l n : ℕ} (A : E.Cycle σ l) {C : SimilitudeModel E.L n} (P : C.SplitCoefficients)

local notation "B" => BlockShape.singletons n
local notation "J" => Fin (A.lengthPred + 1)
local notation "R" => E.B A.index

private def leviCycleEquiv : (B).Levi E.L ≃ₜ* (J → (B).Levi R) where
  toFun m j i := A.linearCoordinates 1 (m i) j
  invFun v i := (A.linearCoordinates 1).symm (fun j => v j i)
  left_inv m := funext fun i => (A.linearCoordinates 1).symm_apply_apply (m i)
  right_inv v := funext fun j => funext fun i =>
    congrFun ((A.linearCoordinates 1).apply_symm_apply (fun k => v k i)) j
  map_mul' m k := funext fun j => funext fun i => congrFun ((A.linearCoordinates 1).map_mul
    (m i) (k i)) j
  continuous_toFun := continuous_pi fun j => continuous_pi fun i =>
    (continuous_apply j).comp ((A.linearCoordinates 1).continuous.comp (continuous_apply i))
  continuous_invFun := continuous_pi fun i => (A.linearCoordinates 1).symm.continuous.comp
    (continuous_pi fun j => (continuous_apply i).comp (continuous_apply j))

/-- Diagonal and multiplier coordinates on the torus, by field in the coefficient cycle. -/
def torusLeviCycleEquiv : C.T ≃ₜ* (J → (B).Levi R) × (J → GeneralLinear 1 R) := by
  let e := A.leviCycleEquiv (n := n)
  let b := A.linearCoordinates 1
  exact P.torusLeviEquiv.trans
    ⟨e.toMulEquiv.prodCongr b.toMulEquiv,
      (e.continuous.comp continuous_fst).prodMk (b.continuous.comp continuous_snd),
      (e.symm.continuous.comp continuous_fst).prodMk (b.symm.continuous.comp continuous_snd)⟩

@[simp] theorem torusLeviCycleEquiv_fst (t : C.T) (j : J) (i : Fin n) :
    (A.torusLeviCycleEquiv P t).1 j i =
      A.linearCoordinates 1 ((P.torusLeviEquiv t).1 i) j := rfl

@[simp] theorem torusLeviCycleEquiv_snd (t : C.T) (j : J) :
    (A.torusLeviCycleEquiv P t).2 j =
      A.linearCoordinates 1 ((P.torusLeviEquiv t).2) j := rfl

private theorem linearCoordinates_leviEmbedding (m : (B).Levi E.L) (j : J) :
    A.linearCoordinates n ((B).leviEmbedding E.L m) j =
      (B).leviEmbedding R (A.leviCycleEquiv m j) := by
  apply Units.ext
  ext i k
  have h (a b : Fin n) :
      A.linearCoordinates n ((B).leviEmbedding E.L m) j ((B).index a 0) ((B).index b 0) =
        (B).leviEmbedding R (A.leviCycleEquiv m j) ((B).index a 0) ((B).index b 0) := by
    rw [cyclicProductGLCoordinates_apply_apply]
    by_cases hab : a = b
    · subst b
      rw [(B).leviEmbedding_apply_same, (B).leviEmbedding_apply_same]
      change _ = A.linearCoordinates 1 (m a) j 0 0
      rw [cyclicProductGLCoordinates_apply_apply]
    · rw [(B).leviEmbedding_apply_ne E.L _ _ _ hab, (B).leviEmbedding_apply_ne R _ _ _ hab,
        map_zero, Pi.zero_apply]
  have hik := h i k
  rwa [BlockShape.singletons_index, BlockShape.singletons_index] at hik

theorem linearCoordinates_groupLinearEquiv_torus_fst (t : C.T) (j : J) :
    A.linearCoordinates n (P.groupLinearEquiv t.val).1 j =
      (B).leviEmbedding R ((A.torusLeviCycleEquiv P t).1 j) := by
  rw [P.groupLinearEquiv_torus, A.linearCoordinates_leviEmbedding]
  rfl

private theorem determinant_linearCoordinates_scalar (x : E.Lˣ) (j : J) :
    determinant (A.linearCoordinates 1 (scalarGeneralLinearEquiv E.L x) j) = A.unitCoordinate j x := by
  apply Units.ext
  change Matrix.det ((A.linearCoordinates 1 (scalarGeneralLinearEquiv E.L x) j).val) = _
  rw [Matrix.det_fin_one, cyclicProductGLCoordinates_apply_apply]
  rfl

@[simp] theorem determinant_torusLeviCycleEquiv_fst (t : C.T) (j : J) (i : Fin n) :
    determinant ((A.torusLeviCycleEquiv P t).1 j i) = A.unitCoordinate j ((P.torusEquiv t).1 i) :=
  A.determinant_linearCoordinates_scalar _ j

@[simp] theorem determinant_torusLeviCycleEquiv_snd (t : C.T) (j : J) :
    determinant ((A.torusLeviCycleEquiv P t).2 j) = A.unitCoordinate j (P.torusEquiv t).2 :=
  A.determinant_linearCoordinates_scalar _ j

private theorem linearCoordinates_mem_radical_iff (g : GeneralLinear n E.L) :
    (∀ i, A.linearCoordinates n g i ∈ (B).unipotentSubgroup R) ↔
      g ∈ (B).unipotentSubgroup E.L := by
  simp only [BlockShape.singletons_unipotentSubgroup, mem_upperUnipotent_iff]
  constructor
  · intro h
    constructor
    · intro a b hab
      apply A.coordinates.injective
      funext i
      change A.coordinates (g a b) i = A.coordinates 0 i
      rw [map_zero, Pi.zero_apply, ← cyclicProductGLCoordinates_apply_apply]
      exact (h i).1 a b hab
    · intro a
      apply A.coordinates.injective
      funext i
      change A.coordinates (g a a) i = A.coordinates 1 i
      rw [map_one, Pi.one_apply, ← cyclicProductGLCoordinates_apply_apply]
      exact (h i).2 a
  · intro h i
    constructor
    · intro a b hab
      change A.linearCoordinates n g i a b = 0
      rw [cyclicProductGLCoordinates_apply_apply, h.1 a b hab, map_zero, Pi.zero_apply]
    · intro a
      rw [cyclicProductGLCoordinates_apply_apply, h.2 a, map_one, Pi.one_apply]

/-- The split unipotent radical is the product of general linear radicals in the cycle. -/
def radicalLeviCycleEquiv [NeZero n] : C.N ≃ₜ* (J → (B).unipotentSubgroup R) := by
  let e := A.linearCoordinates n
  let b := P.radicalLeviEquiv
  let d : (B).unipotentSubgroup E.L ≃ₜ* (J → (B).unipotentSubgroup R) :=
    { toFun := fun g j => ⟨e g.val j, (A.linearCoordinates_mem_radical_iff g.val).mpr g.property j⟩
      invFun := fun v => ⟨e.symm (fun j => (v j).val),
        (A.linearCoordinates_mem_radical_iff _).mp (by
          change ∀ j, e (e.symm (fun j => (v j).val)) j ∈ (B).unipotentSubgroup R
          rw [e.apply_symm_apply]
          exact fun j => (v j).property)⟩
      left_inv := fun g => Subtype.ext (e.symm_apply_apply g.val)
      right_inv := fun v => funext fun j => Subtype.ext
        (congrFun (e.apply_symm_apply (fun k => (v k).val)) j)
      map_mul' := fun g h => funext fun j => Subtype.ext (congrFun (e.map_mul g.val h.val) j)
      continuous_toFun := continuous_pi fun j =>
        ((continuous_apply j).comp (e.continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp (continuous_pi fun j =>
        continuous_subtype_val.comp (continuous_apply j))).subtype_mk _ }
  exact b.trans d

@[simp] theorem radicalLeviCycleEquiv_val [NeZero n] (u : C.N) (j : J) :
    (A.radicalLeviCycleEquiv P u j).val = A.linearCoordinates n (P.radicalLeviEquiv u).val j :=
  rfl

attribute [local instance high] SimilitudeModel.borelMeasurableSpace generalLinearBorel
attribute [local instance] SimilitudeModel.borelSpace generalLinear_borelSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_locallyCompactSpace
  unipotentSubgroup_secondCountable unipotentSubgroup_locallyCompact

variable [NeZero n]

local instance : T2Space R := (E.localData A.index).fieldT2

/-- The upper Borel modulus is the product of the field radical conjugation moduli. -/
theorem borelModulus_eq_cycle (t : C.T) :
    C.borelModulus t =
      ∏ j : J, mulEquivHaarChar (unipotentConj B ((A.torusLeviCycleEquiv P t).1 j)) := by
  let e := A.radicalLeviCycleEquiv P
  let : SecondCountableTopology C.N := e.toHomeomorph.secondCountableTopology
  let : LocallyCompactSpace C.N := e.toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  let b (j : J) := unipotentConj B ((A.torusLeviCycleEquiv P t).1 j)
  change mulEquivHaarChar (C.torusConj t) = ∏ j : J, mulEquivHaarChar (b j)
  apply HarmonicAnalysis.mulEquivHaarChar_eq_prod_of_coordinates e.symm
  intro v
  apply e.injective
  funext j
  apply Subtype.ext
  change (A.radicalLeviCycleEquiv P (C.torusConj t (e.symm v)) j).val =
    (e (e.symm (fun k => b k (v k))) j).val
  rw [e.apply_symm_apply, A.radicalLeviCycleEquiv_val, P.radicalLeviEquiv_torusConj_val]
  simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply,
    A.linearCoordinates_leviEmbedding, b, coe_unipotentConj]
  change (B).leviEmbedding R ((A.torusLeviCycleEquiv P t).1 j) * (e (e.symm v) j).val *
    ((B).leviEmbedding R ((A.torusLeviCycleEquiv P t).1 j))⁻¹ = _
  rw [e.apply_symm_apply]

/-- The upper radical Haar is the pullback of the product of the normalized field
radical measures. -/
theorem radicalHaar_eq_cycle :
    C.radicalHaar = Measure.map (A.radicalLeviCycleEquiv P).symm
      (Measure.pi fun _ : J => orbitalDescentRadicalHaar (E := R) B) := by
  let e := A.radicalLeviCycleEquiv P
  let μ (j : J) : Measure ((B).unipotentSubgroup R) := orbitalDescentRadicalHaar (E := R) B
  let : ∀ j, (μ j).IsHaarMeasure := fun _ => orbitalDescentRadicalHaar_isHaarMeasure B
  let : SecondCountableTopology C.N := e.toHomeomorph.secondCountableTopology
  let : LocallyCompactSpace C.N := e.toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  let : C.radicalHaar.IsHaarMeasure := by unfold SimilitudeModel.radicalHaar; infer_instance
  refine Langlands.Shimura.KottwitzLocal.eq_map_symm_of_measure_eq_one e C.radicalHaar
    (Measure.pi μ) (C.radicalLevel.subgroup : Set C.N)
    C.radicalLevel.openSubgroup.isOpen.measurableSet C.radicalHaar_level ?_
  rw [show e.symm ⁻¹' (C.radicalLevel.subgroup : Set C.N) =
    Set.univ.pi (fun _ : J => {u : (B).unipotentSubgroup R | u.val ∈ TwistedVanDijk.integralGL R n})
      from Set.ext fun u => by
        let v := e.symm u
        change v.val ∈ C.K.subgroup ↔ ∀ j ∈ Set.univ, (u j).val ∈ TwistedVanDijk.integralGL R n
        simp only [Set.mem_univ, true_implies]
        have hv : e v = u := e.apply_symm_apply u
        rw [← hv, P.mem_K_iff E.integralCoefficients E.hasCompactPowers_iff]
        have hm : (P.groupEquiv v.val).2 = 1 := ((P.mem_N_iff v.val).mp v.property).2
        rw [hm, and_iff_left (E.integralCoefficients.toSubmonoid.units.one_mem)]
        exact (A.linearCoordinates_integral_iff n (P.radicalLeviEquiv v).val).symm]
  rw [Measure.pi_pi]
  change (∏ j : J, μ j {u : (B).unipotentSubgroup R | u.val ∈ TwistedVanDijk.integralGL R n}) = 1
  simp only [μ, orbitalDescentRadicalHaar_integral, Finset.prod_const_one]

/-- The upper torus Haar becomes the two finite products of field Levi and multiplier Haar
measures in the cycle. -/
theorem torusHaar_eq_cycle :
    let T := E.localData A.index
    C.torusHaar = Measure.map (A.torusLeviCycleEquiv P).symm
      ((Measure.pi fun _ : J => orbitalDescentLeviHaar R B).prod
        (Measure.pi fun _ : J => (integralLinearHaar (topology := inferInstanceAs (TopologicalSpace R))
          T.Integers T.isOpen_integers T.isCompact_integers : Measure (GeneralLinear 1 R)))) := by
  let e := A.torusLeviCycleEquiv P
  let T := E.localData A.index
  let O := T.Integers
  let μM (j : J) : Measure ((B).Levi R) := orbitalDescentLeviHaar R B
  let μ₁ (j : J) : Measure (GeneralLinear 1 R) :=
    integralLinearHaar (topology := inferInstanceAs (TopologicalSpace R))
      O T.isOpen_integers T.isCompact_integers
  have hMH : ∀ j, (μM j).IsHaarMeasure := fun _ => orbitalDescentLeviHaar_isHaarMeasure R B
  let : ∀ j, (μ₁ j).IsHaarMeasure := fun _ => by
    dsimp [μ₁, integralLinearHaar]
    infer_instance
  let : BorelSpace ((B).Levi R) := Pi.borelSpace
  let : MeasurableMul ((B).Levi R) := ⟨fun _ => (continuous_const.mul continuous_id).measurable,
    fun _ => (continuous_id.mul continuous_const).measurable⟩
  have hMF : ∀ j, SigmaFinite (μM j) := fun _ => by
    dsimp [μM, orbitalDescentLeviHaar]
    infer_instance
  let : ∀ j, MeasurableMul ((fun _ : J => (B).Levi R) j) := fun _ => inferInstance
  let : (Measure.pi μM).IsHaarMeasure := by
    exact @Measure.pi.isHaarMeasure _ _ _ _ μM hMF _ _ hMH _
  let : (Measure.pi μ₁).IsHaarMeasure := inferInstance
  let : SecondCountableTopology C.T := e.toHomeomorph.secondCountableTopology
  let : LocallyCompactSpace C.T := e.toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  let : C.torusHaar.IsHaarMeasure := by unfold SimilitudeModel.torusHaar; infer_instance
  refine Langlands.Shimura.KottwitzLocal.eq_map_symm_of_measure_eq_one e C.torusHaar
    ((Measure.pi μM).prod (Measure.pi μ₁)) (C.torusLevel.subgroup : Set C.T)
    C.torusLevel.openSubgroup.isOpen.measurableSet C.torusHaar_level ?_
  rw [show e.symm ⁻¹' (C.torusLevel.subgroup : Set C.T) =
    (Set.univ.pi fun _ : J => {m : (B).Levi R | ∀ i, m i ∈ standardMaximalCompact R ((B).size i)}) ×ˢ
      (Set.univ.pi fun _ : J => (TwistedVanDijk.integralGL R 1 : Set (GeneralLinear 1 R)))
      from Set.ext fun m => by
        let t := e.symm m
        change t ∈ C.torusLevel.subgroup ↔
          (∀ j ∈ Set.univ, ∀ i, m.1 j i ∈ TwistedVanDijk.integralGL R 1) ∧
            (∀ j ∈ Set.univ, m.2 j ∈ TwistedVanDijk.integralGL R 1)
        simp only [Set.mem_univ, true_implies]
        have hm : A.torusLeviCycleEquiv P t = m := e.apply_symm_apply m
        rw [← hm, P.torusEquiv_mem_level_iff E.integralCoefficients E.hasCompactPowers_iff]
        simp only [torusLeviCycleEquiv_fst, torusLeviCycleEquiv_snd]
        refine and_congr ?_ ?_
        · rw [forall_comm]
          simp only [A.linearCoordinates_integral_iff]
          exact forall_congr' fun i => (scalarGeneralLinearEquiv_mem_integralSubgroup_iff
            E.integralCoefficients ((P.torusEquiv t).1 i)).symm
        · rw [A.linearCoordinates_integral_iff, P.torusLeviEquiv_snd,
            scalarGeneralLinearEquiv_mem_integralSubgroup_iff]]
  rw [Measure.prod_prod, @Measure.pi_pi _ _ _ _ μM hMF, Measure.pi_pi]
  have hM (j : J) : μM j {m | ∀ i, m i ∈ standardMaximalCompact R ((B).size i)} = 1 :=
    orbitalDescentLeviHaar_integral R B
  have h₁ (j : J) : μ₁ j (TwistedVanDijk.integralGL R 1 : Set (GeneralLinear 1 R)) = 1 := by
    have ho : IsOpen (O : Set R) := T.isOpen_integers
    have hc : IsCompact (O : Set R) := T.isCompact_integers
    let K := compactOpenPositive (GeneralLinearGroup.integralOpenSubgroup (Fin 1) O ho)
      (GeneralLinearGroup.isCompact_integralOpenSubgroup (Fin 1) O ho hc)
    change Measure.haarMeasure K K = 1
    exact Measure.haarMeasure_self
  simp only [hM, h₁, Finset.prod_const_one, mul_one]

end Langlands.BaseChange.Unitary.UnramifiedEtaleCoordinates.Cycle
