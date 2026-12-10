import Langlands.BaseChange.Unitary.SimilitudeSplitTorus
import Langlands.BaseChange.Unitary.SimilitudeEtaleCycle
import Langlands.BaseChange.SphericalBorelIntegral
import Langlands.BaseChange.ConcordantScalarTranslate
import Langlands.BaseChange.GeneralLinearActualModulus
import Langlands.BaseChange.TwistedVanDijk.KernelFunction
import Langlands.Group.GL.BlockModulusHaarProof
import Langlands.HarmonicAnalysis.TriangularHaarModulus

/-! # The split similitude Borel in general linear Levi and radical coordinates -/

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped NNReal

namespace Langlands.BaseChange.Unitary.SimilitudeModel.SplitCoefficients

open GeneralLinear TwistedVanDijk

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} {C : SimilitudeModel S n}
  (P : C.SplitCoefficients)

local notation "B" => BlockShape.singletons n

private theorem scalarGeneralLinearEquiv_eq_scalar (x : Sˣ) :
    scalarGeneralLinearEquiv S x = (GeneralLinear.scalar x : GeneralLinear 1 S) := by
  apply Units.ext
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i
  subst j
  simp [Matrix.scalar_apply]
  rfl

/-- The torus coordinates valued in the singleton Levi and the rank-one general linear group. -/
def torusLeviEquiv : C.T ≃ₜ* (B).Levi S × GeneralLinear 1 S := by
  let e := scalarGeneralLinearEquiv S
  let eM : (Fin n → Sˣ) ≃ₜ* (B).Levi S :=
    ⟨MulEquiv.piCongrRight (fun _ => e.toMulEquiv),
      continuous_pi fun i => e.continuous.comp (continuous_apply i),
      continuous_pi fun i => e.symm.continuous.comp (continuous_apply i)⟩
  exact P.torusEquiv.trans
    ⟨eM.toMulEquiv.prodCongr e.toMulEquiv,
      (eM.continuous.comp continuous_fst).prodMk (e.continuous.comp continuous_snd),
      (eM.symm.continuous.comp continuous_fst).prodMk (e.symm.continuous.comp continuous_snd)⟩

theorem torusLeviEquiv_fst (t : C.T) :
    (P.torusLeviEquiv t).1 = BlockShape.singletonLevi S (P.torusEquiv t).1 := by
  funext i
  exact scalarGeneralLinearEquiv_eq_scalar ((P.torusEquiv t).1 i)

@[simp] theorem torusLeviEquiv_snd (t : C.T) :
    (P.torusLeviEquiv t).2 = scalarGeneralLinearEquiv S (P.torusEquiv t).2 := rfl

theorem groupLinearEquiv_torus (t : C.T) :
    P.groupLinearEquiv t.val =
      ((B).leviEmbedding S (P.torusLeviEquiv t).1, (P.torusLeviEquiv t).2) := by
  rw [P.torusLeviEquiv_fst]
  apply Prod.ext
  · exact congrArg (fun x : GeneralLinear n S × Sˣ => x.1) (P.groupEquiv_torusEquiv t)
  · rfl

/-- The unipotent radical in the singleton parabolic of the general linear factor. -/
def radicalLeviEquiv [NeZero n] : C.N ≃ₜ* (B).unipotentSubgroup S :=
  P.radicalEquiv.trans (subgroupContinuousMulEquivOfEq
    (BlockShape.singletons_unipotentSubgroup (n := n) S).symm)

@[simp] theorem radicalLeviEquiv_val [NeZero n] (u : C.N) :
    (P.radicalLeviEquiv u).val = (P.groupEquiv u.val).1 := rfl

theorem groupLinearEquiv_radical [NeZero n] (u : C.N) :
    P.groupLinearEquiv u.val = ((P.radicalLeviEquiv u).val, 1) := by
  apply Prod.ext
  · rfl
  · change (P.groupLinearEquiv u.val).2 = 1
    rw [P.groupLinearEquiv_snd, ((P.mem_N_iff u.val).mp u.property).2, map_one]

theorem radicalLeviEquiv_torusConj_val [IsTopologicalRing S] [NeZero n] (t : C.T) (u : C.N) :
    (P.radicalLeviEquiv (C.torusConj t u)).val =
      (B).leviEmbedding S (P.torusLeviEquiv t).1 * (P.radicalLeviEquiv u).val *
        ((B).leviEmbedding S (P.torusLeviEquiv t).1)⁻¹ := by
  change (P.groupLinearEquiv (t.val * u.val * t.val⁻¹)).1 =
    (B).leviEmbedding S (P.torusLeviEquiv t).1 * (P.radicalLeviEquiv u).val *
      ((B).leviEmbedding S (P.torusLeviEquiv t).1)⁻¹
  rw [map_mul, map_mul, map_inv, P.groupLinearEquiv_torus, P.groupLinearEquiv_radical]
  rfl

end Langlands.BaseChange.Unitary.SimilitudeModel.SplitCoefficients

namespace Langlands.BaseChange.Unitary.SimilitudeModel.SplitCoefficients

open GeneralLinear TwistedVanDijk RankinSelberg

attribute [local instance high] SimilitudeModel.borelMeasurableSpace generalLinearBorel
attribute [local instance] SimilitudeModel.borelSpace generalLinear_borelSpace
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  unipotentSubgroup_secondCountable unipotentSubgroup_locallyCompact

variable {F : Type*} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] {C : SimilitudeModel F n}
  (P : C.SplitCoefficients)

local notation "B" => BlockShape.singletons n
local notation "T" => LocalFieldData.ofInstances F

/-- In the split coordinates over a field, the radical measure is the normalized general
linear radical measure. -/
theorem radicalHaar_eq_field :
    C.radicalHaar = Measure.map P.radicalLeviEquiv.symm (orbitalDescentRadicalHaar (E := F) B) := by
  let e := P.radicalLeviEquiv
  let : SecondCountableTopology C.N := e.toHomeomorph.secondCountableTopology
  let : LocallyCompactSpace C.N := e.toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  let O := (T).Integers
  let : C.radicalHaar.IsHaarMeasure := by unfold SimilitudeModel.radicalHaar; infer_instance
  refine Langlands.Shimura.KottwitzLocal.eq_map_symm_of_measure_eq_one e
    C.radicalHaar _ (C.radicalLevel.subgroup : Set C.N)
    C.radicalLevel.openSubgroup.isOpen.measurableSet C.radicalHaar_level ?_
  rw [show e.symm ⁻¹' (C.radicalLevel.subgroup : Set C.N) =
    {u : (B).unipotentSubgroup F | u.val ∈ TwistedVanDijk.integralGL F n} from Set.ext fun u => by
      let v := e.symm u
      change v.val ∈ C.K.subgroup ↔ u.val ∈ TwistedVanDijk.integralGL F n
      have hv : (P.groupEquiv v.val).1 = u.val :=
        congrArg Subtype.val (e.apply_symm_apply u)
      rw [P.mem_K_iff O (HasCompactPowers.iff_mem_integers T), hv]
      have hm : (P.groupEquiv v.val).2 = 1 := ((P.mem_N_iff v.val).mp v.property).2
      rw [hm, and_iff_left (O.toSubmonoid.units.one_mem)]
      rfl]
  exact orbitalDescentRadicalHaar_integral B

set_option maxHeartbeats 600000 in
/-- The torus measure over a split field is the product of the general linear Levi measure
and the volume-one rank-one measure. -/
theorem torusHaar_eq_field :
    C.torusHaar = Measure.map P.torusLeviEquiv.symm
      ((orbitalDescentLeviHaar F B).prod
        (integralLinearHaar (topology := ‹TopologicalSpace F›)
          (T).Integers (T).isOpen_integers (T).isCompact_integers :
          Measure (GeneralLinear 1 F))) := by
  let e := P.torusLeviEquiv
  let O := (T).Integers
  let μ := (integralLinearHaar (topology := ‹TopologicalSpace F›)
    O (T).isOpen_integers (T).isCompact_integers :
    Measure (GeneralLinear 1 F))
  let : SecondCountableTopology C.T := e.toHomeomorph.secondCountableTopology
  let : LocallyCompactSpace C.T := e.toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  let : C.torusHaar.IsHaarMeasure := by unfold SimilitudeModel.torusHaar; infer_instance
  let : μ.IsHaarMeasure := by dsimp [μ, integralLinearHaar]; infer_instance
  let : (orbitalDescentLeviHaar F B).IsHaarMeasure :=
    orbitalDescentLeviHaar_isHaarMeasure F B
  refine Langlands.Shimura.KottwitzLocal.eq_map_symm_of_measure_eq_one e
    C.torusHaar ((orbitalDescentLeviHaar F B).prod μ) (C.torusLevel.subgroup : Set C.T)
    C.torusLevel.openSubgroup.isOpen.measurableSet C.torusHaar_level ?_
  rw [show e.symm ⁻¹' (C.torusLevel.subgroup : Set C.T) =
    {m : (B).Levi F | ∀ i, m i ∈ standardMaximalCompact F ((B).size i)} ×ˢ
      (TwistedVanDijk.integralGL F 1 : Set (GeneralLinear 1 F)) from Set.ext fun m => by
        let t := e.symm m
        change t ∈ C.torusLevel.subgroup ↔
          (∀ i, m.1 i ∈ TwistedVanDijk.integralGL F 1) ∧ m.2 ∈ TwistedVanDijk.integralGL F 1
        have hm : P.torusLeviEquiv t = m := e.apply_symm_apply m
        rw [← hm, P.torusEquiv_mem_level_iff O (HasCompactPowers.iff_mem_integers T)]
        change _ ↔ (∀ i, scalarGeneralLinearEquiv F ((P.torusEquiv t).1 i) ∈
          GeneralLinearGroup.integralSubgroup (Fin 1) O) ∧
          scalarGeneralLinearEquiv F (P.torusEquiv t).2 ∈
            GeneralLinearGroup.integralSubgroup (Fin 1) O
        simp only [scalarGeneralLinearEquiv_mem_integralSubgroup_iff]]
  rw [Measure.prod_prod, orbitalDescentLeviHaar_integral]
  change 1 * μ (GeneralLinearGroup.integralSubgroup (Fin 1) O : Set (GeneralLinear 1 F)) = 1
  rw [one_mul]
  let : T2Space F := (T).fieldT2
  have ho : IsOpen (O : Set F) := (T).isOpen_integers
  have hc : IsCompact (O : Set F) := (T).isCompact_integers
  let J := compactOpenPositive
    (GeneralLinearGroup.integralOpenSubgroup (Fin 1) O ho)
    (GeneralLinearGroup.isCompact_integralOpenSubgroup (Fin 1) O ho hc)
  change Measure.haarMeasure J J = 1
  exact Measure.haarMeasure_self

end Langlands.BaseChange.Unitary.SimilitudeModel.SplitCoefficients

namespace Langlands.BaseChange

open Correspondence GeneralLinear RankinSelberg TwistedVanDijk Unramified

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  unipotentSubgroup_secondCountable unipotentSubgroup_locallyCompact

variable {p : ℕ} [Fact p.Prime] (F : PadicField p) {n : ℕ} (B : BlockShape n)

/-- On the ambient radical the modulus of Levi conjugation is the explicit field modulus. -/
theorem mulEquivHaarChar_unipotentConj (m : B.Levi F.Carrier) :
    mulEquivHaarChar (unipotentConj B m) =
      (F.canonicalTopologicalData.leviModulus B m : ℝ≥0) := by
  let e := B.unipotentAmbientEquivContinuous F.Carrier
  let a := (e.trans (unipotentConj B m)).trans e.symm
  have ha : ⇑a = B.leviAction F.Carrier m := by
    funext u
    apply e.injective
    apply Subtype.ext
    change (e (e.symm (unipotentConj B m (e u)))).val = _
    rw [e.apply_symm_apply, coe_unipotentConj]
    exact (B.unipotentAmbientEquiv_leviAction F.Carrier m u).symm
  have he : e.symm.trans (a.trans e) = unipotentConj B m := by
    apply ContinuousMulEquiv.ext
    intro u
    change e (e.symm (unipotentConj B m (e (e.symm u)))) = _
    rw [e.apply_symm_apply, e.apply_symm_apply]
  let : LocallyCompactSpace (B.unipotentRadical F.Carrier) :=
    e.toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  let : SecondCountableTopology (B.unipotentRadical F.Carrier) :=
    e.toHomeomorph.secondCountableTopology
  rw [← he, mulEquivHaarChar_conj]
  let μ := standardRadicalHaar F.Carrier B
  let : μ.IsHaarMeasure := isHaarMeasure_standardRadicalHaar F.Carrier B
  let : μ.Regular := inferInstance
  apply HarmonicAnalysis.mulEquivHaarChar_eq_of_smul_map μ a
  have hscale := glBlockModulusHaar p F F.canonicalTopologicalData n B μ m
  rw [ha, hscale, smul_smul, mul_inv_cancel₀ (Units.ne_zero _), one_smul]

end Langlands.BaseChange
