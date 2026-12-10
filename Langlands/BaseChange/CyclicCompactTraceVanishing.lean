import Langlands.BaseChange.CenteredCyclicSteinbergProperties
import Langlands.BaseChange.CompactSlopeDeterminantCutoff
import Langlands.BaseChange.CyclicIwahoriTemperedProduct
import Langlands.BaseChange.CyclicSteinbergPartitionReordering
import Langlands.BaseChange.KappaCompactInducedTrace
import Langlands.BaseChange.KappaCompactInducedUnramified
import Langlands.BaseChange.KappaIwahoriCompactTrace
import Langlands.BaseChange.KappaUniformizerParameter
import Langlands.BaseChange.PseudoCoefficient
import Langlands.BaseChange.TwistedCharacter.CharacterTwistHead

/-! # The partition traces detect compact tempered Iwahori traces -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko BushnellKutzko.SplitTypeJacquet Classification GeneralLinear Geometric HarmonicAnalysis
  JacquetLanglands MeasureTheory Unramified ValuativeRel _root_.CategoryTheory
open CyclicCenteredSteinberg CyclicPrincipalSeriesRowFactorization
  CyclicSteinbergColumnTrace CyclicSteinbergRotationTrace
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality)

universe u v w

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData
set_option hygiene false in
local notation "S" => LocalFieldData.ofInstances F.Carrier

local notation "Iwahori" => fun n =>
  J0 F.Carrier (blkOf (BlockShape.singletons n))

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 650000 in
private theorem centeredProduct_unitarizable {N n r : ℕ} (h : N = r * n) (hn : 0 < n)
    (hr : 0 < r) (ζ : ℂˣ) (hζ : ‖(ζ : ℂ)‖ = 1) :
    IsUnitarizable (centeredSteinbergProduct.{u,v} F h hn hr ζ) := by
  have hN : 0 < N := h.symm ▸ Nat.mul_pos hr hn
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let B := rowShape h
  let St := steinberg.{u,v} F d
  let factors (j : Fin B.length) := St.twist ((T).determinantUnramifiedCharacter (d + 1) (ζ ^ j.val))
    ((T).isOpen_ker_determinantUnramifiedCharacter (d + 1) (ζ ^ j.val))
  obtain ⟨hI, hSq⟩ := steinberg_properties F d
  have hSt : IsUnitarizable St.representation :=
    glSquareIntegrableUnitarity p F T (d + 1) (Nat.succ_pos d) _ _ hI hSq
  have hU (j : Fin B.length) : IsUnitarizable (factors j).representation := by
    have hz : ‖((ζ ^ j.val : ℂˣ) : ℂ)‖ = 1 := by
      rw [Units.val_pow_eq_pow_val, norm_pow, hζ, one_pow]
    exact (isUnitarizable_twist_iff _
      ((T).norm_determinantUnramifiedCharacter (d + 1) _ hz) _).mpr hSt
  have e : (((T).normalizedProductInductionFunctor B).obj factors).representation.Equiv
      (inducedSteinberg.{u,v} F h ζ) :=
    ((T).normalizedProductInductionObjEquiv B factors).trans
      ((T).normalizedProductInducedEquiv B (fun _ => Representation.Equiv.refl _))
  exact (isUnitarizable_iff_of_equiv e).mp
    (glNormalizedProductInductionUnitarity.{u,v} p F T (m + 1) (Nat.succ_pos m) B factors hU)

private theorem trace_zero_of_equiv {n : ℕ} {V : Type v} {W : Type w}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {R : Representation ℂ (GeneralLinear n F.Carrier) V}
    {P : Representation ℂ (GeneralLinear n F.Carrier) W}
    (μ : Measure (GeneralLinear n F.Carrier)) [μ.IsHaarMeasure] {κ : F.Carrierˣ →* Circle}
    {hR : IsAdmissible R} {hP : IsAdmissible P} {A : Module.End ℂ V} {B : Module.End ℂ W}
    (hA : IsKappaIntertwiner κ R A) (hB : IsKappaIntertwiner κ P B) (e : R.Equiv P)
    (hi : P.IsIrreducible) {f : SchwartzBruhat (GeneralLinear n F.Carrier)}
    (hzero : twistedDistribution μ R hR A f = 0) :
    twistedDistribution μ P hP B f = 0 := by
  have hiR := (isIrreducible_iff_of_equiv e).mpr hi
  obtain ⟨x, hx⟩ := exists_twistedDistribution_eq_smul_of_equiv_characterTwist μ
    ((Circle.toUnits.comp κ).comp determinant) hR hiR hP e
    (hA.twistEquiv hiR) (hB.twistEquiv hi)
  rw [IsKappaIntertwiner.twistEquiv_toLinearMap,
    IsKappaIntertwiner.twistEquiv_toLinearMap] at hx
  rw [hx, LinearMap.smul_apply, hzero, smul_zero]

/-- On Iwahori tests at slope `a / b`, vanishing of the partition traces implies
vanishing of every irreducible tempered determinant-twisted trace. -/
def CyclicCompactTraceVanishingStatement [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] : Prop :=
  ∀ {m s r b : ℕ} (hN : b * (r * s) = m + 1) (hr : 0 < r) (hb : 0 < b)
    {π : 𝒪[F.Carrier]} (hπ : Irreducible π)
    (_hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier)
      (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ)))
    (_hord : FML.ord F.Carrier (π : F.Carrier) = 1)
    {q : ℕ} (_hq : IsResidueCardinality (F := F.Carrier) q)
    (κ : F.Carrierˣ →* Circle) (_hκ : Continuous κ)
    (_hker : ∀ z, κ z = 1 ↔ (r : ℤ) ∣ (T).ord (z : F.Carrier))
    (μF : Measure F.Carrier) [μF.IsAddHaarMeasure]
    (_hμF : μF.real (𝒪[F.Carrier] : Set F.Carrier) = 1)
    (μ : Measure (GeneralLinear (m + 1) F.Carrier)) [μ.IsHaarMeasure]
    (_hμ : μ (standardMaximalCompact F.Carrier (m + 1)) = 1)
    (a : ℤ) (_hab : Int.gcd (b : ℤ) a = 1) (c : F.Carrierˣ)
    (_hc : (T).ord (c : F.Carrier) = -a),
    let ζ := Circle.toUnits (κ (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ)))
    let P (β : s.Partition) := partitionSteinbergProduct.{u,v} F (partitionBlockShape β) hN hr hb ζ
    ∀ (hP : ∀ β, IsAdmissible (P β)) (B : ∀ _β, Module.End ℂ _),
      (∀ β, IsKappaIntertwiner κ (P β) (B β)) →
      ∀ f : SchwartzBruhat (GeneralLinear (m + 1) F.Carrier),
        f ∈ Hecke.TestFunction.biInvariant (Iwahori (m + 1)) (Iwahori (m + 1)) →
        (∀ β, twistedDistribution μ (P β) (hP β) (B β) (compactSlopeCutoff (m + 1) c b f) = 0) →
        ∀ (V : Type (max u v)) [AddCommGroup V] [Module ℂ V]
          (ρ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V) (hρ : IsAdmissible ρ),
          ρ.IsIrreducible → IsTemperedRep ρ →
          ∀ A : Module.End ℂ V, IsKappaIntertwiner κ ρ A →
            twistedDistribution μ ρ hρ A (compactSlopeCutoff (m + 1) c b f) = 0

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1700000 in
theorem cyclicCompactTraceVanishing [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] :
    CyclicCompactTraceVanishingStatement.{u,v} F := by
  classical
  intro m s r b hN hr hb π hπ hϖ hord q hq κ hκ hker μF _ hμF μ _ hμ a hab c hc ζ P
    hP B hB f hf hvan V _ _ ρ hρ hi ht A hA
  let ϖ := Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ)
  have hϖord : (T).ord (ϖ : F.Carrier) = 1 := by
    change FML.ord F.Carrier (ϖ : F.Carrier) = ((1 : ℤ) : WithTop ℤ) at hord
    rw [FML.ord_of_ne_zero F.Carrier ϖ.ne_zero, WithTop.coe_inj] at hord
    exact hord
  obtain ⟨hκζ, hζ, hoζ, hprim⟩ := kappaUniformizerParameter F ϖ hϖord r hr κ hker
  have hκ₀ (z : F.Carrierˣ) (hz : valuation F.Carrier (z : F.Carrier) = 1) : κ z = 1 := by
    have hzero : (T).ord (z : F.Carrier) = 0 := (ord_eq_zero_iff_valuation_eq_one z).mpr hz
    exact (hker z).mpr (hzero ▸ dvd_zero (r : ℤ))
  by_cases hfix : fixedVectors ρ (Iwahori (m + 1)) = ⊥
  · let t : ℤ := a * (r * s : ℕ)
    have ht' : (b : ℤ) * t = a * (m + 1 : ℤ) := by
      have hN' : (b : ℤ) * (r * s : ℕ) = m + 1 := by exact_mod_cast hN
      change (b : ℤ) * (a * (r * s : ℕ)) = _
      rw [mul_left_comm, hN']
    have hcut := @compactSlopeDeterminantCutoff F.Carrier _ (T).valuativeRel (T).topology
      (T).localField m a t b hb c hc ht' f
    refine (congrArg (twistedDistribution μ ρ hρ A) hcut).trans ?_
    have hI (k : Iwahori (m + 1)) : (S).ord (determinant k.val : F.Carrier) = 0 :=
      (ord_eq_zero_iff_valuation_eq_one _).mpr (IwahoriSliceTrace.valuation_det_of_mem_J0 k.property)
    have hκK (k : GeneralLinear (m + 1) F.Carrier)
        (hk : k ∈ standardMaximalCompact F.Carrier (m + 1)) : κ (determinant k) = 1 := by
      have hk' : k ∈ Kint F.Carrier m := by
        rw [mem_Kint_iff]
        simpa only [standardMaximalCompact, Langlands.GeneralLinearGroup.mem_integralSubgroup,
          Valuation.mem_integer_iff] using hk
      exact hκ₀ _ (CyclicRotationVanishing.valuation_det_of_mem_Kint hk')
    let : IsSimpleModule (_root_.MonoidAlgebra ℂ (GeneralLinear (m + 1) F.Carrier)) ρ.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hi
    exact kappaIwahoriCompactTraceVanishing F ρ hρ κ A hκ hA inferInstance hκK hfix μ hμ _
      (determinantOrderCutoff_mem_biInvariant t hI hI hf)
  · let R := SmoothRep.of ρ hρ.1
    have hstable : Nonempty (R.twist ((T).determinantUnramifiedCharacter (m + 1) ζ)
        ((T).isOpen_ker_determinantUnramifiedCharacter (m + 1) ζ) ≅ R) := by
      refine ⟨SmoothRep.mkIso ?_⟩
      change (twist ((T).determinantUnramifiedCharacter (m + 1) ζ) ρ).Equiv ρ
      rw [PadicField.TopologicalData.determinantUnramifiedCharacter, ← hκζ]
      exact hA.twistEquiv hi
    obtain ⟨C, d, hC, z, _, ⟨iso⟩⟩ := cyclicIwahoriTemperedProduct.{u,v} F m R ζ r hr hζ hoζ hi
      ((isTemperedRep_iff_isTempered T ρ).mp ht) hfix hstable
    let R₀ (i : Fin C.length) := centeredSteinbergProductObj.{u,v} F (hC i) (Nat.succ_pos (d i)) hr ζ
    let σ (i : Fin C.length) := (R₀ i).representation
    let σz (i : Fin C.length) := twist (determinantUnramified F.Carrier (C.size i) (z i)) (σ i)
    have hσ (i : Fin C.length) :
        (σ i).IsIrreducible ∧ IsAdmissible (σ i) ∧ ∃ D : Module.End ℂ _, IsKappaIntertwiner κ (σ i) D :=
      centeredCyclicSteinbergProperties.{u,v} F (hC i) (Nat.succ_pos (d i)) hr hπ hϖ hord hq
        κ hκ₀ hprim μF hμF
    choose hiσ hAdm D hD using hσ
    have hiσz (i : Fin C.length) : (σz i).IsIrreducible := (isIrreducible_twist_iff _ _).mpr (hiσ i)
    have hAdmz (i : Fin C.length) : IsAdmissible (σz i) :=
      (isAdmissible_twist_iff _ _ (isOpen_ker_determinantUnramified F.Carrier _ _)).mpr (hAdm i)
    have hDz (i : Fin C.length) : IsKappaIntertwiner κ (σz i) (D i) := by
      refine ⟨(hD i).1, fun g => ?_⟩
      let χ := determinantUnramified F.Carrier (C.size i) (z i)
      change ((χ g : ℂ) • σ i g) ∘ₗ D i = (κ (determinant g) : ℂ) • (D i ∘ₗ ((χ g : ℂ) • σ i g))
      rw [LinearMap.smul_comp, LinearMap.comp_smul, (hD i).2, smul_comm]
    let Qz := (S).normalizedProductInduced C σz
    have hQz : IsAdmissible Qz := isAdmissible_normalizedProductInduced C σz hAdmz
    let Dz := inducedKappaIntertwiner C κ hκ σz D hDz
    have hDz' : IsKappaIntertwiner κ Qz Dz :=
      ⟨inducedKappaIntertwiner_ne_zero C κ hκ σz hAdmz D hDz,
        inducedKappaIntertwiner_comp C κ hκ σz D hDz⟩
    let Rz (i : Fin C.length) := (R₀ i).twist ((T).determinantUnramifiedCharacter (C.size i) (z i))
      ((T).isOpen_ker_determinantUnramifiedCharacter (C.size i) (z i))
    obtain ⟨ez⟩ := nonempty_equiv_toLocalFieldData_normalizedProductInduced T C
      (fun i => (Rz i).representation)
    have e : ρ.Equiv Qz := (SmoothRep.equivOfIso iso).trans
      (((T).normalizedProductInductionObjEquiv C Rz).trans (ez.trans
        ((S).normalizedProductInducedEquiv C (fun _ => Representation.Equiv.refl _))))
    apply trace_zero_of_equiv F μ hDz' hA e.symm hi
    change twistedDistribution μ Qz hQz Dz (compactSlopeCutoff (m + 1) c b f) = 0
    by_cases hdiv : ∀ i, r * b ∣ C.size i
    · obtain ⟨β, ⟨eβ⟩⟩ := cyclicSteinbergPartitionReordering.{u,v} F hN hr hb C d hC hdiv ζ hζ
      choose k hk using hdiv
      let l (i : Fin C.length) : ℤ := a * (r : ℤ) * (k i : ℤ)
      have hl (i : Fin C.length) : (b : ℤ) * l i = a * (C.size i : ℤ) := by
        rw [hk i]
        push_cast
        dsimp [l]
        ring
      have htw := @kappaCompactInducedUnramifiedTrace F.Carrier _ (m + 1)
        (T).valuativeRel (T).topology (T).localField C _ _ _ σ hAdm κ hκ D hD
        a b c hb hc z l hl μ _ hμ f
      refine htw.trans ?_
      let Q := (S).normalizedProductInduced C σ
      have hQ : IsAdmissible Q := isAdmissible_normalizedProductInduced C σ hAdm
      have hDQ : IsKappaIntertwiner κ Q (inducedKappaIntertwiner C κ hκ σ D hD) :=
        ⟨inducedKappaIntertwiner_ne_zero C κ hκ σ hAdm D hD, inducedKappaIntertwiner_comp C κ hκ σ D hD⟩
      have huσ (i : Fin C.length) : IsUnitarizable (σ i) :=
        centeredProduct_unitarizable F (hC i) (Nat.succ_pos (d i)) hr ζ hζ
      have hiC := (bernsteinUnitaryProductIrreducibility.{u,v} F T (m + 1) C R₀
        (fun i => ⟨hiσ i, huσ i⟩)).1
      obtain ⟨e₀⟩ := nonempty_equiv_toLocalFieldData_normalizedProductInduced T C σ
      have hiQ : Q.IsIrreducible := (isIrreducible_iff_of_equiv
        (((T).normalizedProductInductionObjEquiv C R₀).trans e₀)).mp hiC
      have eQ : Q.Equiv (P β) := e₀.symm.trans eβ
      have hz := trace_zero_of_equiv F μ (hR := hP β) (hP := hQ) (hB β) hDQ eQ.symm hiQ (hvan β)
      exact (congrArg (fun x : ℂ => (∏ i, (↑(z i ^ l i) : ℂ)) * x) hz).trans (mul_zero _)
    · push Not at hdiv
      have hchar : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
      exact @kappaCompactInducedTraceVanishing F.Carrier _ (T).valuativeRel (T).topology
        (T).localField (m + 1) C _ _ _ σz hAdmz κ hκ D hDz hchar hiσz
        r hr hker a b c hab hc hdiv μ _ hμ f

end Langlands.BaseChange
