import Langlands.Covering.CentralCoverIntertwiningConjugateTargetPresentation
import Langlands.Covering.CentralCoverTorusInducingConjugation
import Langlands.Covering.CentralCoverTorusIntertwiningSingularities
import Langlands.Covering.CentralCoverTorusRightTranslation
import Langlands.Covering.KazhdanPatterson.KPCoverBorelContinuationTransport
import Langlands.Covering.KazhdanPatterson.KPCoverBorelSmoothSections
import Langlands.Covering.KazhdanPatterson.KPCoverBorelWeylRepresentative
import Langlands.Covering.KazhdanPatterson.KPSplitTorusLeviBorelConjugacy
import Langlands.Global.AdelicEisensteinFamilyCompactChange
import Langlands.GroupScheme.Rational.SplitTorusLeviProjection

/-!
# Continuation from the standard Borel to every target

For a fixed standard Borel source, rational conjugation to the standard Borel
and replacement of a Weyl representative by its permutation transport
continuation to all target presentations on the original domain.
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.Analysis.Meromorphic Langlands.Covering.CentralCover
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.GeneralLinear Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option hygiene false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 2048

namespace Langlands.KazhdanPatterson

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

local notation "G" => kpLinearScheme K r
local notation "fam" => family K r
local notation "B" => kpBorelIndex K r
local notation "P" => StandardParabolicFamily.P fam B
local notation "pB" => StandardParabolicFamily.p fam B
local notation "lB" => StandardParabolicFamily.l fam B
local notation "UB" => StandardParabolicFamily.U fam B
local notation "iUB" => StandardParabolicFamily.iU fam B
local notation "rB" => StandardParabolicFamily.rootPresentation fam B
local notation "hA" => kpBorelSplitComponent_isSplitTorus (K := K) (r := r)
local notation "hT" => kpBorelDiagonal_isSplitTorus (K := K) (r := r)
local notation "prB" => kpBorelLeviProjection K r

private local instance : LocallyOfFiniteType (G).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

private local instance : IsAffine (UB).X.left :=
  isAffine_left_of_isClosedSubgroup K (iUB ≫ pB) (by unfold IsClosedSubgroup; infer_instance)

private local instance
    (I : StandardIndex K G (fam).i (fam).ν) :
    Mono (CommGroupScheme.groupHom ((fam).f I)).hom.hom.left :=
  ((fam).rootPresentation I).mono_groupHom_f

private local instance : Fintype (relativeWeylGroup (fam).i) :=
  let := (fam).connectedReductive.finite_relativeWeylGroup (fam).i (fam).maximalSplit
  Fintype.ofFinite _

variable {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints K G} {σ : rationalSubgroup K G →* E}
  {C : Subgroup (AdelicGroupPoints K G)} (hC : IsIwasawaCompact pB C)
  (jB : parabolicUnipotentImage K pB iUB →* E)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  {hsmooth : SmoothOfRelativeDimension d (G).X.hom}
  (hcalc : AdelicDifferentialCommutator K G hsmooth)

local notation "ΓB" => parabolicCoverSubgroup σ iUB lB jB
local notation "permOp" => fun w =>
  intertwiningOperator hC hC π σ iUB lB iUB jB
    (kpBorelLeviWeylMap K r w) prB (permPoint (CommRingCat.of K) w)

/-- Continuation at every standard Borel permutation gives continuation to
arbitrary target presentations, for the same source, compact and domain. -/
def KPStandardBorelAllTargetsContinuationStatement : Prop :=
  IsFiniteCentralCovering π → IsRationalLift π σ → IsUnipotentLift π σ _ jB →
  ∀ (H : Subgroup E) (χ : H →* ℂˣ), IsCoverTorusInducingCharacter π pB lB σ H χ →
    ∀ D : Set (ComplexCharacterParameter K P),
      (∀ (w : Equiv.Perm (Fin r)) (H₁ : Subgroup E) (χ₁ : H₁ →* ℂˣ),
        IsCoverTorusInducingCharacter π pB lB σ H₁ χ₁ →
        (∀ (t : H) (t₁ : H₁),
          (t₁ : E) = MulAut.conj (σ (rationalInnerPoint K G (permPoint (CommRingCat.of K) w))) t →
          χ₁ t₁ = χ t) →
        ∀ φ ∈ coverCompactFiniteTorusSections hsmooth hcalc rho π ΓB hC H χ,
          ∃ M₁ : ComplexCharacterParameter K P → E → ℂ,
            IsCoverMeromorphicContinuationOn ((rB).IsRegularParameter hA hT)
                (permOp w φ) M₁ D ∧
              ∀ lam ∈ D, M₁ lam ∈ coverSmoothTorusSections hsmooth hcalc rho π ΓB hC H₁ χ₁) →
      CoverTorusIntertwiningContinuationOn iUB lB rB hA hT π σ hC rho hsmooth hcalc H χ
        (coverCompactFiniteTorusSections hsmooth hcalc rho π ΓB hC H χ) D

theorem kpStandardBorelAllTargetsContinuation :
    KPStandardBorelAllTargetsContinuationStatement (π := π) (σ := σ) hC jB rho hcalc := by
  classical
  intro hπ hσ hjB H χ hχ D hStd Q M' V A' _ _ _ q _ iV l' _ a' r' _ _ _
    hA' hT' pr w c hV hmul hpr hw jV hjV hQ H' χ' hχ' x hH hχrel
  obtain ⟨s, eQ, k, hq, hl, hr⟩ :=
    exists_kpBorelConjugate_of_isSplitTorus K r q iV l' r'.isCompatible.parabolic
      hV r'.isCompatible.levi hχ'.1
  have hLevi : k.hom ≫ (l' ≫ q) ≫ ((G).innerIso s).hom = lB ≫ pB := by
    simpa only [Category.assoc, hq] using
      congrArg (fun f => f ≫ q ≫ ((G).innerIso s).hom) hl
  have hGeom := (fam).isUnipotentRadical B
  have hProj := splitTorusLeviProjectionComparison l' lB iUB pr prB eQ.hom k.hom
    hGeom.1.isUnipotent ((fam).isIso_subgroupMultiplication_levi_radical B) hχ'.1
    hpr (levi_comp_kpBorelLeviProjection K r) hl.symm
  let b := σ (rationalInnerPoint K G s)
  let α := MulAut.conj b
  let H₁ := H'.map α.toMonoidHom
  let χ₁ := χ'.comp (α.subgroupMap H').symm.toMonoidHom
  have hχ₁ : IsCoverTorusInducingCharacter π pB lB σ H₁ χ₁ := hχ'.conjugate s k hLevi hσ
  have hΓ := coverParabolicSubgroupConjugation (π := π) (σ := σ) jV jB s k hr hLevi
    hV.1.isUnipotent (show LocallyOfFiniteType V.X.hom from have := hV.1.smooth; inferInstance)
    hπ hσ hjV hjB
  have hRadical : jB.range ≤ ΓB := by
    unfold parabolicCoverSubgroup
    exact le_sup_left
  have hOps (φ : E → ℂ) (hφ : IsLeftInvariantUnder ΓB φ) :=
    coverIntertwiningConjugateTargetPresentation (jU := jB) (π := π) (σ := σ)
      lB l' lB c pr prB s w eQ.hom k hq hl.symm hProj hr hw hGeom hV.1.isUnipotent hπ hσ hjB
      jV jB hjV hjB hC hQ hC φ (fun n => hφ (jB n) (hRadical ⟨n, rfl⟩))
  let c₁ := k.hom ≫ c
  have hw₁ : IsWeylConjugation pB lB pB lB (s * w) c₁ :=
    (hOps 0 (by intro _ _ _; rfl)).1
  obtain ⟨p, hp, hop⟩ := kpCoverBorelWeylRepresentative hC jB hσ hjB hw₁ hχ
  have hχp (t : H) (t₁ : H₁)
      (ht₁ : (t₁ : E) = MulAut.conj
        (σ (rationalInnerPoint K G (permPoint (CommRingCat.of K) p))) t) :
      χ₁ t₁ = χ t := by
    let t' := (α.subgroupMap H').symm t₁
    change χ' t' = χ t
    apply hχrel t t'
    have ht : α (t' : E) = (t₁ : E) := congrArg Subtype.val ((α.subgroupMap H').apply_symm_apply t₁)
    have hbx : σ (rationalInnerPoint K G (s * w)) = b * x := by rw [rationalInnerPoint_mul, map_mul]
    apply α.injective
    rw [ht, ht₁, ← hp t, hbx]
    simp only [α, MulAut.conj_apply]
    group
  have hWeight (t' : H') :
      hC.heightPower (halfModulusParameter K P) (π (α t')) =
        hQ.heightPower (halfModulusParameter K Q) (π t') := by
    obtain ⟨a, ha⟩ := hχ'.le_parabolicRange t'.property
    let aB := map K Q P eQ.inv a
    have hBa : map K P Q eQ.hom aB = a := by
      rw [← map_comp_apply_of_hom, eQ.inv_hom_id]
      rfl
    have hb : π b = innerAdelicPoint K G s := hσ _
    have haB : map K P G pB aB = π (α t') := by
      rw [← hq, ← Category.assoc, map_comp_apply_of_hom, map_comp_apply_of_hom, hBa]
      change (G).affinePointsTarget ((G).innerIso s).hom _ (map K Q G q a) = π (α t')
      rw [affinePointsTarget_innerIso_hom, show map K Q G q a = π t' from ha]
      simp only [α, MulAut.conj_apply, π.map_mul, π.map_inv, hb]
    rw [← haB, ← show map K Q G q a = π t' from ha]
    calc
      _ = parameterPower K P (halfModulusParameter K P) aB := by
        rw [IsIwasawaCompact.heightPower, hC.height_map, parameterPower]
      _ = parameterPower K Q (halfModulusParameter K Q) (map K P Q eQ.hom aB) := by
        rw [← halfModulusParameter_restrict_iso eQ, parameterPower_parameterRestrict]
      _ = _ := by rw [hBa, IsIwasawaCompact.heightPower, hQ.height_map, parameterPower]
  let ℓ : ComplexCharacterParameter K P →ₗ[ℂ] ℂ :=
    (Langlands.Global.complexParameterPairingAt (hC.height (π b))).comp
      (weylParameter lB c₁ prB)
  let S := coverCompactFiniteTorusSections hsmooth hcalc rho π ΓB hC H χ
  have hEach (φ : E → ℂ) (hφ : φ ∈ S) :
      ∃ M : ComplexCharacterParameter K P → E → ℂ,
        IsCoverMeromorphicContinuationOn ((rB).IsRegularParameter hA hT)
          (intertwiningOperator hC hQ π σ iUB lB iV jV c pr w φ) M D ∧
        ∀ lam ∈ D, M lam ∈ coverSmoothTorusSections hsmooth hcalc rho π
          (parabolicCoverSubgroup σ iV l' jV) hQ H' χ' := by
    obtain ⟨M₁, ⟨hmer, R, hR⟩, hSmooth⟩ := hStd p H₁ χ₁ hχ₁ hχp φ hφ
    refine ⟨fun lam e => M₁ lam (b * e) * Complex.exp (ℓ lam),
      ⟨fun e => ?_, R, fun lam hlam => ?_⟩, fun lam hlam => ?_⟩
    · exact (hmer (b * e)).mul_exp ℓ
    · funext e
      change M₁ lam (b * e) * Complex.exp (ℓ lam) = _
      have hEval : M₁ lam =
          intertwiningOperator hC hC π σ iUB lB iUB jB c₁ prB (s * w) φ lam :=
        (hR lam hlam).trans (congrFun (hop φ hφ.1.1.1).symm lam)
      rw [hEval, (hOps φ hφ.1.1.1).2 lam e, mul_right_comm]
      have hfactor :
          hC.heightPower (-weylParameter lB c₁ prB lam) (π b) = Complex.exp (-(ℓ lam)) := by
        change Complex.exp (complexParameterPairing K P (-weylParameter lB c₁ prB lam)
          (hC.height (π b))) =
            Complex.exp (-(complexParameterPairing K P (weylParameter lB c₁ prB lam) (hC.height (π b))))
        rw [map_neg, LinearMap.neg_apply]
      rw [hfactor, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    · have hTranslated : (fun e => M₁ lam (b * e)) ∈
          coverSmoothTorusSections hsmooth hcalc rho π
            (parabolicCoverSubgroup σ iV l' jV) hQ H' χ' := by
        refine coverSmoothTorusLeftTranslation hsmooth hcalc hC hQ b χ₁ χ' ?_ ?_ _
          (hSmooth lam hlam)
        · intro z hz
          rw [hΓ]
          exact ⟨z, hz, rfl⟩
        · intro t'
          let t := (α.subgroupMap H') t'
          refine ⟨t, rfl, ?_⟩
          change (χ' t' : ℂ) * _ =
            (χ₁ t : ℂ) * hC.heightPower (halfModulusParameter K P) (π (α t'))
          have ht : χ₁ t = χ' t' := congrArg χ' ((α.subgroupMap H').symm_apply_apply t')
          rw [ht, hWeight t']
      have hScaled := coverSmoothTorusRightTranslation hcalc hQ hQ (fam).connectedReductive hπ
        (parabolicCoverSubgroup σ iV l' jV) H' χ' hχ'.le_parabolicRange _ hTranslated 1
        (Complex.exp (ℓ lam))
      convert hScaled using 1
      funext e
      rw [mul_one, mul_comm]
  let M (φ : E → ℂ) := if hφ : φ ∈ S then (hEach φ hφ).choose else 0
  refine ⟨M, fun φ hφ => ?_⟩
  have hM : M φ = (hEach φ hφ).choose := dite_eq_left hφ
  rw [hM]
  exact (hEach φ hφ).choose_spec

end Langlands.KazhdanPatterson
