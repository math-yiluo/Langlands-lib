import Langlands.Global.AdelicNestedNormalizedPairing
import Langlands.Global.AdelicIntrinsicParabolicExponentRestriction
import Langlands.Global.AdelicTopEisensteinContinuation
import Langlands.Global.AdelicWeakConstantTermComponentExtraction
import Langlands.Automorphic.GroupSchemeHarishChandraParabolicReduction
import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof

/-! # Automorphy of normalized translated Levi slices -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints AdelicSubgroupPoints Automorphic.GroupSchemeFunctions PositiveRealTorus

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (Q : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)}

local notation "M" => fam.M Q
local notation "j" => (fam.l Q ≫ fam.p Q)
local notation "inc" => map F M G j
local notation "low" => fam.intrinsicStandardFamily Q
local notation "KM" => K.comap (inc).toMonoidHom
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "KinfM" => (KM).comap (ofInfinite F M).toMonoidHom
local notation "A" => AdelicGroupPoints F G
local notation "B" => AdelicGroupPoints F M

local instance : IsAffineHom (fam.M Q).X.hom := (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
local instance : IsAffine (fam.M Q).X.left := fam.affineM Q
local instance : LocallyOfFiniteType (fam.M Q).X.hom := fam.finiteTypeM Q

variable {d N : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (rho : MatrixRepresentation G (Fin N))

local notation "rhoM" => rho.restrict j
local notation "hsM" => fam.leviSmooth Q
local notation "hcM" => adelicDifferentialCommutator_of_smooth F M hsM
local notation "AutM[" Γ "]" => IsAutomorphicFunctionOn F M hsM hcM Γ KinfM rhoM
local notation "AutG[" Γ "]" => IsAutomorphicFunctionOn F G hsmooth
  (adelicDifferentialCommutator_of_smooth F G hsmooth) Γ Kinf rho
local notation "radQ" => parabolicUnipotentImage F (fam.p Q) (fam.iU Q)

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem translatedConjugation_ofInfinite (t : A) (a : InfiniteAdelicGroupPoints F G) :
    t⁻¹ * ofInfinite F G a * t = ofInfinite F G ((infinite F G t)⁻¹ * a * infinite F G t) := by
  apply (split F G).injective
  apply Prod.ext
  · simp only [split_apply, map_mul, map_inv, infinite_ofInfinite, finite_ofInfinite]
    rfl
  · simp only [split_apply, map_mul, map_inv, infinite_ofInfinite, finite_ofInfinite,
      Prod.snd_mul, Prod.snd_inv, mul_one, inv_mul_cancel, inv_one]

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem translatedConjugation_ofFinite (t : A) (b : FiniteAdelicGroupPoints F G) :
    t⁻¹ * ofFinite F G b * t = ofFinite F G ((finite F G t)⁻¹ * b * finite F G t) := by
  apply (split F G).injective
  apply Prod.ext
  · simp only [split_apply, map_mul, map_inv, infinite_ofFinite, finite_ofFinite,
      Prod.fst_mul, Prod.fst_inv, mul_one, inv_mul_cancel, inv_one]
  · simp only [split_apply, map_mul, map_inv, infinite_ofFinite, finite_ofFinite]
    rfl

set_option maxHeartbeats 3800000 in
private theorem translatedLeviRestriction_automorphic (t : A)
    (ht : ∀ b ∈ KinfM, t⁻¹ * inc (ofInfinite F M b) * t ∈ K)
    {Γ : Subgroup B} {Γ' : Subgroup A} (hΓ : Γ ≤ Γ'.comap (inc).toMonoidHom) (hu : radQ ≤ Γ')
    {f : A → ℂ} (hf : AutG[Γ'] f) :
    AutM[Γ] (translatedLeviRestriction (q := fam.p Q) (fam.l Q) t f) := by
  obtain ⟨hInv, ⟨hContinuous, hPlot, D, hDo, hD⟩, hCompact, hCenter, hGrowth⟩ := hf
  let tf := finite F G t
  let ti := infinite F G t
  let jf := (fam.M Q).affinePointsTarget j (CommAlgCat.of F (FiniteAdeleRing (𝓞 F) F))
  let ji := (fam.M Q).affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F))
  let T := translatedLeviRestriction (q := fam.p Q) (fam.l Q) t
  let fₘ := T f
  let fv (b : FiniteAdelicGroupPoints F M) : InfinitePlotSmoothFunctions F G :=
    ⟨functionInfiniteSlice F G f (jf b * tf), hPlot (jf b * tf)⟩
  let g (b : FiniteAdelicGroupPoints F M) :=
    infiniteLeviRestriction (q := fam.p Q) (fam.l Q) ti (fv b)
  have hSlice (b : FiniteAdelicGroupPoints F M) : functionInfiniteSlice F M fₘ b = (g b).val := by
    funext a
    change f (inc (pair F M a b) * t) = f (pair F G (ji a * ti) (jf b * tf))
    rw [map_pair, ← pair_mul, pair_projections]
  refine ⟨?_, ⟨hContinuous.comp ((inc).continuous.mul continuous_const),
    fun b => (hSlice b).symm ▸ (g b).property, ?_⟩, ?_, ?_, moderateGrowth_leviPullback j hGrowth t⟩
  · intro r hr m
    change f (inc (r * m) * t) = f (inc m * t)
    rw [map_mul, mul_assoc]
    exact hInv _ (hΓ hr) _
  · let c := (MulAut.conj tf⁻¹).toMonoidHom.comp jf
    have hc : Continuous c := (IsTopologicalGroup.continuous_conj tf⁻¹).comp
      ((fam.M Q).continuous_affinePointsTarget _ j)
    refine ⟨D.comap c, hDo.preimage hc, fun u hu m => ?_⟩
    have hu' : c u ∈ D := hu
    have he : t * ofFinite F G (c u) = inc (ofFinite F M u) * t := by
      have heq : t⁻¹ * inc (ofFinite F M u) * t = ofFinite F G (c u) := by
        rw [map_finite_inclusion, translatedConjugation_ofFinite]
        change ofFinite F G (tf⁻¹ * jf u * tf) = ofFinite F G (tf⁻¹ * jf u * (tf⁻¹)⁻¹)
        rw [inv_inv]
      rw [← heq, ← mul_assoc, mul_inv_cancel_left]
    change f (inc (m * ofFinite F M u) * t) = f (inc m * t)
    rw [map_mul, mul_assoc, ← he, ← mul_assoc]
    exact hD _ hu' _
  · let W : Submodule ℂ (A → ℂ) := Submodule.span ℂ
      (Set.range fun a : Kinf => fun x => f (x * ofInfinite F G a.val))
    let : FiniteDimensional ℂ W := hCompact
    apply Submodule.finiteDimensional_of_le (S₂ := W.map T)
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    let u := ti⁻¹ * ji a.val * ti
    have hu : t⁻¹ * inc (ofInfinite F M a.val) * t = ofInfinite F G u := by
      rw [map_ofInfinite, translatedConjugation_ofInfinite]
    let aG : Kinf := ⟨u, by
      change ofInfinite F G u ∈ K
      rw [← hu]
      exact ht a.val a.property⟩
    refine ⟨fun x => f (x * ofInfinite F G aG.val), Submodule.subset_span ⟨aG, rfl⟩, ?_⟩
    funext m
    change f ((inc m * t) * ofInfinite F G u) = f (inc (m * ofInfinite F M a.val) * t)
    rw [← hu, map_mul]
    apply congrArg f
    group
  · obtain ⟨J, hJ, hKill⟩ := hCenter
    let hcG := adelicDifferentialCommutator_of_smooth F G hsmooth
    obtain ⟨p, hp, hAction⟩ := parabolicLeviCenterRestriction F G (fam.P Q) (fam.M Q) (fam.U Q)
      (fam.p Q) (fam.iU Q) (fam.l Q) fam.connectedReductive (fam.isCompatible Q).parabolic
      (fam.isUnipotentRadical Q) (fam.isCompatible Q).levi
      ((fam.isCompatible Q).levi.isIso_subgroupMultiplication_of_radical (fam.isUnipotentRadical Q))
      hsmooth hsM hcG hcM ti
    obtain ⟨Jₘ, hJₘ, hAnn⟩ := exists_cofinite_center_ideal_of_leviRestriction (fam.l Q) (fam.iU Q)
      hcG hcM ti p hp hAction J hJ
    refine ⟨Jₘ, hJₘ, fun z hz b h => ?_⟩
    have he : (⟨functionInfiniteSlice F M fₘ b, h⟩ : InfinitePlotSmoothFunctions F M) = g b :=
      Subtype.ext (hSlice b)
    rw [he]
    exact hAnn (fv b) (functionInfiniteSlice_unipotent_mul (fam.iU Q)
      (fun v hv x => hInv v (hu hv) x) (jf b * tf))
      (fun v hv => hKill v hv (jf b * tf) _) z hz

set_option maxHeartbeats 3500000 in
private theorem normalizedRelativeLeviSlice_automorphic
    (hKM : IsIwasawaCompact ((low).p (low).bot) KM) (hMax : IsMaximalCompactSubgroup F M KM)
    (hρ : IsClosedSubgroup rho)
    {Γ : Subgroup B} {Γ' : Subgroup A} (hΓ : Γ ≤ Γ'.comap (inc).toMonoidHom)
    (hu : radQ ≤ Γ') (hnorm : Γ ≤ normOneSubgroup F M)
    {f : A → ℂ} (hf : AutG[Γ'] f)
    (x : fam.relativeSimpleRoots Q → ℝ) (k : K) :
    AutM[Γ] (fam.normalizedRelativeLeviSlice x k f) := by
  let a := fam.relativeSplitAdelicPoint Q x
  let b := fam.relativeParabolicSplitPoint Q ((fam.relativeSplitCoordinatesEquiv Q).symm x)
  let t := a * k.val
  have hcomm (m : B) : Commute a (inc m) := by
    unfold a relativeSplitAdelicPoint
    exact (positivePointMap_commute F M (fam.A Q) (fam.a Q)
      (fam.isCompatible Q).splitComponent.1.2 ((fam.relativeSplitCoordinatesEquiv Q).symm x).val m).map inc
  have ht : ∀ u ∈ KinfM, t⁻¹ * inc (ofInfinite F M u) * t ∈ K := by
    intro u hu
    let m := inc (ofInfinite F M u)
    change m ∈ K at hu
    have he : t⁻¹ * m * t = k.val⁻¹ * m * k.val := by
      calc
        _ = k.val⁻¹ * (a⁻¹ * m * a) * k.val := by dsimp only [t]; group
        _ = _ := by rw [mul_assoc a⁻¹, (hcomm (ofInfinite F M u)).symm.eq, inv_mul_cancel_left]
    rw [he]
    exact K.mul_mem (K.mul_mem (K.inv_mem k.property) hu) k.property
  have hSlice := fam.translatedLeviRestriction_automorphic Q hsmooth rho t ht hΓ hu hf
  let J := (low).top
  let pₘ := (low).p J
  let : IsClosedImmersion pₘ.hom.hom.left := (low).isClosedImmersion_p J
  let : IsIso pₘ := (low).isIso_topParabolic
  let hT := (low).isIwasawaCompact_index hKM J
  let lam := parameterRestrict (pₘ ≫ fam.l Q) (-halfModulusParameter F (fam.P Q))
  have hρM : IsClosedSubgroup rhoM :=
    ((fam.isCompatible Q).levi.isClosedSubgroup.comp (fam.isCompatible Q).parabolic.isClosedSubgroup).comp hρ
  let fₘ := translatedLeviRestriction (q := fam.p Q) (fam.l Q) t f
  have hTw : AutM[Γ] (hT.parameterTwist fₘ lam) := by
    obtain ⟨hinv, hsm, hfin, hcen, hgr⟩ := hSlice
    refine ⟨?_, hT.isAdelicSmoothFunction_parameterTwist hMax hsM hsm lam,
      hT.isInfiniteSubgroupFiniteFunction_parameterTwist hfin lam,
      hT.isCenterFiniteFunction_parameterTwist_of_isIso hsM hcM hMax hsm hcen lam,
      hT.hasModerateGrowthFunction_parameterTwist rhoM hρM hgr lam⟩
    intro m hm y
    have hpow : hT.heightPower lam m = 1 := by
      rw [hT.heightPower_eq_parameterPower_of_isIso, parameterPower,
        (characterLog_eq_zero_iff F M m).mpr (hnorm hm), map_zero, Complex.exp_zero]
    change fₘ (m * y) * hT.heightPower lam (m * y) = fₘ y * hT.heightPower lam y
    rw [show fₘ (m * y) = fₘ y from hinv _ hm y, hT.heightPower_mul_of_isIso, hpow, one_mul]
  let z := (fam.halfModulus Q b)⁻¹
  have he : fam.normalizedRelativeLeviSlice x k f = z • hT.parameterTwist fₘ lam := by
    funext m
    have hp : parameterRestrict (inv pₘ) lam =
        parameterRestrict (fam.l Q) (-halfModulusParameter F (fam.P Q)) := by
      dsimp only [lam]
      rw [← LinearMap.comp_apply, ← parameterRestrict_comp, ← Category.assoc,
        IsIso.inv_hom_id, Category.id_comp]
    change (fam.halfModulus Q (b * map F M (fam.P Q) (fam.l Q) m))⁻¹ * f (a * inc m * k.val) =
      z * (f (inc m * t) * hT.heightPower lam m)
    rw [hT.heightPower_eq_parameterPower_of_isIso, hp, parameterPower_parameterRestrict,
      parameterPower_neg, (hcomm m).eq, mul_assoc]
    unfold halfModulus
    rw [InducedInnerProductIntegrable.parameterPower_mul, mul_inv_rev]
    dsimp only [z, t, halfModulus]
    ring
  rw [he]
  exact (automorphicFunctionsOn _ _ _ _ _).smul_mem z hTw

/-- The translated Levi slices normalized by the inverse outer half-modulus are automorphic
for the inherited compact and the restricted matrix representation. -/
def NormalizedLeviSliceAutomorphyStatement : Prop :=
  IsIwasawaCompact ((low).p (low).bot) KM → IsMaximalCompactSubgroup F M KM → IsClosedSubgroup rho →
  ∀ (f : A → ℂ), fam.IsAutomorphicOn hsmooth Kinf rho Q f →
    ∀ (x : fam.relativeSimpleRoots Q → ℝ) (k : K),
      AutM[AdelicGroupPoints.rationalSubgroup F M] (fam.normalizedRelativeLeviSlice x k f)

theorem normalizedLeviSliceAutomorphy :
    fam.NormalizedLeviSliceAutomorphyStatement Q hsmooth rho (K := K) := by
  intro hKM hMax hρ f hf x k
  refine fam.normalizedRelativeLeviSlice_automorphic Q hsmooth rho hKM hMax hρ ?_ le_sup_left ?_ hf x k
  · rintro _ ⟨r, rfl⟩
    exact Subgroup.mem_sup_right ⟨r, rfl⟩
  · rintro _ ⟨r, rfl⟩
    exact (characterLog_eq_zero_iff F M _).mp (characterLog_rational F M r)

section InnerParabolic

variable {I : StandardIndex F G fam.i fam.ν} (hIQ : I ≤ Q)

local notation "L" => fam.intrinsicStandardIndex Q I hIQ
local notation "Γ" => parabolicQuotientSubgroup F ((low).p L) ((low).iU L) ((low).l L)
local notation "Γ'" => parabolicQuotientSubgroup F (fam.p I) (fam.iU I) (fam.l I)

private theorem intrinsicParabolicQuotientSubgroup_le :
    Γ ≤ (Γ').comap (inc).toMonoidHom := by
  apply sup_le
  · intro a ha
    apply Subgroup.mem_sup_left
    change a ∈ adelicPoints F M (SubgroupFunctor.range ((low).iU L ≫ (low).p L)) at ha
    change inc a ∈ adelicPoints F G (SubgroupFunctor.range (fam.iU I ≫ fam.p I))
    rw [(low).range_radical_eq_standardUnipotent] at ha
    change a ∈ adelicPoints F M (standardUnipotent (fam.torus Q) fam.ν I.val) at ha
    rw [((fam.intrinsicStandardRootData Q).2.2.2 I.val hIQ).2.2] at ha
    rw [fam.range_radical_eq_standardUnipotent]
    exact ha
  · rintro _ ⟨r, rfl⟩
    apply Subgroup.mem_sup_right
    let e := (fam.intrinsicNestedLeviIso Q I hIQ).hom
    let r' := ((low).M L).affinePointsTarget e (CommAlgCat.of F F) r
    refine ⟨r', ?_⟩
    change map F (fam.M I) G (fam.l I ≫ fam.p I) (rational F (fam.M I) r') =
      inc (map F ((low).M L) M ((low).l L ≫ (low).p L) (rational F ((low).M L) r))
    rw [← map_rational_eq_rational, ← map_comp_apply_of_hom, ← map_comp_apply_of_hom,
      fam.intrinsicNestedLeviIso_hom_comp Q I hIQ]

private theorem intrinsicParabolicQuotientSubgroup_le_normOne :
    Γ ≤ normOneSubgroup F M := by
  apply sup_le
  · rintro _ ⟨u, rfl⟩
    apply (characterLog_eq_zero_iff F M _).mp
    change characterLog F M (map F ((low).U L) M ((low).iU L ≫ (low).p L) u) = 0
    rw [characterLog_map, characterLog_eq_zero_of_isUnipotent ((low).isUnipotentRadical L).1.isUnipotent, map_zero]
  · rintro _ ⟨r, rfl⟩
    apply (characterLog_eq_zero_iff F M _).mp
    change characterLog F M (map F ((low).M L) M ((low).l L ≫ (low).p L)
      (rational F ((low).M L) r)) = 0
    rw [map_rational_eq_rational, characterLog_rational]

/-- Normalized restriction of inducing data on the inner parabolic to the outer Levi
preserves automorphy on the intrinsic parabolic quotient and split equivariance. -/
def NormalizedNestedLeviSliceInductionDataStatement : Prop :=
  IsIwasawaCompact ((low).p (low).bot) KM → IsMaximalCompactSubgroup F M KM → IsClosedSubgroup rho →
  ∀ (f : A → ℂ), fam.IsAutomorphicOn hsmooth Kinf rho I f →
    IsSplitComponentEquivariant (fam.p I) (fam.l I) f →
    ∀ (x : fam.relativeSimpleRoots Q → ℝ) (k : K),
      (low).IsAutomorphicOn hsM KinfM rhoM L (fam.normalizedRelativeLeviSlice x k f) ∧
        IsSplitComponentEquivariant ((low).p L) ((low).l L) (fam.normalizedRelativeLeviSlice x k f)

set_option maxHeartbeats 3600000 in
theorem normalizedNestedLeviSliceInductionData :
    fam.NormalizedNestedLeviSliceInductionDataStatement Q hsmooth rho hIQ (K := K) := by
  intro hKM hMax hρ f hf heq x k
  have hU : radQ ≤ Γ' := by
    intro u hu
    apply Subgroup.mem_sup_left
    exact fam.radical_le_of_le hIQ _ hu
  refine ⟨fam.normalizedRelativeLeviSlice_automorphic Q hsmooth rho hKM hMax hρ
    (fam.intrinsicParabolicQuotientSubgroup_le Q hIQ) hU
    (fam.intrinsicParabolicQuotientSubgroup_le_normOne Q hIQ) hf x k, ?_⟩
  intro a ha m
  let b := map F ((low).M L) ((low).P L) ((low).l L) a
  have hb : b ∈ (low).positiveSplitComponent L := by
    rw [← RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup ((low).isCompatible L).splitComponent] at ha
    obtain ⟨t, ht, rfl⟩ := ha
    refine ⟨t, ht, ?_⟩
    exact map_comp_apply_of_hom ((low).a L) t
  let c := map F ((low).P L) (fam.P I) (fam.intrinsicNestedParabolicHom hIQ) b
  have hc : c ∈ fam.positiveSplitComponent I := fam.intrinsicNestedParabolicHom_positive hIQ hb
  have he : fam.normalizedAction I c f = f := by
    funext y
    unfold normalizedAction
    rw [fam.splitComponentEquivariant_apply I heq hc, parameterPower_neg, ← mul_assoc,
      halfModulus, inv_mul_cancel₀ (parameterPower_ne_zero _ _), one_mul]
  have h := congrFun (fam.normalizedRelativeLeviSlice_normalizedAction hIQ x k f b) m
  rw [he] at h
  unfold normalizedAction at h
  rw [parameterPower_neg, inv_mul_eq_iff_eq_mul₀ (parameterPower_ne_zero _ _)] at h
  exact h

end InnerParabolic

end Langlands.Global.StandardParabolicFamily
