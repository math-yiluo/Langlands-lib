import Langlands.Global.AdelicNormalizedLeviTests
import Langlands.Global.AdelicSquareIntegrableLeviSliceAutomorphy
import Langlands.Global.AdelicIntrinsicParabolicExponentRestriction
import Langlands.Global.AdelicNormOneQuotientIso
import Langlands.Global.AdelicEisensteinParabolicRangeTransport
import Langlands.Global.LeftCosetUnfoldingBound
import Langlands.Global.AdelicWeakShellTestFactors
import Langlands.GroupScheme.RelativeLevi.LeviCoverDescent

/-! # Norm-one tests on the actual Levi of a nested standard parabolic -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.AdelicGroupPoints

open GroupScheme Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}

/-- The norm-one rational restriction of a rational-invariant function commutes
with pullback under an isomorphism of groups. -/
theorem normOneRationalRestriction_comp_iso (e : G ≅ H) (f : AdelicGroupPoints F H → ℂ)
    (hf : IsLeftInvariantUnder F H (rationalSubgroup F H) f) :
    normOneRationalRestriction (f ∘ map F G H (e).hom) = normOneRationalRestriction f ∘ normOneQuotientIso e := by
  funext q
  let r := (Quotient.out q : normOneSubgroup F G)
  have he : normOneQuotientIso e q = LeftCosetSpace.mk (rationalNormOneSubgroup F H) (normOnePointsIso e r) := by
    conv_lhs => rw [← Quotient.out_eq q]
    exact normOneQuotientIso_mk e r
  change f ((normOnePointsIso e r).val) = f ((normOneQuotientIso e q).out : normOneSubgroup F H).val
  rw [he]
  exact (LeftCosetSpace.apply_out_mk (rationalNormOneSubgroup F H)
    (f := fun m : normOneSubgroup F H => f m.val)
    (fun g hg m => hf g.val (rationalNormOneSubgroupInclusion F H ⟨g, hg⟩).property m.val) _).symm

end Langlands.Global.AdelicGroupPoints

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
open RestrictionSplitCentre (canonicalSubgroup map_mem_canonicalSubgroup)

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) {I J : StandardIndex F G fam.i fam.ν} (hIJ : I ≤ J)
  {K : Subgroup (AdelicGroupPoints F G)} {N : ℕ} (rho : MatrixRepresentation G (Fin N))

attribute [local instance] isClosedImmersion_p closedU

local notation "M" => fam.M J
local notation "MI" => fam.M I
local notation "low" => fam.intrinsicStandardFamily J
local notation "L" => fam.intrinsicStandardIndex J I hIJ
local notation "ML" => (low).M L
local notation "PL" => (low).P L
local notation "e" => fam.intrinsicNestedLeviIso J I hIJ
local notation "j" => (fam.l J ≫ fam.p J)
local notation "i" => (fam.l I ≫ fam.p I)
local notation "KM" => K.comap (map F M G j).toMonoidHom
local notation "KI" => K.comap (map F MI G i).toMonoidHom
local notation "rhoM" => rho.restrict j
local notation "rhoI" => rho.restrict i
local notation "smoothM" => fam.leviSmooth J
local notation "hsI" => fam.leviSmooth I
local notation "calcM" => adelicDifferentialCommutator_of_smooth F M smoothM
local notation "hcI" => adelicDifferentialCommutator_of_smooth F MI hsI
local notation "B" => AdelicGroupPoints F M
local notation "BL" => AdelicGroupPoints F ML
local notation "BI" => AdelicGroupPoints F MI
local notation "dI" => normOneRationalQuotientHaarMeasure F MI
local notation "dL" => normOneRationalQuotientHaarMeasure F ML

private local instance nestedTestsAmbientLeviAffineHom (Q : StandardIndex F G fam.i fam.ν) :
    IsAffineHom (fam.M Q).X.hom := (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
private local instance nestedTestsAmbientLeviAffine (Q : StandardIndex F G fam.i fam.ν) :
    IsAffine (fam.M Q).X.left := fam.affineM Q
private local instance nestedTestsAmbientLeviFiniteType (Q : StandardIndex F G fam.i fam.ν) :
    LocallyOfFiniteType (fam.M Q).X.hom := fam.finiteTypeM Q
private local instance nestedTestsLowerLeviAffine : IsAffine (ML).X.left := (low).affineM L
private local instance nestedTestsLowerLeviFiniteType : LocallyOfFiniteType (ML).X.hom := (low).finiteTypeM L

/-- The normalized Levi fibres of an inducing test on `M_J` can be evaluated on
`M_I` through the intrinsic Levi isomorphism. These fibres are automorphic and
split-centre-invariant. They are square-integrable on the norm-one rational
quotient of `M_I` for almost every right compact translate. -/
def NestedNormOneLeviTestsStatement : Prop :=
  0 < N → IsClosedSubgroup rho →
  ∀ (hMaxM : IsMaximalCompactSubgroup F M KM), IsMaximalCompactSubgroup F MI KI →
    IsMaximalCompactSubgroup F ML ((KM).comap (map F ML M ((low).l L ≫ (low).p L)).toMonoidHom) →
    ∀ (φ : B → ℂ),
    IsSquareIntegrableInducedForm KM hMaxM.1 rhoM smoothM calcM ((low).p L) ((low).iU L) ((low).l L) φ →
    let ψ (k : KM) : BI → ℂ := (low).normalizedLeviFibre L φ k.val ∘ map F MI ML (e).inv
    (∀ k, IsAutomorphicFunctionOn F MI hsI hcI (rationalSubgroup F MI)
        ((KI).comap (ofInfinite F MI).toMonoidHom) rhoI (ψ k) ∧
      IsLeftInvariantUnder F MI (canonicalSubgroup F MI) (ψ k)) ∧
    (∀ᵐ k : KM ∂compactHaarProbability F M KM hMaxM.1, MemLp (normOneRationalRestriction (ψ k)) 2 dI)

set_option maxHeartbeats 4400000 in
set_option synthInstance.maxHeartbeats 650000 in
theorem nestedNormOneLeviTests : fam.NestedNormOneLeviTestsStatement hIJ rho (K := K) := by
  intro hN hrho hMaxM hMaxI hMaxL φ hφ ψ
  let p := (low).p L
  let l := (low).l L
  let l' := (e).inv ≫ l
  let ρM := rhoM
  let u := (low).iU L
  let : IsAffine ((low).U L).X.left := isAffine_left_of_isClosedSubgroup F (u ≫ p) ((low).closedU L)
  have hι : (l' ≫ p) ≫ j = i := by
    calc
      _ = (e).inv ≫ ((l ≫ p) ≫ j) := by simp only [l', Category.assoc]
      _ = (e).inv ≫ ((e).hom ≫ i) := by rw [fam.intrinsicNestedLeviIso_hom_comp J I hIJ]
      _ = _ := by rw [← Category.assoc, (e).inv_hom_id, Category.id_comp]
  let KI' := (KM).comap (map F MI M (l' ≫ p)).toMonoidHom
  have hK : KI' = KI := by
    ext m
    change map F M G j (map F MI M (l' ≫ p) m) ∈ K ↔ map F MI G i m ∈ K
    rw [← map_comp_apply_of_hom, hι]
  have hRep : ρM.restrict (l' ≫ p) = rhoI := by
    change (l' ≫ p) ≫ j ≫ rho = i ≫ rho
    rw [← Category.assoc, hι]
  have hL : IsRationalLeviSubgroup l := ((low).isCompatible L).levi
  have hL' : IsRationalLeviSubgroup l' := by
    have he : IsClosedSubgroup (e).inv := by
      let : IsIso ((e).inv.hom.hom.left) :=
        (inferInstance : IsIso ((Over.forget _).mapIso ((Grp.forget _).mapIso (e).symm)).hom)
      unfold IsClosedSubgroup
      infer_instance
    obtain ⟨U, r, hU, hMul⟩ := hL.exists_unipotentRadical
    let : IsIso (subgroupMultiplication l r) := hMul
    exact ⟨hL.isAffineHom, he.comp hL.isClosedSubgroup, (fam.isCompatible I).levi.isConnectedReductive,
      U, r, hU, RelativeLevi.subgroupMultiplication_isIso_of_iso l' r l r (e).symm (Iso.refl U) rfl (Category.id_comp _)⟩
  have hΓ : parabolicQuotientSubgroup F p u l = parabolicQuotientSubgroup F p u l' := by
    apply parabolicQuotientSubgroup_eq_of_range_eq rfl
    rw [show l' ≫ p = (e).inv ≫ (l ≫ p) from Category.assoc _ _ _]
    exact (SubgroupFunctor.range_iso_comp (e).symm (l ≫ p)).symm
  have hρM := fam.isClosedSubgroup_leviRestrict J rho hrho
  obtain ⟨hLevi, hLp⟩ := (low).normalizedLeviTest L hMaxM.1 ρM smoothM ((low).leviSmooth L) calcM
    (adelicDifferentialCommutator_of_smooth F ML ((low).leviSmooth L)) hN hρM hMaxM hMaxL φ hφ
  let : IsClosedImmersion (𝟙 MI : MI ⟶ MI).hom.hom.left := by
    change IsClosedImmersion (𝟙 (MI).X.left)
    infer_instance
  let hId : IsIwasawaCompact (𝟙 MI : MI ⟶ MI) KI := by
    refine ⟨hMaxI.1, eq_univ_of_forall fun m => ?_⟩
    exact ⟨m, ⟨m, by simp⟩, 1, (KI).one_mem, mul_one m⟩
  refine ⟨fun k => ⟨?_, ?_⟩, ?_⟩
  · have hAuto := isAutomorphicFunctionOn_translatedLeviRestriction (hsM := hsI) (hcM := hcI)
      (low).connectedReductive ((low).isCompatible L).parabolic ((low).isUnipotentRadical L)
      hL' hMaxM hρM (show IsAutomorphicFunctionOn F M smoothM calcM
        (parabolicQuotientSubgroup F p u l') ((KM).comap (ofInfinite F M).toMonoidHom) ρM φ from by
          rw [← hΓ]
          exact hφ.1) k
    change IsAutomorphicFunctionOn F MI hsI hcI (rationalSubgroup F MI)
      ((KI').comap (ofInfinite F MI).toMonoidHom) (ρM.restrict (l' ≫ p))
      (translatedLeviRestriction (q := p) l' k.val φ) at hAuto
    rw [hK, hRep] at hAuto
    let lam := parameterRestrict l' (-halfModulusParameter F PL)
    have he : hId.parameterTwist (translatedLeviRestriction (q := p) l' k.val φ) lam = ψ k := by
      funext m
      have hm : map F MI PL l' m = map F ML PL l (map F MI ML (e).inv m) := map_comp_apply_of_hom (e).inv m
      have hm' : map F MI M (l' ≫ p) m = map F ML M (l ≫ p) (map F MI ML (e).inv m) := by
        rw [show l' ≫ p = (e).inv ≫ (l ≫ p) from Category.assoc _ _ _, map_comp_apply_of_hom]
      have hi : hId.height m = characterLog F MI m := by simpa using hId.height_map m
      change φ (map F MI M (l' ≫ p) m * k.val) * hId.heightPower lam m =
        φ (map F ML M (l ≫ p) (map F MI ML (e).inv m) * k.val) *
          parameterPower F PL (-halfModulusParameter F PL) (map F ML PL l (map F MI ML (e).inv m))
      rw [IsIwasawaCompact.heightPower, hi, hm', ← hm]
      exact congrArg (fun z : ℂ => φ (map F ML M (l ≫ p) (map F MI ML (e).inv m) * k.val) * z)
        (parameterPower_pullback l' (-halfModulusParameter F PL) m)
    rw [← he]
    exact hId.isAutomorphicFunctionOn_parameterTwist_of_isIso hsI hcI hMaxI rhoI
      (fam.isClosedSubgroup_leviRestrict I rho hrho) hAuto lam
  · intro a ha m
    change (low).normalizedLeviFibre L φ k.val (map F MI ML (e).inv (a * m)) = _
    rw [map_mul]
    exact (hLevi k).2 _ (map_mem_canonicalSubgroup (e).symm ha) _
  · obtain ⟨s, _, hMeasure⟩ := normOneQuotientIsoHaar (F := F) (e).symm
    have hMP : MeasurePreserving (normOneQuotientIso (F := F) (e).symm) dI ((s : ℝ≥0∞) • dL) :=
      ⟨(normOneQuotientIso (e).symm).measurable, hMeasure⟩
    filter_upwards [hLp] with k hk
    change MemLp (normOneRationalRestriction
      ((low).normalizedLeviFibre L φ k.val ∘ map F MI ML ((e).symm).hom)) 2 dI
    rw [normOneRationalRestriction_comp_iso (e).symm _ (hLevi k).1.1]
    exact hk.smul_measure_nnreal.comp_measurePreserving hMP

end Langlands.Global.StandardParabolicFamily
