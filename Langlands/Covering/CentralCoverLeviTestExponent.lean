import Langlands.Covering.CentralCoverIntertwiningTranslateSpan
import Langlands.Covering.CentralCoverSplitExponentDecomposition
import Langlands.Covering.CentralCoverNormOneCuspidalPairing
import Langlands.Covering.CentralCoverPullbackRestriction
import Langlands.Covering.CentralCoverPositiveTorusCommutation
import Langlands.Global.AdelicExponentPolynomialIntegral
import Langlands.Global.AdelicNormOneDecomposition
import Langlands.Global.AdelicStandardPositiveLog

/-!
# Exponents of covering Levi pairings
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints PositiveRealTorus Multiplicative

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)

local notation "ML" => fam.M J
local notation "qL" => (fam.l J ≫ fam.p J)
local notation "iL" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F ML G qL)
local notation "EL" => CoverPullback π iL
local notation "πL" => coverPullbackProjection π iL
local notation "liftL" => isRationalLift_coverPullback qL hσ
local notation "aL" => coverPullbackToAmbient π iL
local notation "QL" => CoverNormOneRationalQuotient liftL
local notation "μL" => coverNormOneQuotientMeasure (coverPullback qL hπ) liftL
local notation "D" => RealCharacterDual F (fam.P J)

include hπ in
/-- A lift of a positive split point commutes with the pullback of its
Levi to the covering group. -/
theorem coverPositiveSplit_commute_levi {b : E} (hb : b ∈ coverPositiveSplitSubgroup fam π J) (z : EL) :
    Commute b (aL z) := by
  obtain ⟨x, hx, hbx⟩ := hb
  obtain ⟨t, ht, rfl⟩ := hx
  let t₁ : intrinsicSubgroup F (fam.A J) := ⟨t, ht⟩
  let i := fam.a J ≫ qL
  let m := πL z
  have hm : π (aL z) = map F ML G qL m := coverPullback_commutes π iL z
  have hproj : π b = map F (fam.A J).toGrp G i t₁.val := by
    rw [← hbx]
    change map F (fam.P J) G (fam.p J)
      (map F (fam.A J).toGrp (fam.P J) (fam.a J ≫ fam.l J) t) = _
    rw [← map_comp_apply_of_hom, Category.assoc]
  have hT := (fam.isCompatible J).splitComponent.isCentralSplitTorus
  let : IsAffineHom (fam.M J).X.hom := (fam.isCompatible J).levi.isConnectedReductive.isAffineHom
  apply positiveTorusLiftCommutation F G (fam.A J) i hT.1.1 E π hπ (aL z) _ t₁ b hproj
  intro u
  rw [hm, map_comp_apply_of_hom]
  exact (positivePointMap_commute F ML (fam.A J) (fam.a J) hT.isCentral u m).map iL

/-- The norm-one test integrand on a translated covering Levi fibre is
linear in the ambient function. -/
def coverLeviTestIntegrand (ψ : EL → ℂ) (y : E) : (E → ℂ) →ₗ[ℂ] (QL → ℂ) where
  toFun f := coverNormOnePairingIntegrand liftL (coverPullbackRestriction (π := π) qL y f) ψ 1
  map_add' f g := by
    funext x
    simp only [coverNormOnePairingIntegrand, coverNormOneRationalRestriction, mul_one,
      coverPullbackRestriction_apply, Pi.add_apply, add_mul]
  map_smul' c f := by
    funext x
    simp only [coverNormOnePairingIntegrand, coverNormOneRationalRestriction, mul_one,
      coverPullbackRestriction_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc]

/-- The scalar test on the translated covering Levi fibre. -/
def coverLeviTestPairing (ψ : EL → ℂ) (f : E → ℂ) (y : E) : ℂ :=
  ∫ x, coverLeviTestIntegrand fam J hσ ψ y f x ∂μL

include hπ in
theorem coverLeviTestIntegrand_splitTranslate {b : E}
    (hb : b ∈ coverPositiveSplitSubgroup fam π J) (ψ : EL → ℂ) (f : E → ℂ) (y : E) :
    coverLeviTestIntegrand fam J hσ ψ y (fun e => f (b * e)) =
      coverLeviTestIntegrand fam J hσ ψ (b * y) f := by
  funext x
  let z := (Quotient.out x : coverNormOneSubgroup πL).val
  simp only [coverLeviTestIntegrand, LinearMap.coe_mk, AddHom.coe_mk, coverNormOnePairingIntegrand,
    coverNormOneRationalRestriction, mul_one, coverPullbackRestriction_apply]
  change f (b * (aL z * y)) * _ = f (aL z * (b * y)) * _
  rw [← mul_assoc, (coverPositiveSplit_commute_levi fam J hπ hb z).eq, mul_assoc]

/-- If a test is integrable on every translated fibre for one function, it
is integrable for the positive split translate span of that function. -/
theorem integrable_coverLeviTest_of_mem_splitTranslateSpan (ψ : EL → ℂ) {f g : E → ℂ}
    (hf : ∀ y, Integrable (coverLeviTestIntegrand fam J hσ ψ y f) μL)
    (hg : g ∈ coverSplitTranslateSpan fam π J f) (y : E) :
    Integrable (coverLeviTestIntegrand fam J hσ ψ y g) μL := by
  change g ∈ Submodule.span ℂ _ at hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨b, rfl⟩ := hg
    rw [coverLeviTestIntegrand_splitTranslate fam J hπ hσ b.property]
    exact hf _
  | zero => rw [map_zero]; exact integrable_zero _ _ _
  | add g₁ g₂ _ _ hi₁ hi₂ => rw [map_add]; exact hi₁.add hi₂
  | smul z g _ hi => rw [map_smul]; exact hi.smul z

/-- Integrating a covering exponent component against a fixed Levi test
preserves its unnormalized exponent and its polynomial degree bound. -/
def CoverLeviTestExponentStatement : Prop :=
  ∀ (s : Multiplicative D →* E),
    (∀ a, s a ∈ coverPositiveSplitSubgroup fam π J) →
    ∀ (ψ : EL → ℂ) (f : E → ℂ) (lam : ComplexCharacterParameter F (fam.P J)) (k : ℕ),
      (∀ y, Integrable (coverLeviTestIntegrand fam J hσ ψ y f) μL) →
      HasCoverSplitExponentOfDegree s lam k f →
      HasCoverSplitExponentOfDegree s lam k (coverLeviTestPairing fam J hπ hσ ψ f)

set_option maxHeartbeats 1500000 in
theorem coverLeviTestExponent : CoverLeviTestExponentStatement fam J hπ hσ := by
  intro s hs ψ f lam k hInt hExp y
  let : MeasurableSpace EL := borel EL
  let : FiniteDimensional ℝ D := (fam.standardPositiveLog J).1
  let a (x : D) := Complex.exp (-complexParameterPairing F (fam.P J) lam x)
  let p (z : QL) (x : D) := coverLeviTestIntegrand fam J hσ ψ (s (ofAdd x) * y) f z * a x
  have hpoly (z : QL) : p z ∈ polynomialFunctions D k := by
    let m := (Quotient.out z : coverNormOneSubgroup πL).val
    have hEq : p z = (starRingEnd ℂ (ψ m)) •
        (fun x : D => f (s (ofAdd x) * (aL m * y)) * a x) := by
      funext x
      have h := congrFun (coverLeviTestIntegrand_splitTranslate fam J hπ hσ (hs (ofAdd x)) ψ f y) z
      simp only [coverLeviTestIntegrand, LinearMap.coe_mk, AddHom.coe_mk,
        coverNormOnePairingIntegrand, coverNormOneRationalRestriction, mul_one, coverPullbackRestriction_apply] at h
      change f (s (ofAdd x) * (aL m * y)) * starRingEnd ℂ (ψ m) =
        f (aL m * (s (ofAdd x) * y)) * starRingEnd ℂ (ψ m) at h
      change coverLeviTestIntegrand fam J hσ ψ (s (ofAdd x) * y) f z * a x =
        starRingEnd ℂ (ψ m) * (f (s (ofAdd x) * (aL m * y)) * a x)
      simp only [coverLeviTestIntegrand, LinearMap.coe_mk, AddHom.coe_mk,
        coverNormOnePairingIntegrand, coverNormOneRationalRestriction, mul_one, coverPullbackRestriction_apply]
      change (f (aL m * (s (ofAdd x) * y)) * starRingEnd ℂ (ψ m)) * a x = _
      rw [← h]
      ring
    rw [hEq]
    exact Submodule.smul_mem _ _ (hExp (aL m * y))
  have hpInt (x : D) : Integrable (fun z => p z x) μL := (hInt _).mul_const _
  have hEq : (fun x : D => coverLeviTestPairing fam J hπ hσ ψ f (s (ofAdd x) * y) * a x) =
      fun x => ∫ z, p z x ∂μL := by
    funext x
    simp only [coverLeviTestPairing, p, integral_mul_const]
  change (fun x : D => coverLeviTestPairing fam J hπ hσ ψ f (s (ofAdd x) * y) * a x) ∈ _
  rw [hEq]
  exact exponentPolynomialIntegral k p μL hpoly hpInt

end Langlands.Covering.CentralCover
