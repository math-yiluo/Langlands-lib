import Langlands.Shimura.PEL.HarrisEndomorphismGraphSectionRank
import Langlands.Shimura.PEL.HarrisPrimitiveOrderMumfordRank
import Langlands.Shimura.PEL.HarrisCMOrdinaryMarkedAction

/-! # Graph labels at compatible ordinary Harris field data -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisPolarizedWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.GroupScheme.Cartier
open Langlands.GroupScheme.Tate (Index)

variable {E F A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyComplex F]
    [Algebra E F] [IsQuadraticExtension E F]
    [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower ℚ E F]
    {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [IsQuadraticExtension ℚ L] [Algebra L F]
    {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L F) τ₀))
    (P : Prerequisites.{0})

local notation "O" => D.harrisHodgePELIntegralOrder C
local notation "gH" => Module.finrank ℚ E * n ^ 2

section Field

variable (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (h : Global.RationalProfiniteIntegerAdeleComparison)
    {R : Type} [CommRing R] (p : Spec (.of R) ⟶ Spec (.of F))
    {d : ℕ} (m : Index (fun _ => True))
    (a : Datum P (Spec (.of R)) (Module.finrank ℚ E * n ^ 2) d m.val)
    {M : a.abelian.X.left.Modules} (eM : M ≅ a.cubicBundle.obj)
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (s : Spec (.of K) ⟶ Spec (.of R))
    (α : D.harrisHodgePELIntegralOrder C →+*
      CategoryTheory.End ((AbelianScheme.baseChange s).obj a.abelian))
    (hα : harrisIntegralCMFullActionCondition D C P p a.abelian a.dualWitness a.polarization
      (Over.mk s) α)

local notation "T" => Over.mk s
local notation "Sₖ" => Spec (CommRingCat.of K)
local notation "point" => 𝟙 (Spec (CommRingCat.of K))
local notation "nonempty" => Nonempty.intro (IsLocalRing.closedPoint K)

local instance fieldTestQuasiSeparated : QuasiSeparatedSpace (Over.mk s).left :=
  inferInstanceAs (QuasiSeparatedSpace (Spec (CommRingCat.of K)))

local notation "aₖ" => a.pullback s
local notation "X" => harrisOrdinaryJointAction D C P p m a T nonempty α hα
local notation "actO" => harrisOrdinaryJointActionRestriction D C P p m a T nonempty α hα
local notation "pb" => Scheme.Modules.pullback

include eM in
/-- The affine Hom piece test at a compatible geometric point uses the fixed
Harris graph polynomial of the same order endomorphism. -/
theorem harrisOrdinaryJointAction_fibreGraphSectionRank_eq
    (hD : D.IsDivision) (hd : 0 < d)
    (hdUniform : HarrisPrimitiveOrdinaryDegreeUniform D C P compatibility h d)
    (hv : HarrisPrincipalFullLevelCondition D C h P compatibility point X m (aₖ).level)
    (pol : O → Polynomial ℚ)
    (hpol : HarrisPrimitiveCubicGraphPolynomialUniform D C P compatibility h gH pol)
    (z : O) (hz : (z : A) ≠ 0) (k : ℕ) (hk : 0 < k) :
    (ProjectiveEndomorphismGraphPieces.fibreGraphSectionRank
      (L := M) s (α z).asHom K (RingHom.id K) k : ℚ) = (pol z).eval (k : ℚ) := by
  let := auxiliaryStarRing D C
  obtain ⟨eta, heta, -⟩ := hv
  let hu := HarrisTaylorCMWeilLevel.cmBaseTorsionUnit (point)
  obtain ⟨mu, hmu⟩ := exists_harrisPrimitivePolarization D C P compatibility h point hu X eta heta
  have hdeg₄ : HasDegreeSquare ((4 : ℕ) • mu) d := hdUniform Sₖ K point hu X eta heta mu hmu
  have hg : 0 < gH := Nat.mul_pos Module.finrank_pos
    (pow_pos (lt_trans Nat.zero_lt_one D.rank_gt_one) 2)
  have heq := harrisQuadrupledPrimitive_eq_of_squareDegree D C P point X mu hmu
    hg hd (aₖ).dimension (aₖ).degree hdeg₄
  have hRosati : IntegralRosatiEquations D C P.preservation P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.stability
      (aₖ).abelian (aₖ).dualWitness.hasDual (aₖ).dualWitness.inverseBundle
      (aₖ).dualWitness.evaluation (aₖ).dualWitness.geometry (actO).action ((4 : ℕ) • mu) := by
    rw [heq]
    exact hα.1
  let aμ := harrisQuadrupledFieldDatum D C P X mu hmu (aₖ).dimension hdeg₄ (aₖ).level
  have hLp : (aₖ).cubicBundle.obj = aμ.cubicBundle.obj := by
    change Langlands.Scheme.Modules.tensorPow
      (poincareDiagonalBundle (aₖ).abelian (aₖ).dualWitness.hasDual
        ((aₖ).dualWitness.parameterMap P (aₖ).polarization)).obj 3 =
      Langlands.Scheme.Modules.tensorPow
      (poincareDiagonalBundle (aₖ).abelian (aₖ).dualWitness.hasDual
        ((aₖ).dualWitness.parameterMap P ((4 : ℕ) • mu))).obj 3
    rw [heq]
    rfl
  let c : (aₖ).abelian.X.left ⟶ pullback a.abelian.X.hom s := 𝟙 _
  let v := hom (α z).asHom
  let χ : RelativeHom a.abelian.toCommGroupScheme a.abelian.toCommGroupScheme (Over.mk s) :=
    (α z).asHom
  have hc : c ≫ pullback.snd a.abelian.X.hom s = (aₖ).abelian.X.hom := Category.id_comp _
  have hv : v ≫ c ≫ pullback.fst a.abelian.X.hom s = c ≫ fstMap χ := by
    simp only [c, Category.id_comp]
    rfl
  let e : (pb (c ≫ pullback.fst a.abelian.X.hom s)).obj M ≅ tensorPow aμ.cubicBundle.obj 1 :=
    (Scheme.Modules.pullbackCongr (Category.id_comp _)).app M ≪≫
      (pb (pullback.fst a.abelian.X.hom s)).mapIso eM ≪≫
      ((LineBundle.forget _).mapIso (a.cubicBundlePullbackIso s)).symm ≪≫
      eqToIso hLp ≪≫ (tensorPowOneIso aμ.cubicBundle.obj).symm
  let : IsIso c := inferInstanceAs (IsIso (𝟙 _))
  have hrank := ProjectiveEndomorphismGraphPieces.fibreGraphSectionRank_eq_finrank
    χ M c v (aₖ).abelian.X.hom hc hv aμ.cubicBundle 1 e k
  rw [one_mul] at hrank
  have hEuler := harrisPrimitiveCubicGraphEulerPolynomial_eval_finrank D C P hD X actO z hz
    mu hmu (aₖ).dimension hdeg₄ (aₖ).level k hk
  rw [hpol K X eta heta actO z mu hmu d m.val (aₖ).dimension hdeg₄ hRosati (aₖ).level] at hEuler
  exact (congrArg (Nat.cast : ℕ → ℚ) hrank).trans hEuler.symm

end Field

end Langlands.Shimura.PEL.HarrisPolarizedWeilLevel
