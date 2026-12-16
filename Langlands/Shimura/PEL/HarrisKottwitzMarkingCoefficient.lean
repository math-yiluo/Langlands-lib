import Langlands.Shimura.PEL.HarrisKottwitzMarkingAway
import Langlands.Shimura.PEL.HarrisKottwitzMarkingAwayTransport
import Langlands.Shimura.PEL.HarrisKottwitzMarkingRatio

/-! # Constructing a rational marking and determining its away classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData KottwitzLocal

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {γ : D.rationalInvolution.similitudes}
    {Z : VirtualReference C P v r hAway γ} {Y : VirtualDatum C P v r}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {δ : D.rationalInvolution.PrimeToPoints p}
    {β : PrimeToFinitePlace p → VirtualChange (D := D) γ}

namespace VirtualReference

local notation "S" => D.similitudeSubfield γ
local notation "σ" => D.rationalInvolution
local notation "i" => Units.map (S).val.toMonoidHom

/-- A rational identification with the exact coefficient of the pulled back
polarization in the fixed part of the reference field. -/
structure Marking (Z : VirtualReference C P v r hAway γ) (Y : VirtualDatum C P v r) where
  iso : Rationalization.of Z.X.abelian ≅ Rationalization.of Y.abelian
  equivariant : Z.X.Intertwines Y iso.hom
  change : VirtualChange (D := D) γ
  ratio : Z.X.changeForm (Z.ρ change.val.val) =
    Z.X.dualWitness.rationalPullback P Y.dualWitness iso.hom Y.polarization

private local instance (priority := high) (w : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ w) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ w

private theorem exists_away_place (p : ℕ) [Fact p.Prime] : Nonempty (PrimeToFinitePlace p) := by
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (p + 1)
  let : Fact q.Prime := ⟨hp⟩
  exact ⟨⟨rationalPrimePlace q, fun hx => (Nat.ne_of_gt hq) (congrArg Subtype.val
    (Rat.HeightOneSpectrum.primesEquiv.symm.injective (eq_rationalPrimePlace p hx)))⟩⟩

private theorem ratio_gram (hD : D.IsDivision) (hreg : IsRegularRational D γ)
    (hz : Z.X.MatchesAway hAway compatibility δ (fun w => Z.ρ (β w).val.val))
    (hy : Y.MatchesAway hAway compatibility δ (fun _ => 1))
    (e : Rationalization.of Z.X.abelian ≅ Rationalization.of Y.abelian)
    (he : Z.X.Intertwines Y e.hom) {b : (S)ˣ}
    (hb : Z.X.changeForm (Z.ρ b.val) = Z.X.dualWitness.rationalPullback P Y.dualWitness
      e.hom Y.polarization) (w : PrimeToFinitePlace p) :
    GramRelatedAt (σ) γ (FiniteCompletion ℚ w.val) (i b) (β w).unit := by
  let := D.finite
  let : FiniteDimensional ℚ A := Module.Finite.trans K A
  apply gramRelatedAt_of_matchesAway (Z := Z) hD hreg (b := fun _ => b) (c := fun w => (β w).val)
    (compatibility := compatibility) (δ := δ) _ hz w
  refine hy.pullback e he (fun _ => ?_)
  have h1 : Y.changeForm 1 = Y.polarization := id0_comp0 _
  rw [h1]
  exact hb

/-- The away comparisons force the ratio to be fixed under the involution.
The marking uses the supplied identification itself. -/
theorem exists_marking (hD : D.IsDivision) (hreg : IsRegularRational D γ)
    (hz : Z.X.MatchesAway hAway compatibility δ (fun w => Z.ρ (β w).val.val))
    (hy : Y.MatchesAway hAway compatibility δ (fun _ => 1))
    (e : Rationalization.of Z.X.abelian ≅ Rationalization.of Y.abelian)
    (he : Z.X.Intertwines Y e.hom) (hm : Z.X.multiplier = Y.multiplier) :
    ∃ M : Marking Z Y, M.iso = e := by
  obtain ⟨b, hb, _⟩ := Z.existsUnique_ratio e he hm
  obtain ⟨w⟩ := exists_away_place p
  have h := ratio_gram (Z := Z) (β := β) hD hreg hz hy e he (b := b) hb w
  have hs := VirtualForms.fixed_of_gram hD hreg (β w).unit_commute (β w).unit_fixed h
  exact ⟨⟨e, he, ⟨b, congrArg Units.val hs⟩, hb⟩, rfl⟩

/-- Every marking has the required local equivalence at all away places. -/
theorem Marking.equivalent_away (M : Marking Z Y) (hD : D.IsDivision)
    (hreg : IsRegularRational D γ)
    (hz : Z.X.MatchesAway hAway compatibility δ (fun w => Z.ρ (β w).val.val))
    (hy : Y.MatchesAway hAway compatibility δ (fun _ => 1)) (w : PrimeToFinitePlace p) :
    M.change.Equivalent (FiniteCompletion ℚ w.val) (β w) := by
  rw [VirtualChange.equivalent_iff_gramRelated]
  exact ratio_gram (Z := Z) (β := β) hD hreg hz hy M.iso M.equivariant (b := M.change.val) M.ratio w

private local instance (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

variable {U : FrobeniusExtension.{0} p r} {t : KottwitzTriple D p U.field.Carrier}
    {Z' : VirtualReference C P v r hAway t.rational}

omit [IsScalarTower ℚ K A] in
/-- Inverting the identification realizes the changed form with scalar one. -/
theorem Marking.changedBy (M : Marking Z' Y) : Z'.ChangedBy U t M.change Y := by
  refine ⟨M.iso.symm, (1 : ℚˣ)⁻¹, VirtualDatum.Intertwines.inv (f := M.iso) M.equivariant, ?_⟩
  apply DualWitness.rationalPullback_inverse_multiple P Z'.X.dualWitness Y.dualWitness M.iso 1
  rw [Units.val_one, one_smul, M.ratio]

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
