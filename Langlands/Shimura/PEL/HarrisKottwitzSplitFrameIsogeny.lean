import Langlands.AbelianScheme.Tate.PrimeReplacementRealization
import Langlands.AbelianScheme.Tate.RationalPrimeHom
import Langlands.AbelianScheme.Tate.RationalPrimeIso
import Langlands.Shimura.PEL.HarrisKottwitzPrimeFrameLattice
import Langlands.Shimura.PEL.HarrisKottwitzSplitWeilFrame

/-! # Isogeny transport of split Harris Weil frames -/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀))
    (p : ℕ) [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)

variable (P : Prerequisites.{0}) {S : Scheme.{0}} [QuasiSeparatedSpace S] {X Y : AbelianScheme S}
    (compatibility : RelativeFiniteWeilTransitionStatement.{0}) (T : Over S)

local notation "Af" => FiniteAdeles ℚ
local notation "Away" => PrimeToFiniteAdeles p
local notation "sourceSplit" => adelicTensorPrimeAwayEquiv p A
local notation "FullFrame" W:max l:max i:max => AdelicWeilHom0Frame P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  (W).hasDual (W).geometry (W).inverseBundle (W).evaluation compatibility T l A i A
  (D.harrisHodgePELForm C) h
local notation "splitFrame" W:max l:max i:max eta:max =>
  splitWeilHom0Frame p hAway P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability (W).hasDual (W).geometry
    (W).inverseBundle (W).evaluation compatibility T l A i A (D.harrisHodgePELForm C) eta

/-- The prime projection of a full frame, computed by evaluating on the
prime summand of the source and projecting the result. -/
def primeFrameProjection (X : AbelianScheme S)
    (eta : (Af ⊗[ℚ] A) → Tate.RationalFull X T) (x : ℚ_[p] ⊗[ℚ] A) :
    Tate.PrimeAdic.Rational X T p :=
  Tate.PrimeComparison.rationalFullToPrime X T p (eta ((sourceSplit).symm (x, 0)))

variable (WX : DualWitness X) (lamX : Hom0 X (WX.dual P)) (iX : A →ₐ[ℚ] End0 X)
    (WY : DualWitness Y) (lamY : Hom0 Y (WY.dual P)) (iY : A →ₐ[ℚ] End0 Y)

omit [IsCMField K] [IsScalarTower ℚ K A] in
/-- The prime projection agrees with the underlying map of the split
Weil frame. -/
theorem splitWeilHom0Frame_prime_apply (f : FullFrame WX lamX iX) (x : ℚ_[p] ⊗[ℚ] A) :
    (splitFrame WX lamX iX f).1.1.1 x = primeFrameProjection p T X f.1 x := by
  let z := (sourceSplit).symm (x, 0)
  have he := congrArg Prod.fst ((splitFrame WX lamX iX f).2 z)
  simpa only [z, LinearEquiv.apply_symm_apply, primeFrameProjection,
    GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv_fst] using he

omit [IsCMField K] [IsScalarTower ℚ K A] in
/-- The away map of a split Weil frame is the away projection on the
away summand of the source. -/
theorem splitWeilHom0Frame_away_apply (f : FullFrame WX lamX iX) (x : Away ⊗[ℚ] A) :
    (splitFrame WX lamX iX f).1.2.1 x =
      GroupScheme.Tate.rationalRestrictAway X.toGrp T p (f.1 ((sourceSplit).symm (0, x))) := by
  let z := (sourceSplit).symm (0, x)
  have he := congrArg Prod.snd ((splitFrame WX lamX iX f).2 z)
  simpa only [z, LinearEquiv.apply_symm_apply,
    GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv_snd] using he

omit [IsCMField K] [IsScalarTower ℚ K A] in
/-- When a full frame is transported by a rational homomorphism, both
split maps are transported by its corresponding rational Tate maps. -/
theorem splitWeilHom0Frame_homMap (r : Hom0 X Y)
    (f : FullFrame WX lamX iX) (g : FullFrame WY lamY iY)
    (hg : ∀ x : Af ⊗[ℚ] A, g.1 x = Tate.rationalHomMap T (fun _ => True) r (f.1 x)) :
    (∀ x : ℚ_[p] ⊗[ℚ] A,
      (splitFrame WY lamY iY g).1.1.1 x =
        Tate.PrimeAdic.rationalHomMap T p r ((splitFrame WX lamX iX f).1.1.1 x)) ∧
    (∀ x : Away ⊗[ℚ] A,
      (splitFrame WY lamY iY g).1.2.1 x =
        Tate.rationalHomMap T (fun k => k.Coprime p) r ((splitFrame WX lamX iX f).1.2.1 x)) := by
  constructor
  · intro x
    rw [splitWeilHom0Frame_prime_apply D C p hAway P compatibility T WY lamY iY,
      splitWeilHom0Frame_prime_apply D C p hAway P compatibility T WX lamX iX]
    unfold primeFrameProjection
    rw [hg, Tate.PrimeComparison.rationalFullToPrime_homMap]
  · intro x
    rw [splitWeilHom0Frame_away_apply D C p hAway P compatibility T WY lamY iY,
      splitWeilHom0Frame_away_apply D C p hAway P compatibility T WX lamX iX,
      hg, Tate.rationalRestrictAway_homMap]

variable {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ S)

omit [IsCMField K] in
/-- In the realized model, the transported frame carries the reference
prime lattice onto the actual integral Tate image. -/
theorem splitWeilHom0Frame_primeImage_of_realization
    (f : AdelicWeilHom0Frame P.preservation P.composition P.unitCoherence P.associativity
      P.comparison P.symmetry P.stability WX.hasDual WX.geometry WX.inverseBundle WX.evaluation
      compatibility (Over.mk s) lamX A iX A (D.harrisHodgePELForm C) h)
    (R : Tate.PrimeReplacementRealization X p s h (primeFrameLattice D C p Dat X (Over.mk s) iX
      (splitWeilHom0Frame p hAway P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability WX.hasDual WX.geometry WX.inverseBundle WX.evaluation
        compatibility (Over.mk s) lamX A iX A (D.harrisHodgePELForm C) f).1.1.1))
    (WR : DualWitness R.abelian) (lamR : Hom0 R.abelian (WR.dual P)) (iR : A →ₐ[ℚ] End0 R.abelian)
    (g : AdelicWeilHom0Frame P.preservation P.composition P.unitCoherence P.associativity
      P.comparison P.symmetry P.stability WR.hasDual WR.geometry WR.inverseBundle WR.evaluation
      compatibility (Over.mk s) lamR A iR A (D.harrisHodgePELForm C) h)
    (hg : ∀ x : Af ⊗[ℚ] A, g.1 x =
      Tate.rationalHomMap (Over.mk s) (fun _ => True) R.iso.inv (f.1 x)) :
    primeFrameLattice D C p Dat R.abelian (Over.mk s) iR
      (splitWeilHom0Frame p hAway P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability WR.hasDual WR.geometry WR.inverseBundle WR.evaluation
        compatibility (Over.mk s) lamR A iR A (D.harrisHodgePELForm C) g).1.1.1 =
      GroupScheme.Tate.PrimeAdic.integralImage R.abelian.toGrp (Over.mk s) p := by
  let Fp := (splitWeilHom0Frame p hAway P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability WX.hasDual WX.geometry WX.inverseBundle
    WX.evaluation compatibility (Over.mk s) lamX A iX A (D.harrisHodgePELForm C) f).1.1.1
  let Gp := (splitWeilHom0Frame p hAway P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability WR.hasDual WR.geometry WR.inverseBundle
    WR.evaluation compatibility (Over.mk s) lamR A iR A (D.harrisHodgePELForm C) g).1.1.1
  let M := primeFrameLattice D C p Dat X (Over.mk s) iX Fp
  let N := primeFrameLattice D C p Dat R.abelian (Over.mk s) iR Gp
  let I : Submodule ℤ_[p] (Tate.PrimeAdic.Rational R.abelian (Over.mk s) p) :=
    GroupScheme.Tate.PrimeAdic.integralImage R.abelian.toGrp (Over.mk s) p
  let tr := Tate.PrimeAdic.rationalIso (Over.mk s) p R.iso
  have hprime (x : ℚ_[p] ⊗[ℚ] A) : Gp x = tr.symm (Fp x) :=
    (splitWeilHom0Frame_homMap D C p hAway P compatibility (Over.mk s)
      WX lamX iX WR lamR iR R.iso.inv f g hg).1 x
  have hmem (y : Tate.PrimeAdic.Rational R.abelian (Over.mk s) p) :
      tr y ∈ M ↔ y ∈ I := by
    have h := Tate.PrimeReplacementRealization.identifiesPrime X p s h M R (tr y)
    rw [h]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, tr.injective hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, congrArg tr hx⟩
  change N = I
  apply Submodule.ext
  intro y
  change y ∈ (N : Set (Tate.PrimeAdic.Rational R.abelian (Over.mk s) p)) ↔ y ∈ I
  rw [show (N : Set (Tate.PrimeAdic.Rational R.abelian (Over.mk s) p)) = _ from
      coe_primeFrameLattice D C p Dat R.abelian (Over.mk s) iR Gp, ← hmem y]
  change _ ↔ tr y ∈ (M : Set (Tate.PrimeAdic.Rational X (Over.mk s) p))
  rw [show (M : Set (Tate.PrimeAdic.Rational X (Over.mk s) p)) = _ from
    coe_primeFrameLattice D C p Dat X (Over.mk s) iX Fp]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (tr.apply_symm_apply _).symm.trans (congrArg tr (hprime x).symm)⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, (hprime x).trans ((congrArg tr.symm hxy).trans (tr.symm_apply_apply _))⟩

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
