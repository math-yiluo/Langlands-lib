import Langlands.Shimura.PEL.HarrisKottwitzFullFrameOrbit
import Langlands.AbelianScheme.Tate.PrimeBaseChange
import Langlands.AbelianScheme.Tate.PrimeTransport
import Langlands.AbelianScheme.Tate.WeilPrimeAwaySplit

/-!
# Local data of a full Tate frame under transport
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NumberField TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.Shimura.PEL
open GroupScheme.Tate (Index)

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
    {p : ℕ} [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p) (U : TameLevel D p)
    {S S' : Scheme.{0}} (X : AbelianScheme S) (X' : AbelianScheme S') (T : Over S) (T' : Over S')

local notation "Af" => FiniteAdeles ℚ
local notation "R" => PrimeToFiniteAdeles p
local notation "splitSource" => adelicTensorPrimeAwayEquiv p A
local notation "prₚ[" Y "," V "]" => Tate.PrimeComparison.rationalFullToPrime Y V p
local notation "prAway[" Y "," V "]" => GroupScheme.Tate.rationalRestrictAway
  (CommGroupScheme.toGrp (AbelianScheme.toCommGroupScheme Y)) V p

/-- The prime lattice image and away orbit can be read from just the
underlying full Tate map, by testing the two source summands. -/
def projectedTateLocalData (f : Af ⊗[ℚ] A → Tate.RationalFull X T) :
    Set (Tate.PrimeAdic.Rational X T p) × TameOrbit U (Tate.RationalAway X T p) :=
  ((fun x => prₚ[X,T] (f ((splitSource).symm (x, 0)))) '' (Dat.lattice : Set _),
    TameOrbit.mk U (fun x => prAway[X,T] (f ((splitSource).symm (0, x)))))

/-- A Tate map commuting with both projections carries the two local data by
image of the prime lattice and postcomposition of the away orbit. -/
theorem projectedTateLocalData_postcomp
    (f : Af ⊗[ℚ] A → Tate.RationalFull X T)
    (g : Tate.RationalFull X T → Tate.RationalFull X' T')
    (gp : Tate.PrimeAdic.Rational X T p → Tate.PrimeAdic.Rational X' T' p)
    (ga : Tate.RationalAway X T p → Tate.RationalAway X' T' p)
    (hp : ∀ x, prₚ[X',T'] (g x) = gp (prₚ[X,T] x))
    (ha : ∀ x, prAway[X',T'] (g x) = ga (prAway[X,T] x)) :
    projectedTateLocalData Dat U X' T' (g ∘ f) =
      (gp '' (projectedTateLocalData Dat U X T f).1,
        TameOrbit.postcomp ga (projectedTateLocalData Dat U X T f).2) := by
  unfold projectedTateLocalData
  simp only [Function.comp_apply, hp, ha, Set.image_image, TameOrbit.postcomp_mk]
  rfl

section Frame

variable [QuasiSeparatedSpace S] (P : Prerequisites.{0}) (W : DualWitness X)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (lam : Hom0 X (W.dual P)) (i : A →ₐ[ℚ] End0 X)

local notation "F" => AdelicWeilHom0Frame P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry W.inverseBundle
  W.evaluation compatibility T lam A i A (D.harrisHodgePELForm C) h
local notation "parts" => splitWeilHom0Frame p hAway P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry W.inverseBundle
  W.evaluation compatibility T lam A i A (D.harrisHodgePELForm C)

/-- Splitting a Weil frame gives the same local data as projecting the
underlying Tate map on the two summands. -/
theorem fullFrameLocalData_eq_projectedTateLocalData (f : F) :
    fullFrameLocalData D C p hAway P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry W.inverseBundle
      W.evaluation compatibility T lam i Dat U f =
      projectedTateLocalData Dat U X T (fun x => f.1 x) := by
  have hp (x : ℚ_[p] ⊗[ℚ] A) :
      (parts f).1.1.1 x = prₚ[X,T] (f.1 ((splitSource).symm (x, 0))) := by
    have h := congrArg Prod.fst ((parts f).property ((splitSource).symm (x, 0)))
    simpa only [LinearEquiv.apply_symm_apply,
      GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv_fst] using h
  have ha (x : R ⊗[ℚ] A) :
      (parts f).1.2.1 x = prAway[X,T] (f.1 ((splitSource).symm (0, x))) := by
    have h := congrArg Prod.snd ((parts f).property ((splitSource).symm (0, x)))
    simpa only [LinearEquiv.apply_symm_apply,
      GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv_snd] using h
  change ((fun x => (parts f).1.1.1 x) '' (Dat.lattice : Set _),
    TameOrbit.mk U (fun x => (parts f).1.2.1 x)) = _
  rw [funext hp, funext ha]
  rfl

end Frame

section Hom

variable (Y : AbelianScheme S) (e : Hom0 X Y)

/-- The projected data commute with the rational Tate map of a homomorphism
in the isogeny category. -/
theorem projectedTateLocalData_hom (f : Af ⊗[ℚ] A → Tate.RationalFull X T) :
    projectedTateLocalData Dat U Y T (Tate.rationalHomMap T (fun _ => True) e ∘ f) =
      ((Tate.PrimeAdic.rationalHomMap T p e) '' (projectedTateLocalData Dat U X T f).1,
        TameOrbit.postcomp (Tate.rationalHomMap T (fun m => m.Coprime p) e)
          (projectedTateLocalData Dat U X T f).2) :=
  projectedTateLocalData_postcomp Dat U X Y T T f _ _ _
    (Tate.PrimeComparison.rationalFullToPrime_homMap T p e)
    (Tate.rationalRestrictAway_homMap T p e)

end Hom

section Path

variable {Ω Ω' : Type} [Field Ω] [Field Ω']
    {a : Spec (.of Ω) ⟶ S} {a' : Spec (.of Ω') ⟶ S}
    {ha : ∀ Y : Cover S, Finite (Fiber a Y)} {ha' : ∀ Y : Cover S, Finite (Fiber a' Y)}
    (htor : TorsionFiniteEtaleStatement.{0})
    (hu : ∀ m : Index (fun _ => True), IsUnit (m.val : Γ(S, ⊤)))
    (e : fiberFunctor a ha ≅ fiberFunctor a' ha')

local notation "primeHu" => fun k =>
  hu (TateTwist.Divisibility.primePowerIndex (fun _ => True) p (fun _ => trivial) k)
local notation "awayHu" => fun (k : Index (fun m => m.Coprime p)) => hu ⟨k.val, k.property.1, trivial⟩
local notation "trP" => Tate.PrimeAdic.rationalTransport htor X p primeHu e
local notation "trA" => Tate.rationalAwayTransport htor X p awayHu e
local notation "trF" => Tate.rationalFullTransport htor X hu e

/-- A finite étale path carries the projected data by prime and away path transport. -/
theorem projectedTateLocalData_path (f : Af ⊗[ℚ] A → Tate.RationalFull X (Over.mk a)) :
    projectedTateLocalData Dat U X (Over.mk a') (trF ∘ f) =
      ((trP) '' (projectedTateLocalData Dat U X (Over.mk a) f).1,
        TameOrbit.postcomp trA (projectedTateLocalData Dat U X (Over.mk a) f).2) :=
  projectedTateLocalData_postcomp Dat U X X (Over.mk a) (Over.mk a') f _ _ _
    (Tate.PrimeComparison.rationalFullToPrime_transport htor X p hu e)
    (Tate.rationalRestrictAway_transport htor X p hu e)

/-- Transport along a finite étale path identifies the two actual
integral Tate images at the prime. -/
theorem primeTateImage_path :
    (trP) '' (GroupScheme.Tate.PrimeAdic.integralImage X.toGrp (Over.mk a) p : Set _) =
      (GroupScheme.Tate.PrimeAdic.integralImage X.toGrp (Over.mk a') p : Set _) := by
  ext x
  constructor
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    exact ⟨Tate.PrimeAdic.transport htor X p primeHu e z,
      Tate.PrimeAdic.toRational_transport htor X p primeHu e z⟩
  · rintro ⟨z, rfl⟩
    let w := Tate.PrimeAdic.transport htor X p primeHu e.symm z
    refine ⟨Tate.PrimeAdic.toRational X (Over.mk a) p w, ⟨w, rfl⟩, ?_⟩
    have hw := Tate.PrimeAdic.toRational_transport htor X p primeHu e.symm z
    change (trP) (Tate.PrimeAdic.toRational X (Over.mk a) p w) =
      Tate.PrimeAdic.toRational X (Over.mk a') p z
    exact (congrArg (trP) hw).trans ((trP).apply_symm_apply _)

end Path

section BaseChange

variable (b : S' ⟶ S)

local notation "Y" => (AbelianScheme.baseChange b).obj X
local notation "Q" => (Over.map b).obj T'
local notation "bcP" => Tate.PrimeAdic.rationalBaseChange b X T' p
local notation "bcA" => Tate.rationalBaseChange b X T' (fun m => m.Coprime p)
local notation "bcF" => Tate.rationalBaseChange b X T' (fun _ => True)

private theorem primeBaseChange_extract (y : Tate.RationalFull Y T') :
    prₚ[X,Q] (bcF y) = bcP (prₚ[Y,T'] y) := by
  let G := X.toGrp
  let G' := (Y).toGrp
  let f := GroupScheme.Tate.PrimeComparison.rationalFullToPrime G Q p
  let f' := GroupScheme.Tate.PrimeComparison.rationalFullToPrime G' T' p
  change f (bcF y) = bcP (f' y)
  induction y using TensorProduct.inductionOn with
  | tmul c y =>
    change f (c ⊗ₜ[ℤ] GroupScheme.Tate.integralBaseChange b G T' (fun _ => True) y) =
      bcP (f' (c ⊗ₜ[ℤ] y))
    exact (GroupScheme.Tate.PrimeComparison.rationalFullToPrime_tmul G Q p c _).trans
      (congrArg (bcP)
        (GroupScheme.Tate.PrimeComparison.rationalFullToPrime_tmul G' T' p c y)).symm
  | add y z hy hz => simp only [map_add, hy, hz]

/-- The two projected Tate data commute with the actual base change map. -/
theorem projectedTateLocalData_baseChange (f : Af ⊗[ℚ] A → Tate.RationalFull Y T') :
    projectedTateLocalData Dat U X Q (bcF ∘ f) =
      ((bcP) '' (projectedTateLocalData Dat U Y T' f).1,
        TameOrbit.postcomp bcA (projectedTateLocalData Dat U Y T' f).2) :=
  projectedTateLocalData_postcomp Dat U Y X T' Q f _ _ _ (primeBaseChange_extract X T' b)
    (fun x => (GroupScheme.Tate.rationalBaseChange_restrictAway b X.toGrp T' p x).symm)

/-- The prime-adic comparison of base change identifies the two actual
integral Tate images. -/
theorem primeTateImage_baseChange :
    (bcP) '' (GroupScheme.Tate.PrimeAdic.integralImage (Y).toGrp T' p : Set _) =
      (GroupScheme.Tate.PrimeAdic.integralImage X.toGrp Q p : Set _) := by
  let e := Tate.PrimeAdic.integralBaseChange b X T' p
  ext x
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨e z, rfl⟩
  · rintro ⟨z, rfl⟩
    refine ⟨Tate.PrimeAdic.toRational Y T' p (e.symm z), ⟨e.symm z, rfl⟩, ?_⟩
    exact congrArg (Tate.PrimeAdic.toRational X Q p) (e.apply_symm_apply z)

end BaseChange

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
