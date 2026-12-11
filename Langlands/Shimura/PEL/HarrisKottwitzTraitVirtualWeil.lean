import Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualHecke
import Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualPolarization
import Langlands.Shimura.PEL.RationalInput

/-! # The framed away multiplier of Harris trait virtual Frobenius -/

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.PEL Langlands.Shimura.PEL.KottwitzPointCount
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation.FixedTuple

section General

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {U W : TameLevel D p}
    {v : FinitePlacesAbove K (rationalPrimePlace p)}
    {RW : IntegralRepresentation Dat P hAway compatibility W} {a b : W ⟶ U} {m : ℕ}
    {y : traitGeometricBase v ⟶ RW.scheme}
    (t : FixedTuple RW a b (traitGeometricFrobenius v m) y)

local notation "c" => traitAwayPoint v
local notation "T" => Over.mk (c).hom
local notation "X₀" => t.representative.tuple
local notation "B₀" => (X₀).abelian
local notation "W₀" => (X₀).dualWitness
local notation "λ₀" => homPToHom0 p B₀ ((W₀).dual P) (X₀).polarization
local notation "q" => (t.traitFrobeniusMultiplier : ℚ)
local notation "Away" => (fun r : ℕ => Nat.Coprime r p)
local notation "Af" => PrimeToFiniteAdeles p
local notation "V" => Af ⊗[ℚ] A
local notation "ψ" => D.harrisHodgePELFormBaseChange C Af
local notation "σ" => D.toSecondKindInvolution.rationalInvolution

local instance : QuasiSeparatedSpace (traitGeometricBase v).obj.left :=
  inferInstanceAs (QuasiSeparatedSpace (Spec (.of (LocalResidueClosure v.1))))

/-- The virtual Frobenius action on the away Tate module scales the Weil form
by the rational polarization multiplier. -/
theorem traitFrobeniusAwayMap_weil (x y : (X₀).AwayTate c) :
    (X₀).awayWeil hAway compatibility c (t.traitFrobeniusAwayMap x) (t.traitFrobeniusAwayMap y) =
      q • (X₀).awayWeil hAway compatibility c x y := by
  let pair := rationalWeilAlongHom0BilinearMap P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability (W₀).hasDual (W₀).geometry
    (W₀).inverseBundle (W₀).evaluation compatibility T
  have hp := rationalWeilAlongHom0BilinearMap_pullback
    P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
    P.stability (W₀).hasDual (W₀).hasDual (W₀).geometry (W₀).geometry
    (W₀).inverseBundle (W₀).evaluation (W₀).inverseBundle (W₀).evaluation
    ((W₀).additivity P W₀) compatibility rationalWeilFunctoriality
    T Away t.traitFrobeniusIso.hom λ₀ x y
  simp only [awayWeil, awayAdelicWeilAlongHom0BilinearMap_apply, traitFrobeniusAwayMap]
  refine hp.trans ?_
  change pair ((W₀).rationalPullback P W₀ t.traitFrobeniusIso.hom λ₀) Away x y =
    q • pair λ₀ Away x y
  rw [t.traitFrobenius_polarization]
  dsimp only [pair]
  rw [rationalWeilAlongHom0BilinearMap_smul]

/-- Any away similitude representing the virtual Frobenius in a frame has
the diagonal image of its rational multiplier. -/
theorem traitFrobeniusAway_multiplier (η : (X₀).AwayFrame hAway compatibility c)
    (δ : (σ).PrimeToPoints p)
    (hδ : ∀ x : V, t.traitFrobeniusAwayMap (η.1 x) = η.1 (x * (δ.val.1 : V))) :
    AlgebraInvolution.Points.multiplier σ Af δ =
      Units.map (algebraMap ℚ Af).toMonoidHom t.traitFrobeniusMultiplier := by
  let : Nontrivial A := Module.nontrivial_of_finrank_pos (R := K) (by
    rw [D.dimension]
    exact pow_pos (Nat.zero_lt_one.trans D.rank_gt_one) _)
  let := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((T).left, ⊤) hAway
  obtain ⟨s, hs⟩ := η.2
  obtain ⟨x, y, hxy⟩ := Langlands.Algebra.bilinForm_baseChange_attains_one (R := Af)
    (D.harrisHodgePELForm C)
    (Langlands.Algebra.bilinForm_attains_one _ (D.harrisHodgePELForm_nondegenerate C))
  change ψ x y = 1 at hxy
  have hψ : ψ (x * (δ.val.1 : V)) (y * (δ.val.1 : V)) =
      (AlgebraInvolution.Points.multiplier σ Af δ : Af) * ψ x y :=
    (D.harrisHodgePELBaseChangeSimilitudesEquiv C Af (MulOpposite.op δ)).property x y
  have h := t.traitFrobeniusAwayMap_weil (η.1 x) (η.1 y)
  rw [hδ x, hδ y] at h
  change (X₀).awayWeil hAway compatibility c
    (η.1 (x * (δ.val.1 : V))) (η.1 (y * (δ.val.1 : V))) =
    q • (X₀).awayWeil hAway compatibility c (η.1 x) (η.1 y) at h
  rw [hs, hs, hψ, hxy, mul_one, ← TateTwist.Divisibility.primeToFiniteAdeleAction_diagonal] at h
  change s (AlgebraInvolution.Points.multiplier σ Af δ : Af) =
    (algebraMap ℚ Af q) • s 1 at h
  rw [← s.map_smul, smul_eq_mul, mul_one] at h
  exact Units.ext (s.injective h)

end General

section Hecke

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {U : TameLevel D p}
    {g : D.toSecondKindInvolution.rationalInvolution.PrimeToPoints p}
    {v : FinitePlacesAbove K (rationalPrimePlace p)}
    {RW : IntegralRepresentation Dat P hAway compatibility
      (CompactOpenLevel.heckeLevel U U (MulOpposite.op g⁻¹))}
    {m : ℕ} {y : traitGeometricBase v ⟶ RW.scheme}
    (t : FixedTuple RW
      (CompactOpenLevel.heckeLeft U U (MulOpposite.op g⁻¹))
      (CompactOpenLevel.heckeRight U U (MulOpposite.op g⁻¹))
      (traitGeometricFrobenius v m) y)
    (η : t.representative.tuple.AwayFrame hAway compatibility (traitAwayPoint v))
    (hη : t.representative.level.orbit (traitAwayPoint v) =
      TameOrbit.mk _ (fun x => η.1 x))

local notation "Af" => PrimeToFiniteAdeles p
local notation "V" => Af ⊗[ℚ] A
local notation "σ" => D.toSecondKindInvolution.rationalInvolution

/-- The ordinary away similitude of virtual Frobenius in a representative frame. -/
def traitFramedFrobenius : (σ).PrimeToPoints p :=
  Classical.choose (t.exists_traitFrobeniusAway_mem_doubleCoset η hη)

theorem traitFramedFrobenius_mem_doubleCoset :
    t.traitFramedFrobenius η hη ∈ DoubleCoset.doubleCoset g
      (CompactOpenLevel.inverseOpposite U).subgroup (CompactOpenLevel.inverseOpposite U).subgroup :=
  (Classical.choose_spec (t.exists_traitFrobeniusAway_mem_doubleCoset η hη)).1

theorem traitFramedFrobenius_apply (x : V) :
    t.traitFrobeniusAwayMap (η.1 x) = η.1 (x * ((t.traitFramedFrobenius η hη).val.1 : V)) :=
  (Classical.choose_spec (t.exists_traitFrobeniusAway_mem_doubleCoset η hη)).2 x

theorem traitFramedFrobenius_multiplier :
    AlgebraInvolution.Points.multiplier σ Af (t.traitFramedFrobenius η hη) =
      Units.map (algebraMap ℚ Af).toMonoidHom t.traitFrobeniusMultiplier :=
  t.traitFrobeniusAway_multiplier η _ (t.traitFramedFrobenius_apply η hη)

end Hecke

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation.FixedTuple
