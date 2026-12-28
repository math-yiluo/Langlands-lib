import Langlands.Stabilization.Ordinary.Spectral.PadicBlock
import Langlands.Stabilization.Ordinary.Spectral.PadicOrigin
import Langlands.Representation.Character.WeightedTest
import Langlands.Stabilization.Local.WeightedCharacters.CompactComparisonProof

/-! Tempered height coefficients and the diagonal of the invariant recursion. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 240000

open MeasureTheory Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open Langlands.HarmonicAnalysis Langlands.Stabilization.Local Langlands.Stabilization.Local.Spectral
open Langlands.Stabilization.Local.Weighted Langlands.Stabilization.Local.WeightedPadic
open Langlands.Stabilization.Local.WeightedCharacters
open scoped Classical CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

namespace Langlands.Stabilization.Ordinary.Spectral.PadicCharacters

universe p q s u v w r i b e z j d

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {M : SourceSpace F} {n : ℕ} (P : PadicCharacters.{p} M n)

/-- Fix a linear representative for the compact class cut out at `y`.
Independence on the detected coordinates is proved below. -/
def atHeight (y : HeightImage M.α) : (sourceChart M).almost.Q →ₗ[ℂ] (Fin n → ℂ) :=
  (LinearMap.pi P.trace).comp ((CompactSystem.representative M.tests).comp
    ((sourceChart M).component y))

variable {P} [CharZero F] {J : Type q} (A : P.Rows J)

namespace Rows

def stableHeight (t : J) (y : HeightImage M.α) : (sourceChart M).almost.Q →ₗ[ℂ] ℂ :=
  (A.stable t).comp ((A.datum t).transfer.comp ((sourceChart M).component y))

/-- The row transform on the chosen representatives is the stable evaluation
on the transferred height component. -/
theorem transform_height (t : J) (y : HeightImage M.α) (x : (sourceChart M).almost.Q) :
    A.transform t (P.atHeight y x) = A.stableHeight t y x := by
  let b : M.tests.Q := (sourceChart M).component y x
  have hb : M.tests.classOf (CompactSystem.representative M.tests b) = b :=
    DFunLike.congr_fun (M.tests.classOf.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr M.tests.kernel.mkQ_surjective)).choose_spec b
  exact (A.match_test t (CompactSystem.representative M.tests b)).trans
    (congrArg (fun q => A.stable t ((A.datum t).transfer q)) hb)

variable {A} {c : J →₀ ℂ} {a : Fin n}

theorem atHeight_eq (hc : A.Inverts a c) (y : HeightImage M.α)
    (f : (twistedHeight M.α).ac) :
    P.atHeight y ((sourceChart M).almost.classOf f) a =
      P.trace a ((twistedHeight M.α).slice y f) := by
  rw [← A.recover hc (P.atHeight y ((sourceChart M).almost.classOf f)),
    ← hc ((twistedHeight M.α).slice y f)]
  exact Finset.sum_congr rfl fun t _ =>
    congrArg (c t * ·) (A.transform_height t y ((sourceChart M).almost.classOf f))

section Rational

variable {X : SourceSpace F} {L : SourceLevi X M}
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {e : HeightImage M.α ≃+ Λ} {R : Finset B} {S : Submodule ℝ B}
    (C : RationalChambers L e R S) {τ : TemperedOmega.{p} M}
    {WJ : RationalFamily.{p} X M Λ} {Φ : PhiMap X M}

/-- The detected coordinate of the ordinary Levi map is the Fourier coefficient
of the untwisted trace, on the projected slice of the almost compact test. -/
theorem rational_height (hc : A.Inverts a c) (O : PadicOrigin L τ)
    (iso : (P.π a).representation.Equiv τ.π.representation)
    (hJ : C.IsWeightedFamily WJ) (σ : Measure (RealTorus Λ))
    (hΦ : IsRationalPhi L e σ WJ Φ) :
    ∃ T D W, SameRestriction C.baseChart e τ T ∧ Induces C.baseChart e τ T D ∧
      C.IsWeight τ W ∧ ∀ y f, P.atHeight y (Φ f) a = ordinaryCoefficient C τ D W σ y
        ((twistedHeight X.α).slice (leviHeight L.L y) f) := by
  obtain ⟨T,D,W,hT,hD,hW,h⟩ := O.ordinary_family C hJ
  refine ⟨T,D,W,hT,hD,hW,fun y f => ?_⟩
  have ht : P.trace a = τ.trace := by
    change P.trace a = BaseChange.twistedDistribution M.D.dg τ.π.representation
      τ.admissible τ.A.toLinearMap
    rw [O.action]
    exact (Langlands.Character.distribution_eq_of_equiv M.D.dg (P.admissible a)
      τ.admissible iso).trans (BaseChange.twistedDistribution_one _ _ _).symm
  obtain ⟨φ,hφ⟩ := (sourceChart M).almost.kernel.mkQ_surjective (Φ f)
  change (sourceChart M).almost.classOf φ = Φ f at hφ
  rw [← hφ, atHeight_eq hc, ht, hΦ f φ hφ τ y, h]

end Rational
end Rows

section Interval

variable {I : Type s} [PartialOrder I] [Fintype I] [OrderTop I]
    {B : I → Tests.{u,v}} (C : CompactSystem B) (m : I)
    (Z : (B m).Q →ₗ[ℂ] (sourceChart M).almost.Q) (y : HeightImage M.α)

omit [OrderTop I] in
private theorem diagonal (T : (B m).Q →ₗ[ℂ] (Fin n → ℂ)) :
    C.Recursion (fun g => T.comp (C.cφ m g)) (Pi.single m T) := by
  apply ((CompactSystem.compactThetaStatement.{u,v,s,0,0} C _).1 _).mpr
  intro g f
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, LinearMap.comp_apply]
  · intro l _ hl
    rw [Pi.single_eq_of_ne hl, LinearMap.zero_apply]

variable (P) in
/-- Ordinary Levi maps evaluated at the inducing height, with the invariant
recursion derived simultaneously on all coordinates. -/
def temperedBlock : PadicBlock.{u,v,s} n where
  Λ := I
  B := B
  C := C
  weighted g := ((P.atHeight y).comp Z).comp (C.cφ m g)
  recursion := by
    have h := diagonal C m ((P.atHeight y).comp Z)
    rw [← eq_compactTheta h]
    exact h

omit [CharZero F] in
variable (P) in
theorem invariant_row :
    C.compactTheta (P.temperedBlock C m Z y).weighted = Pi.single m ((P.atHeight y).comp Z) :=
  (eq_compactTheta (diagonal C m ((P.atHeight y).comp Z))).symm

omit [CharZero F] in
variable (P) in
theorem proper_zero (hm : (⊤ : I) ≠ m) (x : (B ⊤).Q) :
    (P.temperedBlock C m Z y).invariant x = 0 := by
  change C.compactTheta (P.temperedBlock C m Z y).weighted ⊤ x = 0
  rw [P.invariant_row, Pi.single_eq_of_ne hm, LinearMap.zero_apply]

omit [CharZero F] in
variable (P) in
theorem diagonal_eq (x : (B m).Q) :
    C.compactTheta (P.temperedBlock C m Z y).weighted m x = P.atHeight y (Z x) := by
  rw [P.invariant_row, Pi.single_eq_same, LinearMap.comp_apply]

/-- For a change of Levi tests, it suffices to compare the bottom ordinary maps
on orbital classes. The spectral matching is then automatic. -/
def Rows.change (t : J) (K : PadicInvariant.{u,v,w,r,i,b,e,z,j,d} F)
    (Z' : (K.H.B K.H.m).Q →ₗ[ℂ] (sourceChart M).almost.Q)
    (tests : ∀ g l, (B g).Test →ₗ[ℂ] (K.H.B l).Test)
    (classes : ∀ g l, (B g).Q →ₗ[ℂ] (K.H.B l).Q)
    (commutes : C.MatrixChange K.H.D.ordinary classes tests)
    (hd : (A.datum t).pair.rows.Determines)
    (bottom : ∀ x, Z' (classes m K.H.m x) = Z x)
    (off : ∀ l, l ≠ m → ∀ x, Z' (classes l K.H.m x) = 0)
    (leading : ∀ l f, K.J l f = A.stableHeight t y (Z' (K.H.D.ordinary.cφ K.H.m l f))) :
    PadicBlock.Change A (P.temperedBlock C m Z y) t K where
  tests := tests
  classes := classes
  commutes := commutes
  determines := hd
  matching := by
    change ∀ (g : I) (f : (B g).Test),
      A.Matches t (P.atHeight y (Z (C.cφ m g f))) (∑ l, K.J l (tests g l f))
    intro g f
    apply (A.matches_iff t hd _ _).mpr
    have hm := congrArg Z' (commutes g K.H.m f)
    rw [map_sum, Finset.sum_eq_single_of_mem m (Finset.mem_univ _), bottom, map_sum] at hm
    · rw [A.transform_height, hm, map_sum]
      exact Finset.sum_congr rfl fun l _ => (leading l _).symm
    · exact fun l _ hl => off l hl _

end Interval
end Langlands.Stabilization.Ordinary.Spectral.PadicCharacters
