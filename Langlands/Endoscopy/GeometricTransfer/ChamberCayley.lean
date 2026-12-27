import Langlands.Endoscopy.GeometricTransfer.ChamberWallWords
import Langlands.Representation.RealReductive.InvariantIntegralJumpIdentityProof
import Langlands.Representation.RealReductive.InvariantIntegralJumpDerivative

/-! # Comparing derivative jumps by one reference invariant integral -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer

namespace RayJet

/-- A smooth nonflat reference germ dominates a positive power on the ray. -/
theorem lower_bound {g : ℝ → ℂ} (hg : ContDiffAt ℝ ∞ g 0) (hn : ∃ n, coeff g n ≠ 0) :
    ∃ (n : ℕ) (c : ℝ), 0 < c ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), c * t ^ n ≤ ‖g t‖ := by
  classical
  let n := Nat.find hn
  have hp : 0 < ‖coeff g n‖ := norm_pos_iff.mpr (Nat.find_spec hn)
  have he := leading hg n (fun k hk => not_ne_iff.mp (Nat.find_min hn hk))
  refine ⟨n, _, half_pos hp, ?_⟩
  filter_upwards [he.bound (half_pos hp), self_mem_nhdsWithin] with t ht hpos
  change 0 < t at hpos
  have hl := norm_sub_norm_le (t ^ n • coeff g n) (g t)
  rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg (pow_pos hpos n).le] at hl
  rw [Real.norm_of_nonneg (pow_pos hpos n).le] at ht
  linarith

end RayJet

namespace ArchOrbital.Chamber.EllipticFamily
universe u v w
variable {A : ArchOrbital.{u,v,w}} {D : Type} {charts : D → A.Chamber}
  {B : EllipticFamily charts} {x : A.Q}

/-- Eliminate an unknown common multiplier from two jumps, using a bounded
reference jump and a nonflat reference value on the other Cartan. -/
theorem Word.cancel {f g a j : ℝ → ℂ} (h : B.Word x f) (hg : ContDiffAt ℝ ∞ g 0)
    (hn : ∃ n, RayJet.coeff g n ≠ 0) {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖a t‖ ≤ M)
    (he : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t * j t = a t * f t) : B.Word x j := by
  obtain ⟨n, c, hc, hl⟩ := RayJet.lower_bound hg hn
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ n * ‖a t / g t‖ ≤ M / c := by
    filter_upwards [hl, ha, self_mem_nhdsWithin] with t ht hu hp
    change 0 < t at hp
    have hpos := lt_of_lt_of_le (mul_pos hc (pow_pos hp n)) ht
    rw [norm_div, ← mul_div_assoc, div_le_div_iff₀ hpos hc, mul_right_comm, mul_comm _ (‖a t‖)]
    exact mul_le_mul hu ((mul_comm _ _).le.trans ht) (by positivity) hM
  refine (Word.mul (fun t => a t / g t) n (M/c) (by positivity) hb h).congr ?_
  filter_upwards [hl, he, self_mem_nhdsWithin] with t ht hu hp
  change 0 < t at hp
  have hne := norm_pos_iff.mp (lt_of_lt_of_le (mul_pos hc (pow_pos hp n)) ht)
  rw [div_mul_eq_mul_div, ← hu, mul_div_cancel_left₀ _ hne]

end ArchOrbital.Chamber.EllipticFamily

namespace Cayley
open Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
open Langlands.RealReductive.Jump MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open ArchOrbital.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w p q
variable {A : ArchOrbital.{u,v,w}} {D : Type} {charts : D → A.Chamber}
  (B : EllipticFamily charts) (x : A.Q)
  {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type q} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H H' : LieSubalgebra ℝ R.lieAlgebra}
  (hR : R.IsConnectedRealPoints) (hh' : R.IsThetaStableCartan H')
  {P' : Finset (H' →ₗ[ℝ] ℂ)} (hP' : R.IsCartanPositiveSystem H' P')
  (V' : R.cartanZeroLieAlgebra H') (a : R.cartanZeroLieAlgebra H →ₗ[ℝ] ℝ)
  (κ : R.cartanZeroLieAlgebra H →ₗ[ℝ] R.cartanZeroLieAlgebra H')

local notation "E" => R.cartanZeroLieAlgebra H
local notation "E'" => R.cartanZeroLieAlgebra H'
local notation "C'" => R.rhoCover H' P'
local notation "U'" => R.rhoCoverImaginaryRegularSet H' P'
local notation "Sm" => R.IsRhoCoverSmoothOn H' P' U'
local notation "W" => R.rhoCoverIteratedDerivative H' P'

include hR hh' hP' in
/-- Closure under the Cayley-transformed differential operators, evaluated
along an arbitrary path through the imaginary-regular locus. -/
theorem word_twist {z : ℝ → C'} (hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ U')
    {F : C' → ℂ} (hf : Sm F) (h : ∀ l : List E', B.Word x (fun t => W l F (z t)))
    (w : List E) : B.Word x (fun t => w.foldr (Langlands.RealReductive.Jump.twist V' a κ) F (z t)) := by
  suffices ∀ l : List E', B.Word x (fun t => W l (w.foldr (Langlands.RealReductive.Jump.twist V' a κ) F) (z t)) from this []
  induction w with
  | nil => exact h
  | cons y w ih =>
    have hs : Sm (w.foldr (Langlands.RealReductive.Jump.twist V' a κ) F) := by
      clear ih
      induction w with
      | nil => exact hf
      | cons _ _ hw =>
        exact smoothAdd hR hh' hP' (smoothD hR hh' hP' hw _) (smoothD hR hh' hP' hw _) _
    intro l
    refine ((ih (l ++ [κ y])).add ((ih (l ++ [V'])).const_mul (Complex.I * a y))).congr ?_
    filter_upwards [hz] with t ht
    symm
    simp only [rhoCoverIteratedDerivative, List.foldr_cons, List.foldr_append, List.foldr_nil]
    exact wordAdd hR hh' hP' l (smoothD hR hh' hP' hs (κ y)) (smoothD hR hh' hP' hs V') _ ht

variable {P : Finset (H →ₗ[ℝ] ℂ)}

/-- A fixed noncompact imaginary root and Cayley transform, with a moving
simple wall point and compatible quotient measures. -/
structure Wall (R : RealReductiveGroup 𝔸 G) (H H' : LieSubalgebra ℝ R.lieAlgebra)
    (P : Finset (H →ₗ[ℝ] ℂ)) (P' : Finset (H' →ₗ[ℝ] ℂ)) where
  connected : R.IsConnectedRealPoints
  cartan : R.IsThetaStableCartan H
  cartan' : R.IsThetaStableCartan H'
  pos : R.IsCartanPositiveSystem H P
  pos' : R.IsCartanPositiveSystem H' P'
  α : H →ₗ[ℝ] ℂ
  imaginary : R.IsNoncompactImaginaryCartanRoot H α
  T : R.cartanZeroLieAlgebra H
  Y : R.lieAlgebra
  V : R.lieAlgebra
  normal : (α (R.cartanZeroToCartan H T)).im = 1
  plane : R.IsNoncompactCartanRootPlane α Y V
  bracket : ⁅Y, V⁆ = (R.cartanZeroToCartan H T : R.lieAlgebra)
  split : R.cartanZeroLieAlgebra H'
  project : R.cartanZeroLieAlgebra H →ₗ[ℝ] R.cartanZeroLieAlgebra H'
  kernel : ∀ X : R.lieAlgebra, X ∈ H' ↔
    ∃ Z : H, α Z = 0 ∧ ∃ b : ℝ, X = (Z : R.lieAlgebra) + b • V
  vector : (split : 𝔸) = (V : 𝔸)
  formula : ∀ Z : R.cartanZeroLieAlgebra H,
    (project Z : 𝔸) = (Z : 𝔸) - (α (R.cartanZeroToCartan H Z)).im • (T : 𝔸)
  s : ℝ → R.rhoCover H P
  z : ℝ → R.rhoCover H' P'
  simple : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    ((R.cartanRootCharacter H α (s t : R.cartanSubgroup H × ℂˣ).1 : ℂˣ) : ℂ) = 1 ∧
    (∀ β ∈ P, β ≠ α → β ≠ -α →
      ((R.cartanRootCharacter H β (s t : R.cartanSubgroup H × ℂˣ).1 : ℂˣ) : ℂ) ≠ 1) ∧
    ((z t : R.cartanSubgroup H' × ℂˣ).1 : R.zeroGroup) =
      ((s t : R.cartanSubgroup H × ℂˣ).1 : R.zeroGroup) ∧
    z t ∈ R.rhoCoverImaginaryRegularSet H' P'
  d : R.IwasawaCoordinates
  μ : Measure R.zeroGroup
  [haar : μ.IsHaarMeasure]
  h : Measure (R.cartanSubgroup H)
  [haarH : h.IsHaarMeasure]
  [right : IsMulRightInvariant h]
  h' : Measure (R.cartanSubgroup H')
  [haarH' : h'.IsHaarMeasure]
  [right' : IsMulRightInvariant h']
  ν : Measure (LeftQuotient (R.cartanSubgroup H))
  ν' : Measure (LeftQuotient (R.cartanSubgroup H'))
  compatible : IsCompatible (R.cartanSubgroup H) μ h ν
  compatible' : IsCompatible (R.cartanSubgroup H') μ h' ν'

namespace Wall
attribute [local instance] haar haarH haarH' right right'
variable (L : Wall R H H' P P')

def axis : E →ₗ[ℝ] ℝ where
  toFun y := (L.α (R.cartanZeroToCartan H y)).im
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

structure Test where
  f : R.zeroGroup → ℂ
  schwartz : R.schwartzSpace L.d f
  extend : C' → ℂ
  smooth : Sm extend
  agrees : ∀ y ∈ R.rhoCoverRegularSet H' P', extend y = R.invariantIntegral H' P' L.ν' f y

/-- The difference of the positive and negative limits across the wall at
every sufficiently small positive parameter value. -/
def Trace (F : L.Test) (w : List E) (j : ℝ → ℂ) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ r l : ℂ, j t = r - l ∧
    let f := fun u : ℝ => R.rhoCoverExtend H P
      (R.rhoCoverIteratedDerivative H P w (R.invariantIntegral H P L.ν F.f))
      (R.rhoCoverCurve H P (L.s t : R.cartanSubgroup H × ℂˣ) (u • L.T))
    Tendsto f (𝓝[>] 0) (𝓝 r) ∧ Tendsto f (𝓝[<] 0) (𝓝 l)

set_option maxHeartbeats 1600000

/-- Comparison along the path, without any hypothesis on the variation of
the scalar in the invariant integral jump identity. -/
theorem cross (F G₀ : L.Test) (w : List E) {j b : ℝ → ℂ} (hj : L.Trace F w j)
    (hb : L.Trace G₀ [] b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), G₀.extend (L.z t) * j t =
      b t * w.foldr (Langlands.RealReductive.Jump.twist L.split L.axis L.project) F.extend (L.z t) := by
  filter_upwards [L.simple, hj, hb] with t ht h₁ h₂
  obtain ⟨hs, hβ, he, hr⟩ := ht
  obtain ⟨r, l, hj', h₁r, h₁l⟩ := h₁
  obtain ⟨r₀, l₀, hb', h₂r, h₂l⟩ := h₂
  obtain ⟨c, _, hc⟩ := invariantIntegralJumpIdentity 𝔸 G R L.connected H L.cartan
    L.α L.imaginary L.T L.Y L.V L.normal L.plane L.bracket H' L.split L.project
    L.kernel L.vector L.formula L.cartan' P L.pos (L.s t) hs hβ P' L.pos' (L.z t) he hr
    L.d L.μ L.h L.ν L.h' L.ν' L.compatible L.compatible'
  have hf := hc F.f F.schwartz F.extend F.smooth F.agrees w r l h₁r h₁l
  have hg : r₀ - l₀ = c * G₀.extend (L.z t) :=
    hc G₀.f G₀.schwartz G₀.extend G₀.smooth G₀.agrees [] r₀ l₀ h₂r h₂l
  rw [hj', hb', hg, hf, mul_left_comm, mul_assoc]
  rfl

/-- A bounded reference jump with nonflat transformed value suffices for
the directional estimate when the ordinary transformed derivatives are read
in outside charts. -/
theorem word (F G₀ : L.Test) (w : List E) {j b : ℝ → ℂ} (hj : L.Trace F w j)
    (hb : L.Trace G₀ [] b) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖b t‖ ≤ M)
    {g : ℝ → ℂ} (hg : ContDiffAt ℝ ∞ g 0) (hne : ∃ n, RayJet.coeff g n ≠ 0)
    (he : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t = G₀.extend (L.z t))
    (h : ∀ l : List E', B.Word x (fun t => W l F.extend (L.z t))) : B.Word x j := by
  have hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), L.z t ∈ U' := L.simple.mono fun _ ht => ht.2.2.2
  have hw := word_twist B x L.connected L.cartan' L.pos' L.split L.axis L.project hz F.smooth h w
  refine hw.cancel hg hne hM hbound ?_
  filter_upwards [he, L.cross F G₀ w hj hb] with t ht ht'
  rwa [ht]

end Wall
end Cayley
end Langlands.Endoscopy.GeometricTransfer
