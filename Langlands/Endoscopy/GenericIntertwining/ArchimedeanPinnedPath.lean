import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSpectralProducts
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitFrame
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRelativeIntegral
import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightPathProof

/-! # Pinned classical paths on the matrix groups -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive ClassicalTits ClassicalWeight LiftScalar ArchimedeanFactors
open SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped _root_.Matrix Classical NNReal

universe v d

variable {n : ℕ} {κ : Kind} {K E : Type*} [RCLike K] [RCLike E]
  [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {S U V : ParabolicPair R}

/-- Pinned representatives of a composable pair and its composite, with their
matrix parabolics and coordinates. -/
structure PinnedPath (L M N : Levi κ n) (p q : Signed n) (F : Frame κ n E G)
    (a : WeylLift S U) (b : WeylLift U V) (w : WeylLift S V) where
  root : RootModel L S
  shape : RootModel.SplitShape L S
  middle : AtLevel M U
  last : AtLevel N V
  hL : L.Standard
  hM : M.Standard
  hN : N.Standard
  hp : L.Relative M p
  hq : M.Relative N q
  frame : SplitFrame R F
  sourceBasis : frame.Respects L
  middleBasis : frame.Respects M
  targetBasis : frame.Respects N
  ha : a.rep ∈ R.maximalCompact
  hb : b.rep ∈ R.maximalCompact
  hw : w.rep ∈ R.maximalCompact
  readA : F.read a.rep = matrix κ E p
  readB : F.read b.rep = matrix κ E q
  readW : F.read w.rep = matrix κ E (q.comp p)

namespace PinnedPath

variable {L M N : Levi κ n} {p q : Signed n} {F : Frame κ n E G}
  {a : WeylLift S U} {b : WeylLift U V} {w : WeylLift S V}
  (Z : PinnedPath L M N p q F a b w)

/-- A simultaneous description of the weight and folded paths. -/
structure Paths (L M N : Levi κ n) (p q : Signed n) where
  P : Path (Weight n)
  x : L.splitCenter
  c : Weight n → L.splitCenter
  weights : ClassicalWeight.Realizes L M N p q P x c
  A : Path (Lattice n)
  T : Path (Lattice n)
  folded : ClassicalFold.Realizes L M N p q A T

def paths : Paths L M N p q := Classical.choice <| by
  obtain ⟨P, x, c, hP⟩ := classicalWeightPath κ n L M N Z.hL Z.hM Z.hN p q Z.hp Z.hq
  obtain ⟨A, T, hT⟩ := classicalFold κ n L M N Z.hL Z.hM Z.hN p q Z.hp Z.hq
  exact ⟨P, x, c, hP, A, T, hT⟩

variable (H : Paths L M N p q)

include Z H

theorem acts_first : ActsOnCenter L p (R.toUnits a.rep).val :=
  Z.frame.acts Z.sourceBasis Z.middleBasis Z.hp.1
    (fun y => (H.weights.step₁.center y).mpr) Z.readA

theorem acts_second : ActsOnCenter M q (R.toUnits b.rep).val :=
  Z.frame.acts Z.middleBasis Z.targetBasis Z.hq.1
    (fun y => (H.weights.step₂.center y).mpr) Z.readB

theorem acts_direct : ActsOnCenter L (q.comp p) (R.toUnits w.rep).val := by
  refine Z.frame.acts Z.sourceBasis Z.targetBasis (Coroot.valid_comp Z.hp.1 Z.hq.1) ?_ Z.readW
  intro y hy
  rwa [Coroot.act_comp, H.weights.step₂.center, H.weights.step₁.center]

variable (e : ℝˣ)

def grading : RelativeGrading (atLift a Z.ha) ((atLift a Z.ha).follow b Z.hb) H.P :=
  Z.root.levelGrading Z.middle Z.last H.weights Z.hL Z.hM Z.hN Z.ha Z.hb
    (Z.acts_first H) (Z.acts_second H) e

def shift : S.ComplexDual → Weight n →+ ℂ := (Z.root.spans Z.shape).shift e

variable (lam : Lattice n → ℂˣ) (B : Weight n → WallBlock) (Y : RootBases S)
  {r : ℝ≥0} (hr : r ≠ 0)

local notation "D" => Z.grading H e
local notation "Ξ" => RelativeGrading.spectrum D B
local notation "C" => RelativeGrading.constants D L lam

theorem products :
    SpectralProducts H.P H.T lam B (Z.shift e)
      ((Ξ).pinnedAt C Y hr a Z.ha) ((Ξ).pinnedAfter C Y hr a Z.ha b Z.hb)
      ((Ξ).pinnedAt C Y hr w Z.hw) :=
  Z.root.spectral_products Z.shape Z.middle Z.last H.weights H.folded Z.hL Z.hM Z.hN
    Z.hp Z.hq Z.ha Z.hb Z.hw (Z.acts_first H) (Z.acts_second H) (Z.acts_direct H) e lam B Y hr

theorem axis (ν : S.ComplexDual) (i : CompactLabel S)
    {β : Weight n} (hβ : β ∈ H.P.support) :
    (((D).degree β).val : ℂ) * i.lift.parameter ν ((Ξ).axisAt i ((D).weights.dir β)) =
      Z.shift e ν β :=
  Z.root.spectral_axis Z.shape Z.middle Z.last H.weights Z.hL Z.hM Z.hN Z.ha Z.hb
    (Z.acts_first H) (Z.acts_second H) e B ν i hβ

theorem unit {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hc : Y.CartanPaired)
    (tests : (Ξ).WallTests Y r σ) :
    ((Ξ).pinnedAt C Y hr (unitLift S) (baseLabel S).compact).Normalizes
      (MeromorphicFamily.unitFamily σ 0) :=
  (Ξ).pinnedAt_unit C Y hr hi hu hc ((D).axes _) tests

open Langlands.Weil.Archimedean ClassicalAdjoint RelativeGrading

variable {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hc : Y.CartanPaired)

include hi hu hc

section Real

variable {t : Twist} (ht : t.Fits L) (φ : ClassicalAdjoint.Parameter L t component)
  (hφ : φ.Bounded) (u : ℝˣ) (m : ℝ≥0) (hm : 0 < m)

local notation "𝒲" => realBlocks H.P Z.hL (le_of_eq H.weights.first) ht φ hφ u m hm
local notation "𝒟" => RelativeGrading.spectrum (Z.grading H 1) (𝒲)
local notation "λ₀" => RelativeGrading.constants (Z.grading H 1) L (realLambda L u m hm)
local notation "I₁" => RootSpectrum.pinnedAt (𝒟) λ₀ Y hr a Z.ha
local notation "I₂" => RootSpectrum.pinnedAfter (𝒟) λ₀ Y hr a Z.ha b Z.hb
local notation "I₃" => RootSpectrum.pinnedAt (𝒟) λ₀ Y hr w Z.hw

theorem real_product (hs : (m : ℝ) ^ 2 = |(u : ℝ)|)
    (tests : (𝒟).WallTests Y r σ) (hact : BlockAction F σ L φ.realBlockSign) :
    IntegralData.ProductLaw σ I₁ I₂ I₃ ∧
      SpectralProducts H.P H.T (realLambda L u m hm) (𝒲) (Z.shift 1) I₁ I₂ I₃ :=
  ⟨RelativeGrading.real_product Z.hL Z.hM Z.hN Z.hp Z.hq H.weights Z.ha Z.hb Z.hw
    (Z.grading H 1) Y hr hc hi hu F Z.frame.faithful Z.readA Z.readB Z.readW
    ht φ hφ u m hm hs tests hact, Z.products H 1 _ _ Y hr⟩

end Real

section Complex

/-- Degree in the normalized complex absolute value. -/
def complexDegree : ℝˣ := Units.mk0 2 (by norm_num)

variable (ht : Twist.split.Fits L)
  (φ : ClassicalAdjoint.Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ))
  (hφ : φ.Bounded) (u : ℂˣ) (m : ℝ≥0) (hm : 0 < m)

local notation "𝒲" => complexBlocks H.P Z.hL (le_of_eq H.weights.first) ht φ hφ u m hm
local notation "𝒟" => RelativeGrading.spectrum (Z.grading H complexDegree) (𝒲)
local notation "I₁" => RootSpectrum.pinnedAt (𝒟) 1 Y hr a Z.ha
local notation "I₂" => RootSpectrum.pinnedAfter (𝒟) 1 Y hr a Z.ha b Z.hb
local notation "I₃" => RootSpectrum.pinnedAt (𝒟) 1 Y hr w Z.hw

theorem complex_product (hs : (m : ℝ) = ‖(u : ℂ)‖)
    (tests : (𝒟).WallTests Y r σ)
    (hact : BlockAction F σ L (fun i => (φ.blockMatrix i (-1)).det)) :
    IntegralData.ProductLaw σ I₁ I₂ I₃ ∧
      SpectralProducts H.P H.T (fun _ => 1) (𝒲) (Z.shift complexDegree) I₁ I₂ I₃ := by
  refine ⟨RelativeGrading.complex_product Z.hL Z.hM Z.hN Z.hp Z.hq H.weights Z.ha Z.hb Z.hw
    (Z.grading H complexDegree) Y hr hc hi hu F Z.frame.faithful Z.readA Z.readB Z.readW
    ht φ hφ u m hm hs tests hact, ?_⟩
  have he := Z.products H complexDegree (fun _ => 1) (𝒲) Y hr
  rw [(Z.grading H complexDegree).constants_one L] at he
  exact he

end Complex

end PinnedPath
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
