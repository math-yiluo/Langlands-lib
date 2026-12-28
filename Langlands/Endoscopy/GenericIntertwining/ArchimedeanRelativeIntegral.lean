import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAdjointCompact
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAdjointSigns
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassicalIntegral
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRelativeGrading

/-! # Smooth products for a relative path of standard classical Levis -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical.RelativeGrading

open Langlands.RealReductive Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean
open LiftScalar ClassicalTits ClassicalWeight ClassicalFold ClassicalAdjoint ArchimedeanFactors
open SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped Classical NNReal

universe u v d l

variable {n : ℕ} {κ : Kind} {L M N : Levi κ n} {p q : Signed n}
  {P : Path (Weight n)} {x : L.splitCenter} {c : Weight n → L.splitCenter}
  (hL : L.Standard) (hM : M.Standard) (hN : N.Standard)
  (hp : L.Relative M p) (hq : M.Relative N q)
  (hP : ClassicalWeight.Realizes L M N p q P x c)

section Blocks

variable (P) (h₁ : P.P₁ ⊆ positiveWeights L)

/-- Weight blocks of the actual bounded parameter over the reals. -/
def realBlocks {t : Twist} (ht : t.Fits L) (φ : ClassicalAdjoint.Parameter L t component)
    (hφ : φ.Bounded) (u : ℝˣ) (m : ℝ≥0) (hm : 0 < m) (β : Weight n) : WallBlock :=
  let J := φ.toClassical hL ht component_square P h₁ RealWeil.j
  let hJ := φ.toClassical_compact component_square ht hL hφ P h₁ RealWeil.j
  .real u m hm (.ofCompact (J.realPresentationsOfCompact hJ β) (hJ β))

/-- Weight blocks of the actual bounded parameter over the complex numbers. -/
def complexBlocks (ht : Twist.split.Fits L)
    (φ : ClassicalAdjoint.Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ))
    (hφ : φ.Bounded) (u : ℂˣ) (m : ℝ≥0) (hm : 0 < m) (β : Weight n) : WallBlock :=
  let J := φ.toClassical hL ht (one_pow 2) P h₁ (-1 : ComplexWeil)
  let hJ := φ.toClassical_compact (one_pow 2) ht hL hφ P h₁ (-1 : ComplexWeil)
  .complex u m hm (.ofCompact (J.complexPresentationsOfCompact hJ β) (hJ β))

end Blocks

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S U V : ParabolicPair R} {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  {a : WeylLift S U} {b : WeylLift U V} {w : WeylLift S V}
  (ha : a.rep ∈ R.maximalCompact) (hb : b.rep ∈ R.maximalCompact)
  (hw : w.rep ∈ R.maximalCompact)
  (D : RelativeGrading (atLift a ha) ((atLift a ha).follow b hb) P)
  (B : RootBases S) {r : ℝ≥0} (hr : r ≠ 0) (hc : B.CartanPaired)
  (hi : σ.IsIrreducible) (hu : σ.IsUnitary)
  {K : Type l} [Field K] [CharZero K] (F : Frame κ n K G) (hf : F.Faithful)
  (ha' : F.read a.rep = matrix κ K p) (hb' : F.read b.rep = matrix κ K q)
  (hw' : F.read w.rep = matrix κ K (q.comp p))

include hM hN hp hq hc hi hu hf ha' hb' hw'

section Real

variable {t : Twist} (ht : t.Fits L) (φ : ClassicalAdjoint.Parameter L t component)
  (hφ : φ.Bounded) (u : ℝˣ) (m : ℝ≥0) (hm : 0 < m)

local notation "𝒲" => realBlocks P hL (le_of_eq hP.first) ht φ hφ u m hm
local notation "𝒟" => D.spectrum (𝒲)
local notation "λ₀" => D.constants L (realLambda L u m hm)

theorem real_product (hs : (m : ℝ) ^ 2 = |(u : ℝ)|)
    (tests : (𝒟).WallTests B r σ) (hact : BlockAction F σ L φ.realBlockSign) :
    IntegralData.ProductLaw σ ((𝒟).pinnedAt λ₀ B hr a ha) ((𝒟).pinnedAfter λ₀ B hr a ha b hb)
      ((𝒟).pinnedAt λ₀ B hr w hw) := by
  obtain ⟨A, T, hT⟩ := classicalFold κ n L M N hL hM hN p q hp hq
  have h₁ : P.P₁ ⊆ positiveWeights L := le_of_eq hP.first
  let J := φ.toClassical hL ht component_square P h₁ RealWeil.j
  let hJ := φ.toClassical_compact component_square ht hL hφ P h₁ RealWeil.j
  have hform : Form L := by
    cases t with
    | split => exact Or.inl ht
    | orthogonal => exact Or.inr (Or.inl ht)
    | unitary => exact Or.inr (Or.inr ht)
  obtain ⟨z, hz, hσ⟩ := hact.correction hf (τ := J.torus)
    (φ.toClassical_realBlockSign hL ht P h₁) hp.1 hq.1 hP.defect_eq ha' hb' hw'
  refine (𝒟).pinnedAt_product λ₀ B hr hi hu hc (D.axes _) tests ha hb hw z hz _ hσ
    (D.scales (𝒲) fun _ _ => hs) ?_
  refine (D.returnValue hP hT hL hM hN hp hq J (𝒲) (realLambda L u m hm) ?_).trans
    (J.real_returnValue_eq hL hform hP hT u m hm)
  intro β _
  rw [← FiniteRepresentation.determinantCharacter_eq (J.realPresentationsOfCompact hJ β).intertwiner,
    ArchimedeanDual.det_realModel]
  rfl

end Real

section Complex

variable (ht : Twist.split.Fits L)
  (φ : ClassicalAdjoint.Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ))
  (hφ : φ.Bounded) (u : ℂˣ) (m : ℝ≥0) (hm : 0 < m)

local notation "𝒲" => complexBlocks P hL (le_of_eq hP.first) ht φ hφ u m hm
local notation "𝒟" => D.spectrum (𝒲)

theorem complex_product (hs : (m : ℝ) = ‖(u : ℂ)‖)
    (tests : (𝒟).WallTests B r σ)
    (hact : BlockAction F σ L (fun i => (φ.blockMatrix i (-1)).det)) :
    IntegralData.ProductLaw σ ((𝒟).pinnedAt 1 B hr a ha) ((𝒟).pinnedAfter 1 B hr a ha b hb)
      ((𝒟).pinnedAt 1 B hr w hw) := by
  obtain ⟨A, T, hT⟩ := classicalFold κ n L M N hL hM hN p q hp hq
  have h₁ : P.P₁ ⊆ positiveWeights L := le_of_eq hP.first
  let J := φ.toClassical hL ht (one_pow 2) P h₁ (-1 : ComplexWeil)
  let hJ := φ.toClassical_compact (one_pow 2) ht hL hφ P h₁ (-1 : ComplexWeil)
  obtain ⟨z, hz, hσ⟩ := hact.correction hf (τ := J.torus)
    (φ.toClassical_blockDet hL ht (one_pow 2) P h₁ (-1 : ComplexWeil) (by decide))
    hp.1 hq.1 hP.defect_eq ha' hb' hw'
  refine (𝒟).pinnedAt_product 1 B hr hi hu hc (D.axes _) tests ha hb hw z hz _ hσ
    (D.scales (𝒲) fun _ _ => hs) ?_
  change (𝒟).returnScalar (fun _ => 1) _ _ _ = _
  rw [← D.constants_one L]
  refine (D.returnValue hP hT hL hM hN hp hq J (𝒲) (fun _ => 1) ?_).trans
    (J.complex_returnValue_eq hL ht hP hT)
  intro β _
  rw [← FiniteRepresentation.determinantCharacter_eq
      (J.complexPresentationsOfCompact hJ β).intertwiner, ArchimedeanDual.det_complexModel]
  rfl

end Complex
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical.RelativeGrading
