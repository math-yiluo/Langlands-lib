import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassicalSpectrum

/-! # Normalized smooth integrals for a classical wall grading -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Langlands.Analysis.Meromorphic MeasureTheory Set
open scoped Classical NNReal Manifold _root_.Topology

namespace Langlands.Endoscopy.GenericIntertwining

open SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S U V : ParabolicPair R} {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  {a : WeylLift S U} {b : WeylLift U V} {w : WeylLift S V}

namespace SmoothModel.RootSpectrum

variable (D : RootSpectrum S) (q : Module.Dual ℝ S.splitPart → ℂˣ)
  (B : RootBases S) {r : ℝ≥0} (hr : r ≠ 0)

theorem pinnedScalar_mero (i j : CompactLabel S) : IsMeromorphicOn 𝓘(ℂ, i.pair.ComplexDual)
    (directionMultiplier (D.pinnedFactor q) i j) (D.multiplier.domain i j) := by
  rw [← D.correction_mul]
  simpa only [univ_inter] using (D.correction_entire q i j).mul (D.multiplier.mero i j)

/-- The pinned integral for a single lift from the initial chamber. -/
def pinnedAt (a : WeylLift S U) (ha : a.rep ∈ R.maximalCompact) : a.IntegralData :=
  IntegralData.ofRoot B hr a a (D.pinnedScalar_mero q (baseLabel S) (atLift a ha))

/-- The second lift uses the same original spectrum in transported coordinates. -/
def pinnedAfter (a : WeylLift S U) (ha : a.rep ∈ R.maximalCompact)
    (b : WeylLift U V) (hb : b.rep ∈ R.maximalCompact) : b.IntegralData :=
  IntegralData.ofRoot B hr (a.inverseLift.ratio b) b
    (D.pinnedScalar_mero q (atLift a ha) ((atLift a ha).follow b hb))

variable (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hc : B.CartanPaired)
  (ht : D.TraceAxes) (tests : D.WallTests B r σ)

include hi hu hc ht tests

theorem pinnedAt_unit : (D.pinnedAt q B hr (unitLift S) (baseLabel S).compact).Normalizes
    (MeromorphicFamily.unitFamily σ 0) := by
  refine D.normalizes_unit B hr hi hu hc ht tests ?_
  have he : directionMultiplier (D.pinnedFactor q) (baseLabel S) (baseLabel S) =
      (fun _ : S.ComplexDual => (1 : ℂ)) := by
    funext t
    rw [directionMultiplier, (labeling S).crossings_empty _ _ rfl, Finset.prod_empty]
  rw [← he]
  exact IntegralData.matches_self _

theorem pinnedAt_product (ha : a.rep ∈ R.maximalCompact) (hb : b.rep ∈ R.maximalCompact)
    (hw : w.rep ∈ R.maximalCompact) (z : S.zeroLeviSubgroup)
    (hz : w.rep = b.rep * a.rep * (z : G)) (s : ℂˣ)
    (hs : ∀ v : σ.Space, σ.action z⁻¹ v = (s : ℂ) • v)
    (hsc : D.ReturnScales (baseLabel S) (atLift a ha) ((atLift a ha).follow b hb))
    (he : D.returnScalar q (baseLabel S) (atLift a ha) ((atLift a ha).follow b hb) = s) :
    IntegralData.ProductLaw σ (D.pinnedAt q B hr a ha) (D.pinnedAfter q B hr a ha b hb)
      (D.pinnedAt q B hr w hw) := by
  have hrep : w.rep = (a.inverseLift.ratio b).rep * (z : G) := by
    change w.rep = b.rep * a.rep⁻¹⁻¹ * (z : G)
    rwa [inv_inv]
  exact D.pinnedIntegralProduct q B hr hi hu hc ht tests ha hb hw ⟨z, hrep, s, hs⟩
    (IntegralData.matches_self _) (IntegralData.matches_self _) (IntegralData.matches_self _) hsc he

end SmoothModel.RootSpectrum

open Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean
open LiftScalar ClassicalTits ClassicalWeight ClassicalFold

namespace ArchimedeanClassical.WallGrading

variable {n : ℕ} {κ : Kind} {L M N : Levi κ n} {p q : Signed n}
  {P : Path (Weight n)} {x : L.splitCenter} {c : Weight n → L.splitCenter}
  {A T : Path (Lattice n)} (hL : L.Standard)
  (hP : ClassicalWeight.Realizes L M N p q P x c) (hT : ClassicalFold.Realizes L M N p q A T)
  (ha : a.rep ∈ R.maximalCompact) (hb : b.rep ∈ R.maximalCompact)
  (hw : w.rep ∈ R.maximalCompact) (z : S.zeroLeviSubgroup) (hz : w.rep = b.rep * a.rep * (z : G))
  (D : WallGrading (atLift a ha) ((atLift a ha).follow b hb) P T)
  (B : RootBases S) {r : ℝ≥0} (hr : r ≠ 0) (hc : B.CartanPaired)
  (hi : σ.IsIrreducible) (hu : σ.IsUnitary)

include hL hP hT hz hc hi hu

section Real

variable (J : Parameter RealWeil.j component L P)
  (hJ : ∀ β, (J.V β).val.HasRelativelyCompactImage) (H : ∀ β, RealPresentation (J.V β))
  (t : ℝˣ) (m : ℝ≥0) (hm : 0 < m)

local notation "𝒟" => D.realSpectrum J hJ H t m hm
local notation "λ₀" => D.constants (realLambda L t m hm)

theorem real_product (hf : Form L) (hs : (m : ℝ) ^ 2 = |(t : ℝ)|)
    (tests : (𝒟).WallTests B r σ)
    (hact : ∀ v : σ.Space, σ.action z⁻¹ v = ((J.torus x.val).toMul : ℂ) • v) :
    IntegralData.ProductLaw σ ((𝒟).pinnedAt λ₀ B hr a ha) ((𝒟).pinnedAfter λ₀ B hr a ha b hb)
      ((𝒟).pinnedAt λ₀ B hr w hw) :=
  (𝒟).pinnedAt_product λ₀ B hr hi hu hc (D.real_axes J hJ H t m hm) tests ha hb hw z hz _ hact
    (D.real_scales J hJ H t m hm hs) (D.real_central J hJ H t m hm hL hf hP hT)

end Real

section Complex

variable (J : Parameter (-1 : ComplexWeil) 1 L P)
  (hJ : ∀ β, (J.V β).val.HasRelativelyCompactImage) (H : ∀ β, ComplexPresentation (J.V β))
  (t : ℂˣ) (m : ℝ≥0) (hm : 0 < m)

local notation "𝒟" => D.complexSpectrum J hJ H t m hm

theorem complex_product (hf : ∀ α, L.galois.act α = α) (hs : (m : ℝ) = ‖(t : ℂ)‖)
    (tests : (𝒟).WallTests B r σ)
    (hact : ∀ v : σ.Space, σ.action z⁻¹ v = ((J.torus x.val).toMul : ℂ) • v) :
    IntegralData.ProductLaw σ ((𝒟).pinnedAt 1 B hr a ha) ((𝒟).pinnedAfter 1 B hr a ha b hb)
      ((𝒟).pinnedAt 1 B hr w hw) :=
  (𝒟).pinnedAt_product 1 B hr hi hu hc (D.complex_axes J hJ H t m hm) tests ha hb hw z hz _ hact
    (D.complex_scales J hJ H t m hm hs) (D.complex_central J hJ H t m hm hL hf hP hT)

end Complex
end ArchimedeanClassical.WallGrading
end Langlands.Endoscopy.GenericIntertwining
