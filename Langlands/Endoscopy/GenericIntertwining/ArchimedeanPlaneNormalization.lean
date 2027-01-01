import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPrincipalProduct
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAbsolutePlanes

/-! # The complex product from principal series and fixed root planes -/
noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Weil.Archimedean
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open ClassicalTits ClassicalWeight ClassicalAdjoint LiftScalar ArchimedeanFactors
open SmoothModel SmoothModel.Wall SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open ComplexClassical
open scoped _root_.Matrix Classical NNReal Pointwise

universe u v l r

namespace SmoothModel

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P S : ParabolicPair R} {A : ParabolicPair P.zeroLevi}
  {π : HilbertRepresentation.{v,l} G} {ρ : HilbertRepresentation.{v,r} G}

/-- An everywhere defined injective comparison gives a closed invariant graph. -/
def PrincipalGraph.ofEmbedding (R : RealReductiveGroup 𝔸 G) (e : π.Space →L[ℂ] ρ.Space)
    (he : ∀ g x, e (π.action g x) = ρ.action g (e x)) (hi : Function.Injective e) :
    PrincipalGraph R π ρ where
  space := e.toLinearMap.graph
  closed := isClosed_eq continuous_snd (e.continuous.comp continuous_fst)
  stable g x y h := by
    change y = e x at h
    change ρ.action g y = e (π.action g x)
    rw [h, he]
  left x h := hi ((show (0 : ρ.Space) = e x from h).symm.trans (map_zero e).symm)
  right y h := (show y = e 0 from h).trans (map_zero e)
  dom x _ := ⟨e x, rfl⟩

theorem PrincipalGraph.ofEquivalent (R : RealReductiveGroup 𝔸 G) (h : π.IsEquivalent ρ) :
    Nonempty (PrincipalGraph R π ρ) := by
  obtain ⟨e, he⟩ := h
  exact ⟨ofEmbedding R e.toContinuousLinearMap he e.injective⟩

/-- The outer bases obtained by restricting the fine split part through an
identity representative on a refinement. -/
def RootBases.outerAlong (B : RootBases S) {f : WeylLift (P.refinement A) S} (hf : f.rep = 1) :
    RootBases P :=
  B.coarsen (le_trans (show P.splitPart ≤ (P.refinement A).splitPart from le_sup_right)
    (split_le_of_one hf))

end SmoothModel

namespace ArchimedeanClassical.PinnedPath

open RelativeGrading

variable {n : ℕ} {κ : Kind} {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) ℂ)]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) ℂ) G}
  {P Q U S T V : ParabolicPair R} {A : ParabolicPair P.zeroLevi}
  {L M N C C' C'' : Levi κ n} {p q p' q' : Signed n} {F F₁ : Frame κ n ℂ G}
  {a : WeylLift P Q} {b : WeylLift Q U} {w : WeylLift P U}
  {a₁ : WeylLift S T} {b₁ : WeylLift T V} {w₁ : WeylLift S V}
  (Z : PinnedPath C C' C'' p q F a b w) (J : Paths C C' C'' p q)
  (Z₁ : PinnedPath L M N p' q' F₁ a₁ b₁ w₁) (H : Paths L M N p' q')
  (h : L.splitCenter = ⊤) (ht : Twist.split.Fits L) (htC : Twist.split.Fits C)
  (d : Fin n → ComplexCharacterData) (hu : IsUnitary (dataCharacter d))
  (u : ℂˣ) (m : ℝ≥0) (hm : 0 < m) {f : WeylLift (P.refinement A) S}
  {B : RootBases S} {σ : HilbertRepresentation.{v,l} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,r} A.zeroLeviSubgroup}

set_option maxHeartbeats 1200000 in
/-- An inner comparison and fixed absolute planes suffice for the simultaneous
principal data over all outer chambers. -/
def ComplexPrincipal.ofPlanes (h : L.splitCenter = ⊤) (hf : f.rep = 1)
    (hd : RootModel.EvenEntries L R) (hc : Z₁.root.ComplexPlanes F₁ B)
    (ht : τ.IsUnitary) (hi : τ.IsIrreducible)
    (g : PrincipalGraph P.zeroLevi σ (A.normalizedInduction τ (torusExponent A d)))
    (hs : ∀ z : ℂˣ, ‖z.val‖ = 1 → TorusAction F₁ (P.refinementCoefficient A τ) L z
      (fun i => ((d i).character z : ℂ))) : ComplexPrincipal Z₁ d f (B.outerAlong hf) σ where
  identity := hf
  even := hd
  τ := τ
  unitary := ht
  irreducible := hi
  graph := g
  circle := hs
  bases X := B.coarsen (split_le_of_one (a := f.refinementAt X) hf)
  vectors X := by
    rw [RootBases.outerAlong, RootBases.range_vector_coarsen, RootBases.range_vector_coarsen]
  charts X := hc.charts Z₁.hL h (f := f.refinementAt X) hf (B.range_vector_coarsen _)

variable (hf : f.rep = 1)
local notation "g" => SplitMatrices.along hf Z₁.root.matrices
local notation "hg" => SplitMatrices.Spans.along hf (Z₁.root.spans Z₁.shape)
local notation "φ" => torusAdjoint C (dataCharacter d)
local notation "φ₀" => torusAdjoint C (dataCharacter (Z.centeredData d))
local notation "hu₀" => centeredData_unitary Z d g h hg hu
local notation "W" => complexBlocks J.P Z.hL (le_of_eq J.weights.first) htC
  φ (torusAdjoint_bounded C hu) u m hm
local notation "W₀" => complexBlocks J.P Z.hL (le_of_eq J.weights.first) htC
  φ₀ (torusAdjoint_bounded C hu₀) u m hm
local notation "𝒟" => RelativeGrading.spectrum (Z.grading J complexDegree) (W₀)
local notation "hr" => ne_of_gt (RootSpectrum.complexLebesgueScale_pos u)
local notation "I₁" => RootSpectrum.pinnedAt (𝒟) 1 (B.outerAlong hf) hr a Z.ha
local notation "I₂" => RootSpectrum.pinnedAfter (𝒟) 1 (B.outerAlong hf) hr a Z.ha b Z.hb
local notation "I₃" => RootSpectrum.pinnedAt (𝒟) 1 (B.outerAlong hf) hr w Z.hw

include H ht in
set_option maxHeartbeats 2000000 in
theorem complex_planes_normalized (hd : RootModel.EvenEntries L R)
    (hc : Z₁.root.ComplexPlanes F₁ B) (hb : B.CartanPaired)
    (htu : τ.IsUnitary) (hti : τ.IsIrreducible)
    (he : σ.IsEquivalent (A.normalizedInduction τ (torusExponent A d)))
    (hs : ∀ z : ℂˣ, ‖z.val‖ = 1 → TorusAction F₁ (P.refinementCoefficient A τ) L z
      (fun i => ((d i).character z : ℂ)))
    (hi : σ.IsIrreducible) (hσ : σ.IsUnitary) (hm' : (m : ℝ) = ‖(u : ℂ)‖) :
    NormalizedProductsAt σ (torusExponent P d) J.P J.T (fun _ => 1) W
      (Z.shift complexDegree) I₁ I₂ I₃ := by
  obtain ⟨a'⟩ := PrincipalGraph.ofEquivalent P.zeroLevi he
  let c := ComplexPrincipal.ofPlanes Z₁ d h hf hd hc htu hti a' hs
  exact Z.complex_principal_normalized J Z₁ H h ht htC d hu u m hm c hi hσ
    (B.cartanPaired_coarsen _ hb) hm'

end ArchimedeanClassical.PinnedPath
end Langlands.Endoscopy.GenericIntertwining
