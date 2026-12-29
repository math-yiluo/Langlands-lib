import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallCommonEmbedding
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallGalleryDescent

/-! # A comparison using only the source refinement and its relative root density -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors Wall WeylLift WeylLift.CompactLabel
open _root_.MeasureTheory Filter Module RefinementComparison
open scoped _root_.Topology NNReal

universe u v b d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {A : ParabolicPair P.zeroLevi} {B : ParabolicPair Q.zeroLevi}
  {W : WeylLift (P.refinement A) (Q.refinement B)}

namespace WeylLift

/-- Oriented directions of refined roots whose restrictions are outer inversions. -/
def refinedDirections (w : WeylLift P Q) (A : ParabolicPair P.zeroLevi) :
    Finset (Dual ℝ (P.refinement A).splitPart) :=
  (show ((P.refinement A).rootRay '' {β | β ∈ (P.refinement A).positiveRoots ∧
    P.refinementOuterRoot A β ∈ w.inversions}).Finite from
    ((P.refinement A).positiveRoots_finite.subset (fun _ h => h.1)).image _).toFinset

theorem mem_refinedDirections {γ : Dual ℝ (P.refinement A).splitPart} :
    γ ∈ w.refinedDirections A ↔ ∃ β, (β ∈ (P.refinement A).positiveRoots ∧
      P.refinementOuterRoot A β ∈ w.inversions) ∧ (P.refinement A).rootRay β = γ :=
  Set.Finite.mem_toFinset _

theorem refined_inversion_iff (hr : W.rep = w.rep)
    (hi : R.ad w.rep⁻¹ (B.regularElement : 𝔸) = (A.regularElement : 𝔸))
    {β : Dual ℝ (P.refinement A).splitPart} : β ∈ W.inversions ↔
      β ∈ (P.refinement A).positiveRoots ∧ P.refinementOuterRoot A β ∈ w.inversions := by
  refine ⟨fun h => ⟨h.1, refinement_inversion hr hi h⟩, ?_⟩
  rintro ⟨hβ, ho⟩
  refine ⟨hβ, neg_pos.mp ?_⟩
  have hn := (Q.refinement B).isRoot_neg (W.inverseLift.isRoot_split hβ.1)
  apply (Q.pos_regularElement_refinement_iff B hn.2).mpr
  left
  change 0 < -β (W.split (Q.refinementSplitEquiv B (0, Q.regularElement)))
  rw [split_refinement_outer hr]
  exact neg_pos.mpr ho.2

theorem refinedDirections_eq (hr : W.rep = w.rep)
    (hi : R.ad w.rep⁻¹ (B.regularElement : 𝔸) = (A.regularElement : 𝔸)) (hk : W.rep ∈ R.maximalCompact) :
    w.refinedDirections A = (labeling (P.refinement A)).crossings
      ⟨_, unitLift _, R.maximalCompact.one_mem⟩ ⟨_, W, hk⟩ := by
  ext γ
  rw [mem_refinedDirections, RootArrangement.Labeling.mem_crossings]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    have h := (refined_inversion_iff hr hi).mpr hβ
    exact ⟨((unitLift _).mem_positiveDirections h.1.1).mpr h.1.2,
      fun h' => (not_lt.mpr h.2.le) ((W.mem_positiveDirections h.1.1).mp h')⟩
  · rintro ⟨hs, ht⟩
    obtain ⟨β, hβ, rfl⟩ := hs.1
    have hp := ((unitLift _).mem_positiveDirections hβ).mp hs
    have hn := ((Q.refinement B).isRoot_apply_regularElement_ne_zero
      (W.inverseLift.isRoot_split hβ)).lt_or_gt.resolve_right
        (fun h => ht ((W.mem_positiveDirections hβ).mpr h))
    exact ⟨β, (refined_inversion_iff hr hi).mp ⟨⟨hβ, hp⟩, hn⟩, rfl⟩

end WeylLift

/-- The source refinement's scalar product on the outer line through zero. -/
def RootSpectrum.relativeDensity (E : RootSpectrum (P.refinement A)) (w : WeylLift P Q)
    (x : A.ComplexDual) (H : P.splitPart) : ℂ → ℂ :=
  ∏ γ ∈ w.refinedDirections A, (E.blocks γ).density ∘
    (fun z => P.parabolicRefinementParameter A x (P.wallLine H 0 z) (E.axis γ))

theorem RootSpectrum.relativeDensity_eq (E : RootSpectrum (P.refinement A)) (hr : W.rep = w.rep)
    (hi : R.ad w.rep⁻¹ (B.regularElement : 𝔸) = (A.regularElement : 𝔸)) (hk : W.rep ∈ R.maximalCompact)
    (x : A.ComplexDual) (H : P.splitPart) :
    E.relativeDensity w x H = E.galleryDensity ⟨_, unitLift _, R.maximalCompact.one_mem⟩ ⟨_, W, hk⟩
      (galleryCurve (unitLift _) x (P.wallLine H 0)) := by
  rw [relativeDensity, refinedDirections_eq hr hi hk]
  rfl

/-- Coarsen a system of refined bases to the original split component. -/
def RootBases.outer (M : RootBases (P.refinement A)) : RootBases P :=
  M.coarsen (by rw [P.refinement_splitPart]; exact le_sup_right)

section
private local instance (w : WeylLift P Q) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.domain := ⟨rfl⟩

variable {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup} {x : A.ComplexDual}
  {E : RootSpectrum (P.refinement A)} {M : RootBases (P.refinement A)} {k : ℝ≥0}
  {D : WallSpectrum} {H : P.splitPart} {α : Dual ℝ P.splitPart}

set_option maxHeartbeats 1800000 in
theorem InducingMap.normalize (a : InducingMap σ τ x) (ha : Continuous a.atOne) (hj : Function.Injective a.j)
    (hw : w.rep = 1) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (htu : τ.IsUnitary) (hti : τ.IsIrreducible)
    (hα : α ∈ P.positiveRoots) (hd : P.IsTraceDual α H) (hn : w.inversions.Nonempty)
    (hl : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α) (hk : k ≠ 0) (hc : M.CartanPaired)
    (ht : E.TraceAxes) (tests : E.WallTests M k (P.refinementCoefficient A τ))
    (hf : E.relativeDensity w x H =ᶠ[𝓝[≠] 0] D.density) :
    HasNormalization w σ (M.outer.rootVolume k w w) (M.outer.rootVolume k (unitLift P) w.inverseLift) D H hu := by
  let L := commonTarget hw a ha hj
  have hK : L.W.rep ∈ R.maximalCompact := (L.rep.trans hw).symm ▸ R.maximalCompact.one_mem
  rw [E.relativeDensity_eq L.rep L.inner hK] at hf
  have hr : L.W = (unitLift (P.refinement A)).ratio L.W := by
    apply eq_of_rep
    change L.W.rep = L.W.rep * (1 : G)⁻¹
    rw [inv_one, mul_one]
  have hD := RefinedDensity.ofGallery (τ := τ) tests ht hk (refinement_unitary htu)
    (refinement_irreducible hti) rfl hr L.rep L.inner hα hd hl hf
  have hs : P.splitPart ≤ (P.refinement A).splitPart := by rw [P.refinement_splitPart]; exact le_sup_right
  exact L.comparison.normalize (a := unitLift P) (b' := w) hs hk hc rfl hw rfl L.rep hw L.rep
    L.inner hi hu htu hα hd hn hl hD

end
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
