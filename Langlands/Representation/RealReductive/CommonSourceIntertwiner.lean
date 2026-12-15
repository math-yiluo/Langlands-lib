import Langlands.Representation.RealReductive.HarishChandraHilbertEmbedding
import Langlands.Representation.RealReductive.Bridge.HarishChandraTransport
import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.Representation.RealReductive.InductionUnitarity
import Langlands.Representation.RealReductive.InductionFrobenius
import Langlands.Representation.RealReductive.HilbertRepresentationIsometry

/-! # A bounded intertwiner from a common Hilbert source -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open scoped InnerProductSpace
open private sumRepresentation sumRepresentation_unitary sumRepresentation_admissible from
  Langlands.Representation.RealReductive.HarishChandraHilbertEmbedding

universe u v w w₁ w₂

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

section Graph

variable {τ : HilbertRepresentation.{v,w} G} {π : HilbertRepresentation.{v,w₁} G}
  {σ : HilbertRepresentation.{v,w₂} G}

/-- The diagonal map of two Hilbert intertwiners into the Hilbert direct sum. -/
def pairedHilbertMap (f : τ.Space →L[ℂ] π.Space) (j : τ.Space →L[ℂ] σ.Space) :
    τ.Space →L[ℂ] WithLp 2 (π.Space × σ.Space) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ π.Space σ.Space).symm.toContinuousLinearMap.comp (f.prod j)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Two admissible unitary representations admitting injections from a common
nonzero Hilbert representation admit a nonzero bounded intertwiner. -/
theorem exists_intertwiner_of_common_source (ha : IsAdmissibleLC π.action R.maximalCompact)
    (hb : IsAdmissibleLC σ.action R.maximalCompact) (hu : π.IsUnitary) (hv : σ.IsUnitary)
    (ht : Nontrivial τ.Space) (f : τ.Space →L[ℂ] π.Space) (j : τ.Space →L[ℂ] σ.Space)
    (hfi : Function.Injective f) (hji : Function.Injective j)
    (hf : ∀ g x, f (τ.action g x) = π.action g (f x))
    (hj : ∀ g x, j (τ.action g x) = σ.action g (j x)) :
    ∃ T : π.Space →L[ℂ] σ.Space, T ≠ 0 ∧ ∀ g x, T (π.action g x) = σ.action g (T x) := by
  let P := sumRepresentation π σ
  have hP : IsAdmissibleLC P.action R.maximalCompact := sumRepresentation_admissible ha hb
  let b := pairedHilbertMap (τ := τ) (π := π) (σ := σ) f j
  have hB (g : G) (x : τ.Space) : b (τ.action g x) = P.action g (b x) := by
    change WithLp.toLp 2 (f (τ.action g x), j (τ.action g x)) =
      WithLp.toLp 2 (π.action g (f x), σ.action g (j x))
    rw [hf, hj]
  let F := harishChandraSpaceMap R (π₁ := τ) (π₂ := P) b hB
  let U := LinearMap.range F
  have hHC := isHarishChandraModuleOf_harishChandra R P.toFrechet
  have hK (k : R.maximalCompact) (z : harishChandraSpace R P.toFrechet) (hz : z ∈ U) :
      harishChandraKAction R P.toFrechet k z ∈ U := by
    obtain ⟨x, rfl⟩ := hz
    exact ⟨harishChandraKAction R τ.toFrechet k x, Subtype.ext (hB k x.val)⟩
  have hL (X : R.complexLieAlgebra) (z : harishChandraSpace R P.toFrechet) (hz : z ∈ U) :
      harishChandraLieAction R P.toFrechet X z ∈ U := by
    obtain ⟨x, rfl⟩ := hz
    exact ⟨harishChandraLieAction R τ.toFrechet X x, harishChandraSpaceMap_lie R b hB
      (isHarishChandraModuleOf_harishChandra R τ.toFrechet) hHC X x⟩
  let W : Submodule ℂ P.Space := (U.map (harishChandraSpace R P.toFrechet).subtype).topologicalClosure
  have hW : IsClosed (W : Set P.Space) := (U.map (harishChandraSpace R P.toFrechet).subtype).isClosed_topologicalClosure
  have hWG : ∀ g z, z ∈ W → P.action g z ∈ W :=
    topologicalClosure_map_invariant hP hHC U hK hL
  let : CompleteSpace W := hW.completeSpace_coe
  let Q := W.starProjection
  have hQ (g : G) (z : P.Space) : Q (P.action g z) = P.action g (Q z) :=
    Archimedean.starProjection_commutes_of_invariant P.action W hW hWG
      (sumRepresentation_unitary π σ hu hv) g z
  let i : π.Space →L[ℂ] P.Space :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ π.Space σ.Space).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℂ π.Space).prod (0 : π.Space →L[ℂ] σ.Space))
  have hi (g : G) (x : π.Space) : i (π.action g x) = P.action g (i x) := by
    change WithLp.toLp 2 (π.action g x, (0 : σ.Space)) =
      WithLp.toLp 2 (π.action g x, σ.action g 0)
    rw [map_zero]
  let T := (WithLp.sndL 2 ℂ π.Space σ.Space).comp (Q.comp i)
  refine ⟨T, ?_, fun g x => congrArg WithLp.snd ((congrArg Q (hi g x)).trans (hQ g (i x)))⟩
  intro hT
  obtain ⟨x, hx⟩ : ∃ x : harishChandraSpace R τ.toFrechet, (x.val : τ.Space) ≠ 0 := by
    by_contra! h
    have hz : harishChandraSpace R τ.toFrechet = ⊥ :=
      eq_bot_iff.mpr fun y hy => h ⟨y, hy⟩
    have he := topologicalClosure_harishChandraSpace R τ.toFrechet
    rw [hz, isClosed_singleton.submodule_topologicalClosure_eq (s := ⊥)] at he
    let : Nontrivial τ.toFrechet.Space := ht
    exact bot_ne_top he
  let c := (Q.comp i).comp f
  have hc (g : G) (y : τ.Space) : c (τ.action g y) = P.action g (c y) := by
    change Q (i (f (τ.action g y))) = P.action g (Q (i (f y)))
    rw [hf, hi, hQ]
  let z := harishChandraSpaceMap R (π₁ := τ) (π₂ := P) c hc x
  have hz : z ∈ U := by
    rw [← topologicalClosure_map_comap_eq hP hHC U hK]
    exact W.starProjection_apply_mem _
  obtain ⟨y, hy⟩ := hz
  have hy₂ : j y.val = 0 :=
    (congrArg (fun a : harishChandraSpace R P.toFrechet => a.val.snd) hy).trans
      (congrArg (fun S : π.Space →L[ℂ] σ.Space => S (f x.val)) hT)
  have hy₀ : y = 0 := Subtype.ext (hji (hy₂.trans (map_zero j).symm))
  have hq : Q (i (f x.val)) = 0 := by
    change z.val = 0
    rw [← hy, hy₀, map_zero, Submodule.coe_zero]
  have hm : b x.val ∈ W := by
    refine (U.map (harishChandraSpace R P.toFrechet).subtype).le_topologicalClosure (show (F x).val ∈ _ from ?_)
    exact ⟨F x, ⟨x, rfl⟩, rfl⟩
  have ho := W.starProjection_inner_eq_zero (i (f x.val)) (b x.val) hm
  rw [show W.starProjection = Q from rfl, hq, sub_zero] at ho
  change ⟪f x.val, f x.val⟫_ℂ + ⟪(0 : σ.Space), j x.val⟫_ℂ = 0 at ho
  rw [inner_zero_left, add_zero, inner_self_eq_zero] at ho
  exact hx (hfi (ho.trans (map_zero f).symm))

end Graph

/-- For imaginary basic data, disjointness can be tested with bounded intertwiners
between the induced spaces, even when the common source has no invariant metric. -/
theorem exists_intertwiner_of_imaginary_basic (hR : R.IsInnerType)
    {P Q : ParabolicPair R} {δ : HilbertRepresentation.{v,w₁} P.zeroLeviSubgroup}
    {ε : HilbertRepresentation.{v,w₂} Q.zeroLeviSubgroup} {ν : P.ComplexDual} {μ : Q.ComplexDual}
    (hδ : P.IsBasicData δ ν) (hε : Q.IsBasicData ε μ)
    (hν : ∀ H, (ν H).re = 0) (hμ : ∀ H, (μ H).re = 0)
    {τ : HilbertRepresentation.{v,w} G} (ht : Nontrivial τ.Space)
    (h : ∃ f : τ.Space →L[ℂ] (P.normalizedInduction δ ν).Space, Function.Injective f ∧
        ∀ g x, f (τ.action g x) = (P.normalizedInduction δ ν).action g (f x))
    (h' : ∃ f : τ.Space →L[ℂ] (Q.normalizedInduction ε μ).Space, Function.Injective f ∧
        ∀ g x, f (τ.action g x) = (Q.normalizedInduction ε μ).action g (f x)) :
    ∃ T : (P.normalizedInduction δ ν).Space →L[ℂ] (Q.normalizedInduction ε μ).Space,
      T ≠ 0 ∧ ∀ g x, T ((P.normalizedInduction δ ν).action g x) =
        (Q.normalizedInduction ε μ).action g (T x) := by
  obtain ⟨f, hfi, hf⟩ := h
  obtain ⟨j, hji, hj⟩ := h'
  exact exists_intertwiner_of_common_source (R := R) (τ := τ)
    (π := P.normalizedInduction δ ν) (σ := Q.normalizedInduction ε μ)
    (P.isAdmissible_normalizedInduction_of_isIrreducible δ ν hδ.isUnitary hδ.isIrreducible)
    (Q.isAdmissible_normalizedInduction_of_isIrreducible ε μ hε.isUnitary hε.isIrreducible)
    (P.isUnitary_normalizedInduction δ ν hR hδ.isUnitary hν)
    (Q.isUnitary_normalizedInduction ε μ hR hε.isUnitary hμ) ht f j hfi hji hf hj

end Langlands.RealReductive
