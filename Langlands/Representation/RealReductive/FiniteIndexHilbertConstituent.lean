import Langlands.Representation.Archimedean.FiniteIndexInductionCentralCharacter
import Langlands.Representation.Archimedean.FiniteIndexInductionCoefficients
import Langlands.Representation.Archimedean.FiniteIndexInductionOriginalConstituent
import Langlands.Representation.Archimedean.SmoothHilbertTransport
import Langlands.Representation.RealReductive.HilbertRepresentationTransport

/-! # Hilbert constituents with prescribed central character -/

noncomputable section

set_option autoImplicit false

open Langlands.Archimedean MeasureTheory
open scoped InnerProductSpace

namespace Langlands.RealReductive.HilbertRepresentation

universe v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Subgroup G) [H.Normal] [Fintype (G ⧸ H)]
  (τ : HilbertRepresentation.{v, w} H)

local notation "P" => PiLp 2 (fun _ : G ⧸ H => τ.Space)
local notation "σ" => finiteIndexInducedAction H τ.action

/-- The jointly continuous Hilbert action of finite-index induction from an open
normal subgroup. -/
def finiteIndexHilbertInduction (hOpen : IsOpen (H : Set G)) :
    HilbertRepresentation.{v, max v w} G where
  Space := P
  action := σ
  continuous_action :=
    isContinuousRepresentation_finiteIndexInducedAction H τ.action hOpen τ.continuous_action

/-- The induction contains an irreducible unitary constituent with a prescribed
compatible central character. Its Hilbert carrier lies in the universe of the
inducing representation. -/
theorem exists_finiteIndexHilbertConstituent_of_centralCharacter
    (hOpen : IsOpen (H : Set G)) (hU : τ.IsUnitary) (hIrr : τ.IsIrreducible)
    {Z : Subgroup G} (hZ : Z ≤ Subgroup.center G) (ω : Z →* ℂˣ)
    (hω : ∀ (z : Z) (hz : (z : G) ∈ H) (x : τ.Space),
      τ.action ⟨z, hz⟩ x = (ω z : ℂ) • x) :
    ∃ (δ : HilbertRepresentation.{v, w} G) (L : δ.Space →ₗᵢ[ℂ] P),
      IsClosed (L.toLinearMap.range : Set P) ∧ (∀ g x, L (δ.action g x) = σ g (L x)) ∧
      δ.IsUnitary ∧ δ.IsIrreducible ∧ ∀ (z : Z) (x : δ.Space),
        δ.action z x = (ω z : ℂ) • x := by
  obtain ⟨M, hClosed, hM, hMirr, hωM⟩ :=
    exists_irreducible_finiteIndexInducedAction_of_centralCharacter Z ω H τ.action
      hU hIrr hZ hω
  let ρM : HilbertRepresentation.{v, max v w} G :=
    { Space := M
      completeSpace := hClosed.completeSpace_coe
      action := invariantSubmoduleRepresentation σ M hM
      continuous_action := isContinuousRepresentation_invariantSubmodule σ M hM
        (τ.finiteIndexHilbertInduction H hOpen).continuous_action }
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ τ.Space (Fintype.equivFin (G ⧸ H))
  let S := M.map e.toLinearMap
  have hClosedS : IsClosed S.carrier := by
    change IsClosed (e '' (M : Set P))
    exact e.toHomeomorph.isClosedMap _ hClosed
  let : CompleteSpace S := hClosedS.completeSpace_coe
  let T : ρM.Space ≃ₗᵢ[ℂ] S := e.submoduleMap M
  let δ := ρM.transport T
  let L : δ.Space →ₗᵢ[ℂ] P := M.subtypeₗᵢ.comp T.symm.toLinearIsometry
  have hRange : L.toLinearMap.range = M := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (T.symm y).property
    · intro hx
      refine ⟨T ⟨x, hx⟩, ?_⟩
      change ((T.symm (T ⟨x, hx⟩) : M) : P) = x
      rw [T.symm_apply_apply]
  have hL (g : G) (x : δ.Space) : L (δ.action g x) = σ g (L x) := by
    change ((T.symm (T (ρM.action g (T.symm x))) : M) : P) = σ g (L x)
    rw [T.symm_apply_apply]
    rfl
  refine ⟨δ, L, hRange.symm ▸ hClosed, hL, ?_,
    hMirr.transport T.toContinuousLinearEquiv ρM.action, fun z x => ?_⟩
  · intro g x y
    rw [← L.inner_map_map (δ.action g x) (δ.action g y), hL, hL,
      inner_finiteIndexInducedAction H τ.action hU, L.inner_map_map]
  · apply L.injective
    rw [hL, L.map_smul]
    exact hωM z (T.symm x)

omit [IsTopologicalGroup G] in
/-- The inducing action occurs upon restriction of any nonzero Hilbert
representation with a closed isometric embedding into the induction. -/
theorem exists_originalConstituent_of_finiteIndexInducedEmbedding
    (hU : τ.IsUnitary) (hIrr : τ.IsIrreducible)
    {δ : HilbertRepresentation.{v, w} G} [Nontrivial δ.Space] (L : δ.Space →ₗᵢ[ℂ] P)
    (hClosed : IsClosed (L.toLinearMap.range : Set P))
    (hL : ∀ g x, L (δ.action g x) = σ g (L x)) :
    ∃ (C : Submodule ℂ δ.Space), C ≠ ⊥ ∧ IsClosed (C : Set δ.Space) ∧
      ∃ (hC : ∀ g ∈ H, ∀ x ∈ C, δ.action g x ∈ C) (e : C ≃ₗᵢ[ℂ] τ.Space),
        ∀ (h : H) (x : C), e ⟨δ.action (h : G) x, hC h h.property x x.property⟩ =
          τ.action h (e x) := by
  let M := L.toLinearMap.range
  have hM (g : G) (x : M) : σ g (x : P) ∈ M := by
    obtain ⟨y, hy⟩ := x.property
    change L y = (x : P) at hy
    refine ⟨δ.action g y, ?_⟩
    change L (δ.action g y) = σ g (x : P)
    rw [hL, hy]
  have hne : M ≠ ⊥ := by
    obtain ⟨x, hx⟩ := exists_ne (0 : δ.Space)
    intro he
    have hxM : L x ∈ M := ⟨x, rfl⟩
    rw [he, Submodule.mem_bot] at hxM
    exact hx (L.injective (hxM.trans L.map_zero.symm))
  obtain ⟨N, hNM, hNClosed, hN, e, he⟩ :=
    exists_originalConstituent_restrict_finiteIndexInducedAction H τ.action hU hIrr M hClosed
      hM hne
  let C := N.comap L.toLinearMap
  let B : C →ₗᵢ[ℂ] N :=
    { toLinearMap := (L.toLinearMap.comp C.subtype).codRestrict N fun x => x.property
      norm_map' := fun x => L.norm_map x }
  have hB : Function.Surjective B := by
    intro y
    obtain ⟨x, hx⟩ := hNM y.property
    have hxN : L x ∈ N := hx.symm ▸ y.property
    exact ⟨⟨x, hxN⟩, Subtype.ext hx⟩
  let E := (LinearIsometryEquiv.ofSurjective B hB).trans e
  let : Nontrivial τ.Space := hIrr.1
  have hC (g : G) (hg : g ∈ H) (x : δ.Space) (hx : x ∈ C) : δ.action g x ∈ C := by
    change L (δ.action g x) ∈ N
    rw [hL]
    exact hN ⟨g, hg⟩ ⟨L x, hx⟩
  refine ⟨C, Submodule.nontrivial_iff_ne_bot.mp E.symm.injective.nontrivial,
    hNClosed.preimage L.continuous, hC, E, fun h x => ?_⟩
  change e (B ⟨δ.action (h : G) x, hC h h.property x x.property⟩) = τ.action h (e (B x))
  rw [← he h (B x)]
  exact congrArg e (Subtype.ext (hL h x))

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]

/-- An isometrically embedded constituent inherits square-integrable coefficients
from the inducing representation. -/
theorem memLp_coefficient_of_finiteIndexInducedEmbedding
    (hOpen : IsOpen (H : Set G)) (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    (hLp : ∀ x y, MemLp (fun h => ⟪x, τ.action h y⟫_ℂ) 2 (μ.comap (Subtype.val : H → G)))
    {δ : HilbertRepresentation.{v, w} G} (L : δ.Space →ₗᵢ[ℂ] P)
    (hL : ∀ g x, L (δ.action g x) = σ g (L x)) (x y : δ.Space) :
    MemLp (fun g => ⟪x, δ.action g y⟫_ℂ) 2 μ := by
  convert memLp_coefficient_finiteIndexInducedAction H τ.action hOpen μ hLp (L x) (L y) using 1
  funext g
  rw [← hL, L.inner_map_map]

end Langlands.RealReductive.HilbertRepresentation
