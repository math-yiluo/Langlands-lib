import Langlands.Representation.RealReductive.GlobalCharacterMultiplicity
import Langlands.Representation.RealReductive.HilbertRepresentationIsometry
import Langlands.Representation.RealReductive.OrthogonalSumRegularCharacter
import Langlands.Representation.RealReductive.Vogan.PrincipalSeries
import Langlands.Representation.Archimedean.FiniteIndexInductionDecomposition

/-! # Global characters and finite orthogonal Hilbert sums -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Langlands.Archimedean
open scoped BigOperators InnerProductSpace

namespace Langlands.RealReductive

open private hasGlobalTrace_iff from Langlands.Representation.RealReductive.GlobalCharacterProof

universe u v w w' i k

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup A G} {μ : Measure G}
  {π : HilbertRepresentation.{v, w'} G} {ι : Type i} [Fintype ι]
  {σ : ι → HilbertRepresentation.{v, w} G}

/-- The ordinary character of `π` is the sum of those of the given finite family. -/
def HasGlobalCharacterSum (R : RealReductiveGroup A G) (μ : Measure G)
    (π : HilbertRepresentation.{v, w'} G) (σ : ι → HilbertRepresentation.{v, w} G) : Prop :=
  ∀ f : GlobalTestFunction R, character π μ f = finiteCharacterSum μ σ f

/-- Ordinary traces add over a finite orthogonal decomposition. -/
theorem HilbertRepresentation.IsOrthogonalSumOf.hasGlobalCharacterSum [μ.IsHaarMeasure]
    (h : π.IsOrthogonalSumOf σ) (hπ : HasGlobalCharacter R π μ)
    (hσ : ∀ a, HasGlobalCharacter R (σ a) μ) :
    HasGlobalCharacterSum R μ π σ := by
  intro f
  obtain ⟨j, hj, ho, hs⟩ := h
  let V (a : ι) : Submodule ℂ π.Space := LinearMap.range (j a).toLinearMap
  let (a : ι) : CompleteSpace (V a) :=
    (j a).isometry.isClosedEmbedding.isClosed_range.completeSpace_coe
  have hV (a : ι) (g : G) (x : V a) : π.action g x ∈ V a := by
    obtain ⟨z, hz⟩ := x.property
    exact ⟨(σ a).action g z, ((hj a).2 g z).trans (congrArg (π.action g) hz)⟩
  have hOrthogonal : OrthogonalFamily ℂ (fun a => V a) (fun a => (V a).subtypeₗᵢ) := by
    intro a b hab x y
    obtain ⟨z, hz⟩ := x.property
    obtain ⟨t, ht⟩ := y.property
    change ⟪(x : π.Space), (y : π.Space)⟫_ℂ = 0
    rw [← hz, ← ht]
    exact ho a b hab z t
  have hSpan : (⨆ a, V a) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨z, rfl⟩ := hs x
    exact Submodule.sum_mem _ (fun a _ => Submodule.mem_iSup_of_mem a ⟨z a, rfl⟩)
  have htrace (a : ι) :
      HasTraceOn (invariantSubmoduleRepresentation π.action (V a) (hV a)) (⊤ : Subgroup G)
        (μ.comap Subtype.val) f.val (character (σ a) μ f) := by
    let e : (σ a).Space ≃ₗᵢ[ℂ] V a := (j a).equivRange
    refine HasTraceOn.of_linearIsometryEquiv e (fun g z => ?_) ((hσ a).2.1 f)
    exact Subtype.ext ((hj a).2 g z)
  have hsum : HasGlobalTrace π μ f.val (finiteCharacterSum μ σ f) :=
    hasTraceOn_sum_of_orthogonalFamily π.action V hV hOrthogonal hSpan (⊤ : Subgroup G)
      (μ.comap Subtype.val) f.val (fun a => character (σ a) μ f) htrace
  exact ((hasGlobalTrace_iff R π μ f _).mp (hπ.2.1 f)).2.symm.trans
    ((hasGlobalTrace_iff R π μ f _).mp hsum).2

/-- A finite family of irreducible unitary representations realizing the ordinary
character of a finite unitary orthogonal sum also realizes that Hilbert sum. -/
theorem HilbertRepresentation.IsOrthogonalSumOf.of_hasGlobalCharacterSum [μ.IsHaarMeasure]
    {κ : Type k} [Fintype κ] {τ : κ → HilbertRepresentation.{v, w} G}
    (h : π.IsOrthogonalSumOf σ) (hunit : π.IsUnitary) (hπ : HasGlobalCharacter R π μ)
    (hσ : ∀ a, HasGlobalCharacter R (σ a) μ) (hτ : ∀ b, HasGlobalCharacter R (τ b) μ)
    (hτu : ∀ b, (τ b).IsUnitary) (hτirr : ∀ b, (τ b).IsIrreducible)
    (hτsum : HasGlobalCharacterSum R μ π τ) : π.IsOrthogonalSumOf τ := by
  have hσsum := h.hasGlobalCharacterSum hπ hσ
  obtain ⟨j, hj, ho, hs⟩ := h
  have hσu (a : ι) : (σ a).IsUnitary := by
    intro g x y
    calc
      ⟪(σ a).action g x, (σ a).action g y⟫_ℂ =
          ⟪j a ((σ a).action g x), j a ((σ a).action g y)⟫_ℂ :=
        ((j a).inner_map_map _ _).symm
      _ = ⟪j a x, j a y⟫_ℂ := by rw [(hj a).2 g x, (hj a).2 g y, hunit]
      _ = _ := (j a).inner_map_map _ _
  obtain ⟨p, hp⟩ := exists_equiv_of_finiteCharacterSum_eq μ τ σ hτu hσu hτirr
    (fun a => (hj a).1) hτ hσ (fun f => (hτsum f).symm.trans (hσsum f))
  have hIso (b : κ) : ∃ e : (τ b).Space ≃ₗᵢ[ℂ] (σ (p b)).Space,
      ∀ g x, e ((τ b).action g x) = (σ (p b)).action g (e x) := by
    obtain ⟨e, he⟩ := hp b
    let T : boundedIntertwiners (τ b).action (σ (p b)).action :=
      ⟨e.toContinuousLinearMap, he⟩
    have hT : T.val ≠ 0 := by
      let : Nontrivial (τ b).Space := (hτirr b).1
      obtain ⟨x, hx⟩ := exists_ne (0 : (τ b).Space)
      intro hz
      apply hx (e.injective ?_)
      have hzero := DFunLike.congr_fun hz x
      change e x = 0 at hzero
      simpa only [map_zero] using hzero
    exact exists_linearIsometryEquiv_of_nonzero_boundedIntertwiner
      (τ b).action (σ (p b)).action (hτu b) (hσu (p b)) (hτirr b) (hj (p b)).1 T hT
  choose e he using hIso
  refine ⟨fun b => (j (p b)).comp (e b).toLinearIsometry, ?_, ?_, ?_⟩
  · intro b
    refine ⟨hτirr b, fun g x => ?_⟩
    change j (p b) (e b ((τ b).action g x)) = π.action g (j (p b) (e b x))
    rw [he, (hj (p b)).2]
  · intro b b' hbb x y
    exact ho (p b) (p b') (p.injective.ne hbb) (e b x) (e b' y)
  · intro y
    obtain ⟨z, rfl⟩ := hs y
    refine ⟨fun b => (e b).symm (z (p b)), ?_⟩
    change (∑ b, j (p b) (e b ((e b).symm (z (p b))))) = ∑ a, j a (z a)
    simp_rw [LinearIsometryEquiv.apply_symm_apply]
    exact Fintype.sum_equiv p _ _ fun _ => rfl

end Langlands.RealReductive
