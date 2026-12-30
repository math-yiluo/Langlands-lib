import Langlands.Endoscopy.EllipticSL2.RealProductTorusConorm

/-! # Which central indices are needed for torus expansions? -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
set_option autoImplicit false
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

variable {K : Type} [Field K] [NumberField K] {I J H H' : Type*}
  {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}

/-- Every nonzero central mass has a representative in the indexing family. -/
def HasCentralSupport (π : H → J) (C : J → LocalRow d W →₀ ℂ) : Prop :=
  ∀ j, C j ≠ 0 → j ∈ Set.range π

variable [Fintype H] [DecidableEq J] (π : H → J)

theorem hasCentralSupport_gather (c : H → LocalRow d W →₀ ℂ) :
    HasCentralSupport π (gather π 1 c) := by
  intro j hj
  by_contra hn
  apply hj
  exact Finset.sum_eq_zero fun k hk => (hn ⟨k, (Finset.mem_filter.mp hk).2⟩).elim

theorem exists_gather_iff (C : J → LocalRow d W →₀ ℂ) :
    (∃ c, gather π 1 c = C) ↔ HasCentralSupport π C := by
  classical
  constructor
  · rintro ⟨c,rfl⟩
    exact hasCentralSupport_gather π c
  intro h
  let s (j : J) (hj : j ∈ Set.range π) := Classical.choose hj
  have hs (j : J) (hj : j ∈ Set.range π) : π (s j hj) = j := Classical.choose_spec hj
  have se (k : H) (j : J) (hj : j ∈ Set.range π) (e : π k = j) :
      s (π k) ⟨k,rfl⟩ = s j hj := by subst j; rfl
  let c (k : H) := if s (π k) ⟨k,rfl⟩ = k then C (π k) else 0
  refine ⟨c, funext fun j => ?_⟩
  unfold gather
  by_cases hj : j ∈ Set.range π
  · rw [Finset.sum_eq_single_of_mem (s j hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs j hj⟩)]
    · simp only [c, ↓reduceIte, Pi.one_apply, one_smul, hs]
    · intro k hk hn
      have he := se k j hj (Finset.mem_filter.mp hk).2
      simp only [c, he, Ne.symm hn, ↓reduceIte, smul_zero]
  · rw [not_ne_iff.mp (mt (h j) hj)]
    exact Finset.sum_eq_zero fun k hk => (hj ⟨k, (Finset.mem_filter.mp hk).2⟩).elim

variable (r : I ↪ RealPlace K) [Fintype I] [Fintype J] [Fintype H']
  [∀ i, Fact (¬ IsSquare (radicands r d i))]
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0)
  (π' : H' → J)

include hz in
theorem torusExpansion_exists_iff [Nonempty I] (hW : IsOpen W) (hinj : Function.Injective z)
    (c : H → LocalRow d W →₀ ℂ) (b : Row d W →₀ ℂ) :
    (∃ c' b', torusExpansion r c b (z := z) π = torusExpansion r c' b' (z := z) (W := W) π') ↔
      HasCentralSupport π' (gather π 1 c) := by
  rw [← exists_gather_iff]
  simp only [torusExpansion_eq_iff r hW hz hinj]
  exact ⟨fun ⟨c',_,_,hc⟩ => ⟨c',hc.symm⟩, fun ⟨c',hc⟩ => ⟨c',b,rfl,hc.symm⟩⟩

open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints Langlands.Stabilization.TwistedElliptic
open Centralizer GaloisH1 StableIndexCount OrbitalAverage

variable [DecidableEq I] (A : Measures hz)
  (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))
  {L : QuasiSplitChart K} {G : GroupScheme (Spec (CommRingCat.of K))}
  {τ : G ≅ G} {D : TwistedInnerForm τ L} {B : EllipticEndoscopy L}
  {ha : EndoscopicAutomorphismStatement.{0}}
  {m : B.Measures D ha} {f : Test G} {g : B.FunctionSpace D}
  {P : positiveTwistedCentre τ → PureSource I S →₀ ℂ}
  {Q : positiveTwistedCentre τ → PureTorus r d S →₀ ℂ}

theorem TorusConorms.of_range_subset (hs : Set.range π ⊆ Set.range π')
    (h : TorusConorms r hz A π a t μ dt W m f g P Q) :
    TorusConorms r hz A π' a t μ dt W m f g P Q := by
  intro U q link R
  obtain ⟨b,p,c,hp,hf,hg⟩ := h U q link R
  obtain ⟨c',hc⟩ := (exists_gather_iff π' (gather π 1 c)).mpr
    (fun j hj => hs (hasCentralSupport_gather π c j hj))
  refine ⟨b,p,c',?_,hf,?_⟩
  · rw [calibratedOrbits_iff, hc]
    exact (calibratedOrbits_iff r a t μ dt π c hz A p).mp hp
  · rw [torusExpansion_collect r π', hc, ← torusExpansion_collect r π]
    exact hg

theorem torusConorms_iff_of_range_eq (hs : Set.range π = Set.range π') :
    TorusConorms r hz A π a t μ dt W m f g P Q ↔ TorusConorms r hz A π' a t μ dt W m f g P Q :=
  ⟨TorusConorms.of_range_subset π r hz π' A a t μ dt hs.le,
   TorusConorms.of_range_subset π' r hz π A a t μ dt hs.ge⟩

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
