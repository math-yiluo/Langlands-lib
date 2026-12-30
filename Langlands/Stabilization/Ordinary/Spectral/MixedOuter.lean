import Langlands.Stabilization.Ordinary.Spectral.ArchOuter
import Langlands.Stabilization.Ordinary.Spectral.LevelMeasures

/-! Two-sided compact-finite outer tests on the mixed level group. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.GroupScheme Langlands.Global
open Langlands.TraceFormula.Ordinary Langlands.FiniteVectors Langlands.HarmonicAnalysis
open Langlands.RealReductive
open scoped CategoryTheory.MonObj Classical CompactlySupported Topology

namespace Langlands.Stabilization.Ordinary.Spectral.KernelRank

open private bump from Langlands.Stabilization.Ordinary.Spectral.SchwartzKernels

section Finite

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] (K : Subgroup G)
    (hK : IsCompact (K : Set G))

abbrev SchwartzIndex := {i : SchwartzBruhat G // IsFiniteVector (left K) (schwartz i : G → ℂ)}

def schwartzOuter (i : SchwartzIndex K) : C_c(G, ℂ) := schwartz i.val

include hK in
theorem schwartz_outer : OuterFamily (schwartzOuter K) where
  isolate x y := by
    by_cases h : x = y
    · obtain ⟨a,ha,_⟩ := bump x (V := Set.univ) Filter.univ_mem
      exact ⟨⟨a,schwartz_finite K hK a⟩,show a x ≠ 0 by rw [ha]; exact one_ne_zero,
        fun ne => (ne h).elim⟩
    obtain ⟨a,ha,hy⟩ := bump x (isClosed_singleton.isOpen_compl.mem_nhds
      (show x ∈ ({y} : Set G)ᶜ from h))
    exact ⟨⟨a,schwartz_finite K hK a⟩,show a x ≠ 0 by rw [ha]; exact one_ne_zero,
      fun _ => hy y (by simp)⟩
  mul i j := by
    let f : SchwartzBruhat G := ⟨fun x => i.val x * j.val x,
      i.val.locallyConstant.comp₂ j.val.locallyConstant (· * ·),i.val.hasCompactSupport.mul_right⟩
    exact ⟨⟨f,schwartz_finite K hK f⟩,fun _ => rfl⟩
  conj i := by
    let f : SchwartzBruhat G := ⟨fun x => star (i.val x),i.val.locallyConstant.comp star,
      i.val.hasCompactSupport.comp_left (star_zero ℂ)⟩
    exact ⟨⟨f,schwartz_finite K hK f⟩,fun _ => rfl⟩

end Finite

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {A : CentralDatum F G} {L : A.Level}
    {E : NumberField.InfinitePlace F → Type} [∀ w, Ring (E w)]
    [∀ w, Algebra ℝ (E w)] [∀ w, FiniteDimensional ℝ (E w)] [∀ w, TopologicalSpace (E w)]
    [∀ w, IsModuleTopology ℝ (E w)]

/-- Local separation for both kinds of places of the level. -/
theorem mixed_outer (R : ∀ w, RealReductiveGroup (E w) (PlaceGroupPoints F G (.inl w)))
    (U : ∀ v : FinitePlace F, {K : OpenSubgroup (PlaceGroupPoints F G (.inr v)) //
      IsCompact (K : Set (PlaceGroupPoints F G (.inr v)))}) (L : A.Level) (v : L.V) :
    OuterFamily (mixed R U L v).restricted := by
  rcases v with ⟨v,hv⟩
  cases v with
  | inl w => exact arch_outer (R w)
  | inr w =>
    let := placeGroupPoints_totallyDisconnectedSpace F G w
    exact schwartz_outer (U w).val.toSubgroup (U w).property

open LocalHeightProduct
attribute [local instance] CentralDatum.Level.Measures.haar CentralDatum.Level.secondCountableDomain

/-- A detecting outer test has an ordinary product expansion simultaneously
for any class on the level, with length allowed to depend on the class. -/
theorem LevelModel.detecting_expansion (T : LevelModel (E := E) L) (m : L.Measures)
    {d : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom) (hG : IsConnectedReductive G)
    (π : L.Unitary.{0}) {X : Type*} (s : X → L.Domain) :
    let R := T.realization m hd hG
    ∃ i : Factors.Index (mixed T.R T.U L), Factors.BiFinite i ∧
      π.val.integratedLinear m.dg (R.level i).kernel ≠ 0 ∧
      ∀ σ : L.Unitary.{0}, ∃ (n : ℕ) (w : X → Fin n → ℂ)
        (c : X → Fin n → ∀ v, C(localKernel L v, ℂ)),
        ∀ x y, (R.level i).density σ (s x * (coordinates L y).val) =
          ∑ t, w x t * ∏ v, c x t v (y v) := by
  intro R
  obtain ⟨i,hi,hπ⟩ := R.detects (mixed_outer T.R T.U L) π
  exact ⟨i,hi,hπ,fun σ => R.density_expansion σ i hi hG T.allInfinite s⟩

end Langlands.Stabilization.Ordinary.Spectral.KernelRank
