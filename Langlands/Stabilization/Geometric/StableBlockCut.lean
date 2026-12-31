import Langlands.Stabilization.Geometric.LocalizationProof
import Langlands.Stabilization.Geometric.UnipotentLocalizationProof
import Langlands.Stabilization.Geometric.RegularClassAssembly

/-! # Stable cuts around a semisimple block -/

noncomputable section
set_option autoImplicit false
open Langlands.Global
open scoped Classical CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric.StableBlock
open GeometricTests UnipotentLocalization RegularOrbit

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {T : GeometricTests ζ V} {B : DistributionBasis ζ V T} {p : ζ.Part V}

/-- Points of all ordinary orbits over this stable semisimple part. -/
def points (p : ζ.Part V) : Set (M.Points V) :=
  ζ.locus V p

theorem block_zero (d : B.U p) (f : T.space) (hf : Disjoint (T.support f) (points p)) :
    d.val f = 0 :=
  (localization B).1 p d f hf

/-- Stable clopen neighbourhoods of the whole part at finite places.
At infinite places the only cut is the whole space. -/
structure Around (p : ζ.Part V) (i : V) (U : Set (M.localGroup i.val).toMultipleGroup.points) : Prop where
  stable : W.StableClopen i.val U
  covers : ∀ x ∈ points p, atPlace i x ∈ U
  finitePlace : U = Set.univ ∨ ∃ v : FinitePlace F, i.val = Sum.inr v

variable {i : V} {U A : Set (M.localGroup i.val).toMultipleGroup.points}

theorem Around.univ (p : ζ.Part V) (i : V) : Around p i Set.univ :=
  ⟨stableClopen_univ _,fun _ _ => Set.mem_univ _,Or.inl rfl⟩

theorem Around.inter (h : Around p i U) (k : Around p i A) : Around p i (U ∩ A) where
  stable := by
    constructor
    · intro j
      let := ((M.localGroup i.val).component j).pointTopology
      exact (h.stable.1 j).inter (k.stable.1 j)
    · intro x y z hz
      exact and_congr (h.stable.2 x y z hz) (k.stable.2 x y z hz)
  covers x hx := ⟨h.covers x hx,k.covers x hx⟩
  finitePlace := by
    rcases h.finitePlace with rfl|v
    · simpa only [Set.univ_inter] using k.finitePlace
    · exact Or.inr v

variable {hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V} {K : ArchCompact W V}
variable {hZ : ∀ j z, W.embedAt V j z ∈ W.domain V j}
local notation "H" => hecke ζ V hV hZ K

private theorem Around.test (h : Around p i U) (f : (H).space) :
    (cutSet W V i U).indicator f.val ∈ (H).space := by
  rcases h.finitePlace with rfl|⟨v,hv⟩
  · simp [cutSet]
  · obtain ⟨i,hi⟩ := i
    change i = Sum.inr v at hv
    subst i
    exact hecke_stableCutoffs ζ V hV hZ K v hi U h.stable f

variable {D : DistributionBasis ζ V (hecke ζ V hV hZ K)}

theorem Around.cut (h : Around p i U) (f : (H).space) :
    ∃ g : (H).space, (∀ d : D.U p, d.val g = d.val f) ∧
      ∀ (δ : ζ.RegularStableClass V) (x : (M.localGroup i.val).toMultipleGroup.points),
        Occurs δ i x → D.regularStableSum δ g = if x ∈ U then D.regularStableSum δ f else 0 := by
  let g : (H).space := ⟨_,h.test f⟩
  let := domainTopology W V
  have hc : IsClopen (cutSet W V i U) := isClopen_cutSet i h.stable.1
  have hg : ∀ x ∈ (H).support g, atPlace i x ∈ U := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (support_indicator_subset (g := g) hc.isClosed rfl hx).2
    exact hy
  have he : (f-g).val = (cutSet W V i U)ᶜ.indicator f.val := by rw [Set.indicator_compl]; rfl
  have hr : ∀ x ∈ (H).support (f-g), atPlace i x ∉ U := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (support_indicator_subset hc.isOpen.isClosed_compl he hx).2
    exact hy
  refine ⟨g,fun d => ?_,?_⟩
  · symm
    rw [← sub_eq_zero,← map_sub]
    exact block_zero d (f-g) (Set.disjoint_left.mpr fun x hx hx' => hr x hx (h.covers x hx'))
  intro δ x hx
  have horb (c : ζ.OrbitalClass V) (hδ : c ∈ δ.orbits) (y : M.Points V) (hy : y ∈ c.val) :
      x ∈ U ↔ atPlace i y ∈ U := by
    obtain ⟨t,ht⟩ := related_of_occurs hx (q := atPlace i y) ⟨c,hδ,y,hy,rfl⟩
    exact h.stable.2 _ _ t ht
  split_ifs with hu
  · symm
    rw [← sub_eq_zero,← map_sub, DistributionBasis.regularStableSum,LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun c hc' => D.orbitalSupport c _ (Set.disjoint_left.mpr
      fun y hy hy' => hr y hy ((horb c hc' y hy').mp hu))
  · rw [DistributionBasis.regularStableSum,LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun c hc' => D.orbitalSupport c _ (Set.disjoint_left.mpr
      fun y hy hy' => hu ((horb c hc' y hy').mpr (hg y hy)))

theorem cut_places (U : ∀ i : V, Set (M.localGroup i.val).toMultipleGroup.points)
    (h : ∀ i, Around p i (U i)) (f : (H).space) (S : Finset V) :
    ∃ g : (H).space, (∀ d : D.U p, d.val g = d.val f) ∧
      ∀ (δ : ζ.RegularStableClass V) (x : ∀ i : V, (M.localGroup i.val).toMultipleGroup.points),
        (∀ i, Occurs δ i (x i)) →
          D.regularStableSum δ g = if ∀ i ∈ S, x i ∈ U i then D.regularStableSum δ f else 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨f,fun _ => rfl,fun _ _ _ => by simp⟩
  | @insert i S _ ih =>
    obtain ⟨g,hg,ha⟩ := ih
    obtain ⟨k,hk,hb⟩ := (h i).cut (D := D) g
    refine ⟨k,fun d => (hk d).trans (hg d),fun δ x hx => ?_⟩
    rw [hb δ _ (hx i),ha δ x hx]
    by_cases hi : x i ∈ U i <;> simp [hi]

end Langlands.Stabilization.Geometric.StableBlock
