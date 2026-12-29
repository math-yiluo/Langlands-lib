import Langlands.Endoscopy.GeometricTransfer.ChamberCayleyArrangement

/-! # Sector jumps from regular value formulas on measured Cartans -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer
open ArchOrbital.Chamber
universe u v w p q
variable {A : ArchOrbital.{u,v,w}} {D : Type} {charts : D → A.Chamber}
  {B : EllipticFamily charts} {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace Cayley

/-- The scale for a pair of sectors and a simple direction is uniform in
the test. This allows finite sums without requiring common chart maps. -/
def Across (B : EllipticFamily charts) (W : Walls U) (F : Set W.I → A.Q → U → ℂ) : Prop :=
  ∀ v ∈ W.simple, ∀ c d, c ≠ d → v ∈ closure (W.sector c) → v ∈ closure (W.sector d) →
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : A.Q, Jet B x (r • v) (F c x - F d x)

namespace Across
variable {W : Walls U} {F G : Set W.I → A.Q → U → ℂ}

theorem add (hf : Across B W F) (hg : Across B W G) : Across B W (F + G) := by
  intro v hv c d hn hc hd
  filter_upwards [hf v hv c d hn hc hd, hg v hv c d hn hc hd] with r hr hs x
  simp only [Pi.add_apply, add_sub_add_comm]
  exact (hr x).add (hs x)

theorem mul (hf : Across B W F) {a : A.Q → U → ℂ} (ha : ∀ x, ContDiffAt ℝ ∞ (a x) 0) :
    Across B W (fun c x => a x * F c x) := by
  intro v hv c d hn hc hd
  filter_upwards [hf v hv c d hn hc hd] with r hr x
  rw [← mul_sub]
  exact (hr x).mul (ha x)

theorem sum {ι : Type*} (s : Finset ι) (f : ι → Set W.I → A.Q → U → ℂ)
    (h : ∀ i ∈ s, Across B W (f i)) : Across B W (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro v _ c d _ _ _
    filter_upwards with r x
    simp only [Finset.sum_empty, Pi.zero_apply, sub_self]
    exact Jet.contact contDiffAt_const (Eventually.of_forall fun _ => subset_closure Filter.EventuallyEq.rfl)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Across

open Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] Source.haar Source.haarH Source.right
variable {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type q} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (H →ₗ[ℝ] ℂ)}
  {T : Source R H P} {C : T.Coordinates U}

/-- The source and transformed sector identities for a family of Schwartz
functions. On a transformed Cartan the choice of chart can depend on the
wall ray, and its scalar can depend on the test. -/
structure Expansion (B : EllipticFamily charts) (C : T.Coordinates U)
    (F : Set C.walls.I → A.Q → U → ℂ) where
  φ : A.Q → R.zeroGroup → ℂ
  schwartz : ∀ x, R.schwartzSpace T.d (φ x)
  smooth : ∀ c x, ContDiffAt ℝ ∞ (F c x) 0
  source : ∀ x, ∃ a : ℂ, a ≠ 0 ∧ ∀ c,
    SectorValue T.connected T.cartan T.pos T.x T.ν (φ x) C.M C.walls c a (F c x)
  target : ∀ X : R.cartanZeroLieAlgebra H, C.M X ∈ C.walls.simple →
    ∀ (H' : LieSubalgebra ℝ R.lieAlgebra) (P' : Finset (H' →ₗ[ℝ] ℂ))
      (L : Wall R H H' P P') (y : R.rhoCover H' P'),
      R.splitRank H' = R.splitRank H + 1 → L.d = T.d → L.μ = T.μ → L.h = T.h → L.ν = T.ν →
      L.s = T.ray X → y.val.1.val = T.x.val.1.val → (L.project X : 𝔸) = (X : 𝔸) →
      L.z = L.ray y (L.project X) → L.OnRay y (L.project X) →
      ∃ J : L.Branch B (L.project X), ∀ x, ∃ b, J.Reads y (φ x) x b

namespace Expansion
variable {F : Set C.walls.I → A.Q → U → ℂ} (E : Expansion B C F)
  {v : U} {c d : Set C.walls.I} {X : R.cartanZeroLieAlgebra H} {i : Fin T.roots.card}

include E
set_option maxHeartbeats 2200000

theorem noncompact (hx : C.M X = v) (hv : v ∈ C.walls.simple) (hi : C.form i v = 0)
    (ha : R.IsNoncompactImaginaryCartanRoot H (T.root i))
    (hc : v ∈ closure (C.walls.sector c)) (hd : v ∈ closure (C.walls.sector d))
    (hic : i ∈ c) (hid : i ∉ d) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : A.Q, Jet B x (r • v) (F c x - F d x) := by
  let S := C.rootRay hx hv hi ha
  obtain ⟨H', P', L, y, hrank, hD, hμ, hh, hν, hα, hs, hy, hX, hz, hray⟩ :=
    S.exists_wall T.d T.μ T.h T.ν T.compatible
  have hv' : C.M X ∈ C.walls.simple := hx.symm ▸ hv
  obtain ⟨J, hJ⟩ := E.target X hv' H' P' L y hrank hD hμ hh hν hs hy hX hz hray
  filter_upwards [J.small, self_mem_nhdsWithin] with r hsmall hr x
  obtain ⟨a, hne, he⟩ := E.source x
  obtain ⟨b, hb⟩ := hJ x
  rw [← hν] at he
  have hφ : R.schwartzSpace L.d (E.φ x) := hD.symm ▸ E.schwartz x
  have cmp := J.comparison S hα hs hray hφ hb C.onto hne hx hv
    (i := i) (C.pull i) hc hd hic hid (he c) (he d) hr hsmall
  exact (Jet.sub_iff (E.smooth c x) (E.smooth d x)).mpr (cmp.words (E.smooth c x) (E.smooth d x))

variable [FiniteDimensional ℝ U]

theorem smooth_wall (hx : C.M X = v) (hr : T.Avoids X)
    (hc : v ∈ closure (C.walls.sector c)) (hd : v ∈ closure (C.walls.sector d)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : A.Q, Jet B x (r • v) (F c x - F d x) := by
  filter_upwards [self_mem_nhdsWithin] with r hr0 x
  obtain ⟨a, hne, he⟩ := E.source x
  refine (Jet.sub_iff (E.smooth c x) (E.smooth d x)).mpr ?_
  intro n u
  have eq := T.equal hr hx C.onto hc hd (E.schwartz x) hne (he c) (he d)
    (E.smooth c x) (E.smooth d x) n
  refine EllipticFamily.Word.zero.congr ?_
  filter_upwards [(Wall.dilation hr0).eventually eq] with t ht
  rw [smul_smul, ht, sub_self]

/-- All incident sectors are controlled, in either orientation. -/
theorem across : Across B C.walls F := by
  intro v hv c d hne hc hd
  obtain ⟨X, hx⟩ := C.onto v
  have hn : ¬∀ i : Fin T.roots.card, C.form i v ≠ 0 := hv.1
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  by_cases h : R.IsNoncompactImaginaryCartanRoot H (T.root i)
  · have hi' : C.walls.form i v = 0 := hi
    rcases Walls.opposite hv hi' hc hd hne with ⟨hic, hid⟩ | ⟨hid, hic⟩
    · exact E.noncompact hx hv hi h hc hd hic hid
    · filter_upwards [E.noncompact hx hv hi h hd hc hid hic] with r hr x
      have hneg := (hr x).mul (a := fun _ => (-1 : ℂ)) contDiffAt_const
      rw [show (fun _ : U => (-1 : ℂ)) = -(1 : U → ℂ) from rfl, neg_one_mul, neg_sub] at hneg
      exact hneg
  · exact E.smooth_wall hx (C.avoids hx hv hi h) hc hd

end Expansion
end Cayley

namespace ArchOrbital.Chamber.EllipticFamily
variable (B) {i : B.I} (S : (B.piece i).Sectors)

theorem jump_of_across [FiniteDimensional ℝ (B.piece i).base.E]
    (h : Cayley.Across B S.walls S.extend) : B.Jump S := by
  apply B.jump_of_words S
  rintro c d ⟨v, hv, hc, hd⟩
  by_cases hne : c = d
  · subst d
    refine ⟨v, hv, hc, hc, fun x n u => EllipticFamily.Word.zero.congr ?_⟩
    exact Eventually.of_forall fun _ => (sub_self _).symm
  obtain ⟨r, hr, he⟩ := ((eventually_mem_nhdsWithin.and (h v hv c d hne hc hd))).exists
  refine ⟨r • v, Walls.smul_simple hr hv, Walls.smul_sector_closure hr hc,
    Walls.smul_sector_closure hr hd, fun x => ?_⟩
  exact (Cayley.Jet.sub_iff (S.smooth c x) (S.smooth d x)).mp (he x)

end ArchOrbital.Chamber.EllipticFamily
end Langlands.Endoscopy.GeometricTransfer
