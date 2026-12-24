import Langlands.Stabilization.Geometric.Descent.DescendantProjection
import Langlands.Stabilization.Geometric.Descent.InvariantSliceSum

/-! # Adelic conjugators and the levels on a rational slice -/

noncomputable section

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {i : G.Index}
    {s : (G.component i).points} {l : H.Index}

theorem adelicLevels_of_integral {K : Levels (G.component i).G}
    (hint : ∀ᶠ v in cofinite, G.integralLevels i v ≤ K v) : AdelicLevels K := by
  intro g
  filter_upwards [hint, G.eventually_mem_integralLevels i g] with v hv hg using hv hg

namespace GlobalDescendant

variable (E : GlobalDescendant q s H l) {K : Levels (G.component i).G}

/-- The inherited character has the same restriction on bounded subgroups. -/
theorem character_trivial_iff (χ : q.globalKernel.Character) :
    (E.character χ).TrivialOnBoundedOutside S ↔ χ.TrivialOnBoundedOutside S := by
  unfold GlobalCentralTorus.Character.TrivialOnBoundedOutside GlobalCentralTorus.Character.atPlace
  rw [E.character_eq]
  rfl

/-- Replace a conjugator by one supported on finitely many places, preserving
all the pulled-back levels, including the levels inside `S`. -/
theorem exists_levelLift (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (hK : HyperspecialOutside S K) (ha : AdelicLevels K) (hs : BoundedOutside S s)
    (g : AdelicGroupPoints F (G.component i).G) (hg : ConjugatesOutside S K s g) :
    ∃ a ∈ CentralQuotient.levelLifts (q.map i) S K (rationalPoints.map (q.map i) s),
      E.levels K a = E.levels K g := by
  let x := fun v => atPlace F (G.component i).G v g
  let y := fun v => if x v ∈ K v then 1 else x v
  have hy : ∀ᶠ v in cofinite, y v = 1 := (ha g).mono fun _ h => ite_eq_left h
  obtain ⟨a, he⟩ := (G.restricted_integralLevels i y).mpr
    (hy.mono fun v h => h.symm ▸ (G.integralLevels i v).one_mem)
  have ht (v : Place F) (u : PlaceGroupPoints F (G.component i).G v) :
      atPlace F _ v a * u * (atPlace F _ v a)⁻¹ ∈ K v ↔ x v * u * (x v)⁻¹ ∈ K v := by
    rw [he v]
    unfold y
    split_ifs with h
    · rw [one_mul, inv_one, mul_one, (K v).mul_mem_cancel_right ((K v).inv_mem h),
        (K v).mul_mem_cancel_left h]
    · rfl
  rw [(q.toCentralExtension.componentQuotient i).levelLifts_eq hS hK hs]
  refine ⟨a, ⟨hy.mono fun v h => (he v).trans h, fun v hv => (ht v _).mpr (hg v hv)⟩, ?_⟩
  funext v
  ext u
  rw [E.mem_levels, E.mem_levels]
  exact ht v _

end GlobalDescendant

namespace InvariantSliceData

variable {χ : q.globalKernel.Character} {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {e : A.Γ} {d : RationalFibre q (A.semisimple e)} {K : ∀ i, Levels (G.component i).G}
    {hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S}
    {p : RationalFibre.BoundedRep K d} {E : GlobalDescendant q p.s H l}
    (B : InvariantSliceData.{u,v,w,r} hS p E)

/-- Use the levels cut out by the original conjugator of the bounded lift. -/
def descendantLevels (hK : HyperspecialOutside S (K p.i)) (ha : AdelicLevels (K p.i))
    (L : ∀ j, Levels (H.component j).G) (hl : L l = E.levels (K p.i) p.g)
    (hL : ∀ j, HyperspecialOutside S (L j))
    (U : ∀ V : Finset (Place F), Nonempty (H.UnipotentRepresentatives V)) :
    B.term.DescendantLevels K :=
  let h := E.exists_levelLift hS hK ha p.bounded p.g p.conjugates
  ⟨h.choose, h.choose_spec.1, L, hl.trans h.choose_spec.2.symm, hL, U⟩

end InvariantSliceData
end Langlands.Stabilization.Geometric.Descent
