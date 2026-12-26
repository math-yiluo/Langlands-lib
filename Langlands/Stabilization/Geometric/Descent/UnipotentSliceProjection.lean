import Langlands.Stabilization.Geometric.Descent.ProjectionPresentation
import Langlands.Stabilization.Geometric.Descent.SystemSlice
import Langlands.Stabilization.Geometric.UnipotentSystemSeries
import Langlands.Stabilization.Geometric.UnipotentRawProjection

/-! # Projection on a descendant at the levels induced by a bounded lift -/

noncomputable section

open Langlands.Global Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

open Descent

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)}

/-- The restricted product property tests uniform inclusion of the distinguished
subgroups, even if the original condition only tests individual adelic points. -/
theorem Descent.integral_of_adelicLevels {i : H.Index} {L : Levels (H.component i).G}
    (h : AdelicLevels L) : ∀ᶠ v in cofinite, H.integralLevels i v ≤ L v := by
  have hx (v : Place F) : ∃ x ∈ H.integralLevels i v,
      x ∈ L v → H.integralLevels i v ≤ L v := by
    by_cases hv : H.integralLevels i v ≤ L v
    · exact ⟨1, Subgroup.one_mem _, fun _ => hv⟩
    · have hn' : ∃ x, x ∈ H.integralLevels i v ∧ x ∉ L v := by
        by_contra! hn
        exact hv fun x hx => hn x hx
      obtain ⟨x, hx, hn⟩ := hn'
      exact ⟨x, hx, fun h' => (hn h').elim⟩
  choose x hi he using hx
  obtain ⟨g, hg⟩ := (H.restricted_integralLevels i x).mpr (Eventually.of_forall hi)
  filter_upwards [h g] with v hv
  exact he v (hg v ▸ hv)

namespace UnipotentSeries.RawSource

variable {Z : GlobalCentralTorus H} {ζ : Z.Character} {U : GeometricTests ζ S}
    {D : DistributionBasis ζ S U} {C : CoefficientFamilies.{u,v,w,r} D}
    {L : ∀ i, Levels (H.component i).G} {a : RawInvariant ζ S}
    (ha : RawSource C L a)

include ha in
theorem good (i : H.Index) : HyperspecialOutside S (L i) := by
  cases ha with
  | kernel _ hL _ _ _ => exact hL i

include ha in
theorem adelic (i : H.Index) : AdelicLevels (L i) := by
  cases ha with
  | kernel _ _ hL _ _ => exact adelicLevels_of_integral (G := H) (i := i) (hL i)

include ha in
theorem throughQuotient (l : H.Index) : a.ThroughQuotient C l L := by
  cases ha with
  | @kernel Q q χ T D C K a arch good levels bounded projection =>
    apply (RawInvariant.throughQuotient_iff _ _ _ _).mpr
    intro e he hadm
    exact (RawInvariant.projection_toKernel_iff (q := q) _ _ _ _).mpr
      (projection e.val ⟨he, D.ΓunipAt_subset _ e.property⟩ hadm)

include ha in
/-- Retain the raw function and the coefficient family at a second system of
hyperspecial levels with the same set of exceptional places. -/
theorem changeLevels (hp : UnipotentRawProjectionStatement.{u,v,w,r,u})
    (hf : ∀ v, (H.rationalUnipotentLabels {v}).Finite)
    (L' : ∀ i, Levels (H.component i).G) (hg : ∀ i, HyperspecialOutside S (L' i))
    (hi : ∀ i, AdelicLevels (L' i)) : RawSource C L' a := by
  have hfin (v : FinitePlace F) (_ : Sum.inr v ∉ S) := hf (Sum.inr v)
  have hint := fun i => integral_of_adelicLevels (H := H) (i := i) (hi i)
  cases ha with
  | @kernel Q q χ T D C K a arch good levels bounded projection =>
    refine .kernel (q := q) arch hg hint bounded ?_
    intro e he hadm
    exact ((hp L' arch hg hint hfin q D a C).1 e he.2).mpr
      (((hp L arch good levels hfin q D a C).1 e he.2).mp (projection e he hadm))

include ha in
/-- The coefficient at a measured pure representative is uniquely fixed by
its ratio to the basis, independently of the original choice of levels. -/
theorem coefficient (hp : UnipotentRawProjectionStatement.{u,v,w,r,u})
    (hf : ∀ v, (H.rationalUnipotentLabels {v}).Finite) (hc : C.EllipticInputs)
    {l : H.Index} {hb : UnipotentBoundedStatement.{u}}
    {hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S}
    (M : UnipotentIndices.Ratios D l hb hS) (b : ↥(UnipotentIndices H S l)) :
    C.aEll (D.orbital (M.lifts.rep b).orbitalClass) = M.rawAt a b * (M.ratio b : ℂ) := by
  cases ha with
  | @kernel Q q χ T D C K a arch good levels bounded projection =>
    have h := hp L arch good levels (fun v _ => hf (Sum.inr v)) q D a C
    have hm := M.lifts.unip b
    have he := (h.2 hc projection).1 _ hm
    exact ((h.1 _ hm).mp he).2.2 _ rfl _ _ (M.realizes b)

end UnipotentSeries.RawSource

namespace Descent.SystemSlice

variable {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} {d : RationalFibre q (A.semisimple e)}
    {hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S}
    {P : CoefficientSystem.{u,v,w,r} F} {X : P.Resolved}
    {p : RationalFibre.BoundedRep K d} (Y : SystemSlice X hS p) (B : X.RawFamilies)

/-- Modify just the distinguished component of the levels of the descendant
case, using the original conjugator of the bounded representative. -/
def levels : ∀ i, Levels (Y.H.component i).G :=
  Function.update (B.K Y.mem) Y.l (Y.E.levels (K p.i) p.g)

theorem levels_atLift : Y.levels B Y.l = Y.E.levels (K p.i) p.g :=
  Function.update_self _ _ _

theorem levels_hyperspecial (h : HyperspecialOutside S (Y.E.levels (K p.i) p.g))
    (i : Y.H.Index) : HyperspecialOutside S (Y.levels B i) := by
  by_cases hi : i = Y.l
  · subst i
    rw [levels_atLift]
    exact h
  · unfold levels
    rw [Function.update_of_ne hi]
    exact (B.source Y.mem).good i

theorem levels_adelic (h : AdelicLevels (K p.i)) (i : Y.H.Index) : AdelicLevels (Y.levels B i) := by
  by_cases hi : i = Y.l
  · subst i
    rw [levels_atLift]
    exact Y.E.adelicLevels h p.g
  · unfold levels
    rw [Function.update_of_ne hi]
    exact (B.source Y.mem).adelic i

theorem projection (hp : UnipotentRawProjectionStatement.{u,v,w,r,u})
    (h : HyperspecialOutside S (Y.E.levels (K p.i) p.g)) (ha : AdelicLevels (K p.i)) :
    (B.a Y.mem).ThroughQuotient Y.data.C Y.l (Y.levels B) :=
  ((B.source Y.mem).changeLevels hp (B.finite Y.mem) (Y.levels B)
    (Y.levels_hyperspecial B h) (Y.levels_adelic B ha)).throughQuotient Y.l

end Descent.SystemSlice

end Langlands.Stabilization.Geometric
