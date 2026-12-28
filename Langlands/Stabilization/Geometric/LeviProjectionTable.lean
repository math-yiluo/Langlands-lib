import Langlands.Stabilization.Geometric.StableProjectionSpace
import Langlands.Stabilization.Geometric.OrbitalHaarFactors
import Langlands.Stabilization.Geometric.LeviStableGerms

/-! # Stable orbital values indexed by distinct local projections -/

noncomputable section
set_option autoImplicit false

open Filter Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped Classical CategoryTheory.MonObj

universe u w t
namespace Langlands.Stabilization.Geometric.HaarFamily
open GeometricTests RegularOrbit LeviMeasuredPlaces GermTensor

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V} {D : LeviMeasuredPlaces.{u,w} ζ K}
    (P : HaarFamily W V) (h : D.CoversRegular)

abbrev weights (D : LeviMeasuredPlaces.{u,w} ζ K) := (D.shifted (P.reference D)).weight

def projectionRows (i : V) (a : StableProjection ζ V i) : (D.places.tests i).Index →₀ ℂ :=
  localSum h (P.weights D) i a.property.choose

theorem projectionRows_eq (i : V) (δ : ζ.RegularStableClass V) :
    P.projectionRows h i (componentsOf δ i) = localSum h (P.weights D) i δ :=
  localSum_eq h (P.weights D) i (componentsOf δ i).property.choose_spec

abbrev projectionTests := D.localRows (I := StableProjection ζ V) (P.projectionRows h)

variable (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)

include hV in
theorem joint_iff_support (r : ∀ i, StableProjection ζ V i) :
    Joint r ↔ D.RowInDomain (I := StableProjection ζ V) (P.projectionRows h) r := by
  constructor
  · intro hr
    obtain ⟨δ,rfl⟩ := joint_surjective hV r hr
    have hd := (regularRows_domain hV (localChoices h) (localRatios h (P.weights D)) δ).mpr
      (admissible hV δ)
    intro q hq
    apply hd q
    exact Fintype.mem_piFinset.mpr fun i =>
      (congrArg (fun f => q i ∈ f.support) (P.projectionRows_eq h i δ)).mp
        (Fintype.mem_piFinset.mp hq i)
  · intro hr
    let t := fun i => (r i).property.choose
    have he : (fun i => componentsOf (t i) i) = r :=
      funext fun i => Subtype.ext (r i).property.choose_spec
    rw [← he,joint_iff]
    exact meetsHeight_of_row h (P.weights D) hV t hr

variable {hV} {B : DistributionBasis ζ V (hecke ζ V hV ((centralHeight W).2.2.2 V) K)}
    (N : B.RegularNormalization) (hw : P.OnLifts N)

def multiplier (hw : P.OnLifts N) : ζ.RegularStableClass V → ℂˣ :=
  (P.factors D N h hw).choose

/-- Read a stable class on the product of the local index sets. Off the
joint height domain the extension is zero. -/
def table (hw : P.OnLifts N) : stableTarget B →ₗ[ℂ] ((∀ i, StableProjection ζ V i) → ℂ) :=
  LinearMap.pi fun r => if hr : Joint r then
    (LinearMap.proj ((projectionEquiv hV).symm ⟨r,hr⟩)).comp
      (scaledRead N (P.multiplier h N hw)) else 0

theorem table_components (x : stableTarget B) (δ : ζ.RegularStableClass V) :
    P.table h N hw x (componentsOf δ) = scaledRead N (P.multiplier h N hw) x δ := by
  rw [table,LinearMap.pi_apply,dite_eq_left (joint_components δ)]
  change scaledRead N _ x ((projectionEquiv hV).symm (projectionEquiv hV δ)) = _
  rw [Equiv.symm_apply_apply]

theorem table_injective : Function.Injective (P.table h N hw) := by
  intro x y e
  apply scaledRead_injective N (P.multiplier h N hw)
  funext δ
  rw [← P.table_components h N hw,← P.table_components h N hw,e]

variable (l : GlobalLeviEmbedding M G) (s : Finset V)
    (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V) (c : l.Center Z W)

theorem projected_values (f : D.places.functions l s) (t : V → ζ.RegularStableClass V) :
    D.rowValues (I := StableProjection ζ V) (P.projectionRows h) l s f
        (fun i => componentsOf (t i) i) =
      D.rowValues (I := fun _ => ζ.RegularStableClass V) (localSum h (P.weights D)) l s f t := by
  rw [D.rowValues_eq,D.rowValues_eq]
  simp only [tensorRows,LinearMap.pi_apply,P.projectionRows_eq]

theorem table_span (f : D.places.functions l s) (r : ∀ i, StableProjection ζ V i)
    (hr : Joint r) :
    P.table h N hw (D.stableSpan l s hV hp c B f) r =
      D.rowValues (I := StableProjection ζ V) (P.projectionRows h) l s f r := by
  obtain ⟨δ,rfl⟩ := joint_surjective hV r hr
  rw [P.table_components]
  exact (stableSpan_read l s hp hV c N (localChoices h) (localRatios h (P.weights D))
    (admissible hV) (P.multiplier h N hw) (P.factors D N h hw).choose_spec f δ).symm.trans
      (P.projected_values h l s f (fun _ => δ)).symm

include hw in
theorem span_eq_iff (f g : D.places.functions l s) :
    D.stableSpan l s hV hp c B f = D.stableSpan l s hV hp c B g ↔
      ∀ r : ∀ i, StableProjection ζ V i, Joint r →
        D.rowValues (I := StableProjection ζ V) (P.projectionRows h) l s f r =
        D.rowValues (I := StableProjection ζ V) (P.projectionRows h) l s g r := by
  constructor
  · intro he r hr
    rw [← P.table_span h N hw l s hp c f r hr,← P.table_span h N hw l s hp c g r hr,he]
  · intro he
    apply P.table_injective h N hw
    funext r
    by_cases hr : Joint r
    · rw [P.table_span h N hw l s hp c f r hr,P.table_span h N hw l s hp c g r hr,he r hr]
    · simp only [table,LinearMap.pi_apply,dite_eq_right hr,LinearMap.zero_apply]

section Germ
variable (L : ∀ i, Filter (StableProjection ζ V i))

include hV in
theorem eventually_joint (i : M.Index) (base : W.domain V (M.indices V i))
    (hs : ∀ v, ∀ᶠ a in L v, ∃ q ∈ (P.projectionRows h v a).support, D.AtLevel i base v q) :
    ∀ᶠ r in Filter.pi L, Joint r := by
  refine (eventually_pi hs).mono fun r hr => ?_
  choose q hq ht using hr
  refine ⟨⟨D.components q,D.tuple q⟩,D.domain_of_level hV i base q ht,?_⟩
  intro v
  obtain ⟨δ,hδ⟩ := (r v).property
  have he : r v = componentsOf δ v := Subtype.ext hδ.symm
  have hm := hq v
  rw [he,P.projectionRows_eq] at hm
  obtain ⟨b,hb⟩ := ((localChoices h δ).mem_support hV (localRatios h (P.weights D) δ) v _).mp hm
  refine ⟨b.val,hδ ▸ b.property,?_⟩
  change (⟨(D.argument v (q v)).j,(D.argument v (q v)).y⟩ :
    (M.localGroup v.val).toMultipleGroup.points) ∈ b.val
  rw [← hb]
  exact (localChoices h δ).mem v b

variable {Γ : V → Type t} (R : ∀ i, (P.projectionTests h i).Q →ₗ[ℂ] (Γ i → ℂ))
    (j : ∀ i, Γ i)
    (hg : ∀ i, (LinearMap.proj (j i)).comp (R i) ∈ geometricAt (P.projectionTests h i) (L i))

/-- A product of local geometric functionals on the stable quotient. -/
def projectionGerm : stableTarget B →ₗ[ℂ] ℂ :=
  (measured (P.projectionTests h) L R j hg).comp
    ((toGerm (Filter.pi L)).comp (P.table h N hw))

theorem projectionGerm_congr {x y : stableTarget B}
    (e : ∀ᶠ r in Filter.pi L, P.table h N hw x r = P.table h N hw y r) :
    P.projectionGerm h N hw L R j hg x = P.projectionGerm h N hw L R j hg y :=
  congrArg (measured (P.projectionTests h) L R j hg) (Germ.coe_eq.mpr e)

variable (hl : ∀ᶠ r in Filter.pi L, Joint r)

include hl in
theorem projectionGerm_apply (f : D.places.functions l s) :
    P.projectionGerm h N hw L R j hg (D.stableSpan l s hV hp c B f) =
      distributionProduct (P.projectionTests h) R
        (D.rowValues (I := StableProjection ζ V) (P.projectionRows h) l s f) j := by
  have e : toGerm (Filter.pi L) (P.table h N hw (D.stableSpan l s hV hp c B f)) =
      toGerm (Filter.pi L) (D.rowValues (I := StableProjection ζ V) (P.projectionRows h) l s f) :=
    Germ.coe_eq.mpr (hl.mono fun r hr => P.table_span h N hw l s hp c f r hr)
  rw [projectionGerm,LinearMap.comp_apply,LinearMap.comp_apply,e]
  exact LeviEpsilon.measured_regular (P.projectionTests h) L R j hg D.places.embed
    D.places.faithful s (D.places.special l s) D.places.ordinary f

end Germ
end Langlands.Stabilization.Geometric.HaarFamily
