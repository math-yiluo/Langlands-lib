import Langlands.Stabilization.Geometric.LeviMeasuredGerms
import Langlands.Stabilization.Geometric.LeviHeightRows

/-! Descent of geometric distributions to restricted orbital classes. -/

noncomputable section
set_option autoImplicit false
open Filter Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped Classical CategoryTheory.MonObj

universe u w v t r

namespace Langlands.Stabilization.Geometric
open GeometricTests

namespace GermTensor

variable (A : Tests.{u,w}) (B : Tests.{v,t}) (e : B.Index → A.Index)
    (R : A.Q →ₗ[ℂ] B.Q) (hr : Function.Surjective R)
    (he : ∀ i x, B.eval i (R x) = A.eval (e i) x) (L : Filter A.Index)
    (hl : ∀ᶠ j in L, j ∈ Set.range e)

/-- Pullback along restriction of orbital classes. -/
def pullDistribution (he : ∀ i x, B.eval i (R x) = A.eval (e i) x) :
    geometricAt B (comap e L) →ₗ[ℂ] geometricAt A L where
  toFun φ := ⟨φ.val.comp R, by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro x hx
    apply (Submodule.mem_dualAnnihilator _).mp φ.property
    exact eventually_comap.mpr (Eventually.mono hx fun j hj i h => by rw [he, h]; exact hj)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hr hl in
theorem pullDistribution_bijective :
    Function.Bijective (pullDistribution A B e R L he) := by
  have hv (x : A.Q) (h : R x ∈ vanishing B (comap e L)) : x ∈ vanishing A L := by
    refine (hl.and (eventually_comap.mp h)).mono ?_
    rintro _ ⟨⟨i,rfl⟩,hi⟩
    exact (he i x).symm.trans (hi i rfl)
  constructor
  · intro φ ψ hp
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := hr y
    exact DFunLike.congr_fun (congrArg Subtype.val hp) x
  intro φ
  obtain ⟨s,hs⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hr)
  have hs' (y : B.Q) : R (s y) = y := DFunLike.congr_fun hs y
  have hz (x : A.Q) (h : R x ∈ vanishing B (comap e L)) : φ.val x = 0 :=
    (Submodule.mem_dualAnnihilator _).mp φ.property x (hv x h)
  refine ⟨⟨φ.val.comp s, (Submodule.mem_dualAnnihilator _).mpr ?_⟩, ?_⟩
  · intro y hy
    exact hz (s y) (by rw [hs']; exact hy)
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  have h := hz (s (R x) - x) (by rw [map_sub, hs', sub_self]; exact Submodule.zero_mem _)
  rw [map_sub] at h
  exact sub_eq_zero.mp h

/-- Geometric distributions on the full quotient, at a filter carried by
the retained indices, descend uniquely to the restricted quotient. -/
def descend (hr : Function.Surjective R) (he : ∀ i x, B.eval i (R x) = A.eval (e i) x)
    (hl : ∀ᶠ j in L, j ∈ Set.range e) :
    geometricAt A L ≃ₗ[ℂ] geometricAt B (comap e L) :=
  (LinearEquiv.ofBijective _ (pullDistribution_bijective A B e R hr he L hl)).symm

theorem descend_apply (φ : geometricAt A L) (x : A.Q) :
    (descend A B e R L hr he hl φ).val (R x) = φ.val x :=
  DFunLike.congr_fun (congrArg Subtype.val
    ((descend A B e R L hr he hl).symm_apply_apply φ)) x

end GermTensor

namespace LeviMeasuredPlaces

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V} (D : LeviMeasuredPlaces.{u,w} ζ K)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (frame : HaarFrame.{u})
    (l : GlobalLeviEmbedding M G) (s : Finset V)
    (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V) (c : l.Center Z W)
    {Γ : V → Type t}

section Ordinary
variable (L : ∀ i, Filter (D.places.tests i).Index)
    (hl : ∀ᶠ q in Filter.pi L, D.tuple q ∈ W.domain V (D.components q))

def germRestriction (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (frame : HaarFrame.{u})
    (hl : ∀ᶠ q in Filter.pi L, D.tuple q ∈ W.domain V (D.components q)) :
    geometricAt (D.fullTests frame) (Filter.pi L) ≃ₗ[ℂ]
      geometricAt (D.heightTests hV frame) (comap Subtype.val (Filter.pi L)) :=
  GermTensor.descend (D.fullTests frame) (D.heightTests hV frame) Subtype.val
    (D.restrictClasses hV frame) (Filter.pi L) (D.restrictClasses_surjective hV frame)
    (fun a => D.restrictClasses_eval hV a frame) (hl.mono fun q h => ⟨⟨q,h⟩,rfl⟩)

theorem germRestriction_apply (N : ∀ i, (D.places.tests i).Q →ₗ[ℂ] (Γ i → ℂ)) (j : ∀ i, Γ i)
    (h : ∀ i, (LinearMap.proj (j i)).comp (N i) ∈ geometricAt (D.places.tests i) (L i))
    (f : D.places.functions l s) :
    (D.germRestriction L hV frame hl (D.fullGerm frame L N j h)).val
        (D.restrictClasses hV frame (D.fullClass l s hp hV c frame f)) =
      distributionProduct D.places.tests N (D.places.regular l s f) j := by
  refine Eq.trans ?_ (D.fullGerm_apply l s hp hV c frame L N j h f)
  exact DFunLike.congr_fun (congrArg Subtype.val
    ((D.germRestriction L hV frame hl).symm_apply_apply (D.fullGerm frame L N j h)))
    (D.fullClass l s hp hV c frame f)

end Ordinary

section Rows
variable {I : V → Type r} (d : ∀ i, I i → (D.places.tests i).Index →₀ ℂ)
    (L : ∀ i, Filter (I i)) (hl : ∀ᶠ y in Filter.pi L, D.RowInDomain d y)

def rowGermRestriction (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (frame : HaarFrame.{u})
    (hl : ∀ᶠ y in Filter.pi L, D.RowInDomain d y) :
    geometricAt (D.fullRows d frame) (Filter.pi L) ≃ₗ[ℂ]
      geometricAt (D.heightRows d hV frame) (comap Subtype.val (Filter.pi L)) :=
  GermTensor.descend (D.fullRows d frame) (D.heightRows d hV frame) Subtype.val
    (D.restrictRowClasses d hV frame) (Filter.pi L) (D.restrictRowClasses_surjective d hV frame)
    (D.restrictRowClasses_eval d hV frame) (hl.mono fun y h => ⟨⟨y,h⟩,rfl⟩)

theorem rowGermRestriction_apply (N : ∀ i, (D.localRows d i).Q →ₗ[ℂ] (Γ i → ℂ)) (j : ∀ i, Γ i)
    (h : ∀ i, (LinearMap.proj (j i)).comp (N i) ∈ geometricAt (D.localRows d i) (L i))
    (f : D.places.functions l s) :
    (D.rowGermRestriction d L hV frame hl (D.rowGerm frame d L N j h)).val
        (D.restrictRowClasses d hV frame (D.rowClass d l s hp hV c frame f)) =
      distributionProduct (D.localRows d) N (D.rowValues d l s f) j := by
  unfold rowGermRestriction
  rw [GermTensor.descend_apply, D.rowGerm_apply]

end Rows

section Level
variable (i : M.Index) (base : W.domain V (M.indices V i))

/-- The argument lies in the indicated component and has the indicated
local height modulo the centre. -/
def AtLevel (w : V) (q : (D.places.tests w).Index) : Prop :=
  ∃ y : M.factorPoints i w.val,
    (⟨(D.argument w q).j, (D.argument w q).y⟩ :
      (M.localGroup w.val).toMultipleGroup.points) = ⟨M.indices V i w, y⟩ ∧
    W.quotientHeight i (M.localHeight i w.val y).toAdd =
      W.quotientHeight i (M.localHeight i w.val (base.val w)).toAdd

include hV in
theorem domain_of_level (q : ∀ w, (D.places.tests w).Index)
    (h : ∀ w, D.AtLevel i base w (q w)) :
    D.tuple q ∈ W.domain V (D.components q) := by
  choose y hy ht using h
  let pack : (∀ w : V, (M.localGroup w.val).toMultipleGroup.points) → M.Points V :=
    fun z => ⟨fun w => (z w).1, fun w => (z w).2⟩
  have he : (⟨D.components q, D.tuple q⟩ : M.Points V) = ⟨M.indices V i, y⟩ :=
    congrArg pack (funext hy)
  apply (congrArg (fun z : M.Points V => z.2 ∈ W.domain V z.1) he).mpr
  have hb : base.val ∈ W.componentDomain V i :=
    (congrArg (fun U => base.val ∈ U) (W.domain_indices hV i)).mp base.property
  change y ∈ W.domain V (M.indices V i)
  rw [W.domain_indices hV]
  apply (W.mem_componentDomain_iff i V _).mpr
  replace hb := (W.mem_componentDomain_iff i V _).mp hb
  let g : M.ComponentPoints V (M.indices V i) := fun w => y w
  change W.quotientHeight i (M.height V i g).toAdd = 0
  rw [M.height_eq_sumHeight] at hb ⊢
  unfold sumHeight at hb ⊢
  rw [map_sum] at hb ⊢
  refine Eq.trans ?_ hb
  exact Finset.sum_congr rfl fun w _ => ht w

include hV in
theorem eventually_domain (L : ∀ w, Filter (D.places.tests w).Index)
    (h : ∀ w, ∀ᶠ q in L w, D.AtLevel i base w q) :
    ∀ᶠ q in Filter.pi L, D.tuple q ∈ W.domain V (D.components q) :=
  (eventually_pi h).mono (D.domain_of_level hV i base)

include hV in
theorem eventually_rowInDomain {I : V → Type r}
    (d : ∀ w, I w → (D.places.tests w).Index →₀ ℂ) (L : ∀ w, Filter (I w))
    (h : ∀ w, ∀ᶠ y in L w, ∀ q ∈ (d w y).support, D.AtLevel i base w q) :
    ∀ᶠ y in Filter.pi L, D.RowInDomain d y := by
  refine (eventually_pi h).mono fun y hy q hq => D.domain_of_level hV i base q ?_
  exact fun w => hy w _ (Fintype.mem_piFinset.mp hq w)

end Level
end LeviMeasuredPlaces
end Langlands.Stabilization.Geometric
