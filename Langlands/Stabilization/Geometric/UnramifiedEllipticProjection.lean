import Langlands.Stabilization.Geometric.UnramifiedClassProducts
import Langlands.Stabilization.Geometric.UnipotentSystemSeries

/-! # Projection of elliptic unipotent products by rational restriction -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V S : Finset (Place F)}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T} {B C : Type u}
    {A : CoefficientCase.{u,v,w,r} F}

namespace UnipotentSeries

variable (P : UnipotentSeries D B) (hc : UnipotentClassStatement.{u})
    (hl : UnipotentLabelEquivalenceStatement.{u})

/-- The actual basis index of a rational unipotent lift. -/
def ellipticIndex (b : B) : ↥D.ΓellUnip :=
  ⟨D.orbital (P.P.rep b).orbitalClass,
    (hc D P.K P.good _ (P.P.unip b)).2.1,P.P.unip b⟩

include hl in
theorem ellipticIndex_bijective : Function.Bijective (P.ellipticIndex hc) := by
  obtain ⟨E,hE⟩ := (hl D).2 P.K P.good
  have he : P.ellipticIndex hc = P.labels.trans E.symm := by
    funext b
    apply E.injective
    rw [Equiv.trans_apply,E.apply_symm_apply]
    exact Subtype.ext (((hE _).2 (P.P.rep b) rfl).trans (P.tag b).symm)
  rw [he]
  exact Equiv.bijective _

def ellipticEquiv : B ≃ ↥D.ΓellUnip :=
  Equiv.ofBijective _ (P.ellipticIndex_bijective hc hl)

namespace Restriction

variable [DecidableEq (Place F)] {Y : A.Enlargement S}
    {P : UnipotentSeries A.D B} {Q : UnipotentSeries Y.D C} (R : Restriction Y P Q)

/-- Restriction on the elliptic unipotent basis, with the component
tag recovered from the rational label equivalence. -/
def projectIndex (e : ↥Y.D.ΓellUnip) : ↥A.D.ΓellUnip :=
  P.ellipticIndex hc (R.old ((Q.ellipticEquiv hc hl).symm e))

theorem projectIndex_surjective : Function.Surjective (R.projectIndex hc hl) :=
  (P.ellipticIndex_bijective hc hl).surjective.comp
    (R.onto.comp (Q.ellipticEquiv hc hl).symm.surjective)

theorem index_product (b : C) :
    Y.I.product (P.ellipticIndex hc (R.old b)).val (R.added b) =
      (Q.ellipticIndex hc b).val := by
  change Y.I.product (A.D.orbital (P.P.rep (R.old b)).orbitalClass) _ =
    Y.D.orbital (Q.P.rep b).orbitalClass
  rw [R.factors]
  exact Finsupp.single_left_injective (one_ne_zero : (1 : ℂ) ≠ 0)
    ((Y.I.pair_eq _ _).symm.trans (Y.P.pair_orbital _ _))

theorem product_eq_iff (e : ↥Y.D.ΓellUnip) (a : A.D.Γ) (k : A.Z.unramifiedClasses A.V S) :
    Y.I.product a k = e.val ↔ a = (R.projectIndex hc hl e).val ∧
      k = R.added ((Q.ellipticEquiv hc hl).symm e) := by
  let b := (Q.ellipticEquiv hc hl).symm e
  have he : Y.I.product (R.projectIndex hc hl e).val (R.added b) = e.val :=
    (R.index_product hc b).trans (congrArg Subtype.val ((Q.ellipticEquiv hc hl).apply_symm_apply e))
  rw [← he]
  exact ⟨fun h => Prod.mk.inj (Y.I.product_injective
    (a₁ := (a,k)) (a₂ := ((R.projectIndex hc hl e).val,R.added b)) h),
    fun h => congrArg₂ Y.I.product h.1 h.2⟩

include R hc hl in
theorem projects_unipotent (a : A.D.Γ) (k : A.Z.unramifiedClasses A.V S)
    (he : Y.I.product a k ∈ Y.D.ΓellUnip) : a ∈ A.D.ΓellUnip := by
  let e : ↥Y.D.ΓellUnip := ⟨_,he⟩
  rw [((R.product_eq_iff hc hl e a k).mp rfl).1]
  exact (R.projectIndex hc hl e).property

include R hc hl in
theorem elliptic_unipotent_iff (a : A.D.Γ) :
    a ∈ A.D.ΓellUnip ↔ ∃ k, Y.I.product a k ∈ Y.D.ΓellUnip := by
  refine ⟨fun ha => ?_,fun ⟨k,hk⟩ => R.projects_unipotent hc hl a k hk⟩
  obtain ⟨e,he⟩ := R.projectIndex_surjective hc hl ⟨a,ha⟩
  refine ⟨R.added ((Q.ellipticEquiv hc hl).symm e),?_⟩
  have eq := (R.product_eq_iff hc hl e a _).mpr ⟨(congrArg Subtype.val he).symm,rfl⟩
  rw [eq]
  exact e.property

end Restriction
end UnipotentSeries

namespace CoefficientCase.Enlargement

variable [DecidableEq (Place F)] {Y : A.Enlargement S}

/-- A geometric condition only on the remaining elliptic classes. A point
of the enlarged orbit must restrict to an elliptic class and a bounded class.
The elliptic witness at the original places may use another rational lift. -/
def RemainingElliptic (Y : A.Enlargement S) : Prop :=
  ∀ a k (d : A.ζ.OrbitalClass S), Y.I.product a k = Y.D.orbital d →
    GlobalCentralTorus.IsGlobalElliptic A.G S d.val → Y.D.orbital d ∉ Y.D.Γunip →
    ∃ (z : A.G.Points S) (c : A.ζ.OrbitalClass A.V) (t : A.Z.unramifiedClasses A.V S),
      z ∈ d.val ∧ A.G.restrictPoints Y.P.subset z ∈ c.val ∧
      A.G.restrictPoints Finset.sdiff_subset z ∈ t.val ∧
      GlobalCentralTorus.IsGlobalElliptic A.G A.V c.val

theorem projects_of_remaining (h : Y.RemainingElliptic)
    (hc : UnipotentClassStatement.{u}) (hl : UnipotentLabelEquivalenceStatement.{u})
    {P : UnipotentSeries A.D B} {Q : UnipotentSeries Y.D C}
    (R : UnipotentSeries.Restriction Y P Q)
    (a : A.D.Γ) (k : A.Z.unramifiedClasses A.V S)
    (he : Y.I.product a k ∈ Y.D.Γell) : a ∈ A.D.Γell := by
  by_cases hu : Y.I.product a k ∈ Y.D.Γunip
  · exact (R.projects_unipotent hc hl a k ⟨he,hu⟩).1
  obtain ⟨d,hd,eq⟩ := he
  obtain ⟨z,c,t,hz,hc,ht,hell⟩ := h a k d eq.symm hd (by rwa [eq])
  have hm := Y.P.productClass_mem c t z hc ht
  have hd' : Y.P.productClass c t = d :=
    Subtype.ext ((A.Z.orbit_eq_of_point hm).symm.trans (A.Z.orbit_eq_of_point hz))
  have hp : Y.I.product (A.D.orbital c) t = Y.I.product a k := by
    rw [← eq,← hd']
    exact Finsupp.single_left_injective (one_ne_zero : (1 : ℂ) ≠ 0)
      ((Y.I.pair_eq _ _).symm.trans (Y.P.pair_orbital _ _))
  exact ⟨c,hell,(Prod.mk.inj (Y.I.product_injective
    (a₁ := (A.D.orbital c,t)) (a₂ := (a,k)) hp)).1⟩

end CoefficientCase.Enlargement

end Langlands.Stabilization.Geometric
