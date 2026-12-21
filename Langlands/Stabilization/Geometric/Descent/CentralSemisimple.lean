import Langlands.GroupScheme.Reductive.FiniteProductHomKernel
import Langlands.Stabilization.Geometric.Descent.LocalClassFibre
import Langlands.Stabilization.Geometric.Descent.RationalComponentRatio
import Langlands.Stabilization.Geometric.AdmissibleTests

/-! # Central semisimple parts in a quotient by an induced torus -/

noncomputable section

open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme Global

section Field

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
open _root_.CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry

variable {F : Type u} [Field F] [CharZero F] {Z : CommGroupScheme (Spec (CommRingCat.of F))}
    {G Q : GroupScheme (Spec (CommRingCat.of F))} {i : Z.toGrp ⟶ G} {q : G ⟶ Q}

/-- Centrality as a section of the scheme-theoretic centre. -/
def CentralSection (x : rationalPoints G) : Prop :=
  x ∈ (GroupScheme.center G).carrier (Over.mk (𝟙 _))

omit [CharZero F] in
theorem CentralSection.of_isConj {x y : rationalPoints G} (hx : CentralSection x)
    (h : IsConj x y) : CentralSection y := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  rw [← (commute_of_mem_center hx g).eq, mul_inv_cancel_right]
  exact hx

/-- The identity of the whole group factors through the neutral centralizer
of a central section. -/
theorem CentralSection.neutral_section {x : rationalPoints G} (hx : CentralSection x)
    (hG : IsConnectedReductive G) :
    ∃ s : G ⟶ identityComponent (fullCentralizer hG x).group, s ≫ neutralι hG x = 𝟙 G := by
  let := hG.connectedSpace
  have hr : SubgroupFunctor.range (𝟙 G) ≤ G.pointCentralizer x := by
    intro T t _
    rw [mem_pointCentralizer]
    exact (hx T (toUnit T) t).eq.symm
  let f := (fullCentralizer hG x).represents.factorHom (𝟙 G) hr
  refine ⟨IdentityComponent.factor _ f, ?_⟩
  rw [neutralι, ← Category.assoc, IdentityComponent.factor_identityComponentι]
  exact (fullCentralizer hG x).represents.factorHom_comp _ _

omit [CharZero F] in
theorem CentralQuotient.central_map (h : CentralQuotient i q)
    {x : rationalPoints G} (hx : CentralSection x) :
    CentralSection (rationalPoints.map q x) := by
  let := h.quotient.1
  let := h.quotient.2.1
  exact mem_center_comp_of_flat_surjective q hx

/-- Reflection uses the equality of neutral preimages in the component comparison. -/
theorem CentralQuotient.central_map_iff (hcomp : RationalComponentRatioStatement.{u})
    (h : CentralQuotient i q) (x : rationalPoints G) :
    CentralSection (rationalPoints.map q x) ↔ CentralSection x := by
  refine ⟨fun hx => ?_, h.central_map⟩
  obtain ⟨s, hs⟩ := hx.neutral_section h.target
  intro T a t
  have ht : t ∈ (SubgroupFunctor.range (neutralι h.source x)).carrier T := by
    rw [(hcomp F Z G Q i q h x).1, range_descendantι, SubgroupFunctor.mem_comap]
    refine SubgroupFunctor.mem_range.mpr ⟨t ≫ q.hom.hom ≫ s.hom.hom, ?_⟩
    simp only [Category.assoc, ← Grp.comp_hom_hom, hs, Category.comp_id]
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp ht
  have ht' : y ≫ (neutralι h.source x).hom.hom ∈ (G.pointCentralizer x).carrier T := by
    apply (fullCentralizer h.source x).represents.2.le T
    exact SubgroupFunctor.mem_range.mpr
      ⟨y ≫ (identityComponentι (fullCentralizer h.source x).group).hom.hom,
        by rw [Category.assoc, neutralι, Grp.comp_hom_hom]⟩
  rw [mem_pointCentralizer] at ht'
  rw [toUnit_unique a (toUnit T)]
  exact ht'.symm

end Field

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)}

/-- Componentwise centrality of a tuple at `S`. -/
def CentralPoint (p : G.Points S) : Prop :=
  ∀ v : S, CentralSection (p.2 v)

/-- The entire conjugacy class consists of central sections. -/
def LocalComponentClasses.Central (c : LocalComponentClasses Q S) : Prop :=
  ∀ x : Q.ComponentPoints S c.1, ConjClasses.mk x = c.2 → CentralPoint (G := Q) (S := S) ⟨c.1, x⟩

theorem LocalComponentClasses.central_mk_iff (j : Q.Indices S) (x : Q.ComponentPoints S j) :
    LocalComponentClasses.Central (Q := Q) (S := S) ⟨j, ConjClasses.mk x⟩ ↔
      CentralPoint (G := Q) (S := S) ⟨j, x⟩ := by
  refine ⟨fun h => h x rfl, fun hx y hy v => ?_⟩
  obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hy).symm
  exact (hx v).of_isConj (isConj_iff.mpr ⟨g v, congrFun hg v⟩)

variable (q : GlobalCentralExtension G Q) {ζ : q.globalKernel.Character}
    {T : GeometricTests ζ S} (D : DistributionBasis ζ S T)

theorem central_projectClass_iff (hcomp : RationalComponentRatioStatement.{u}) (p : G.Points S) :
    (projectClass q p).Central ↔ CentralPoint p := by
  rw [projectClass, LocalComponentClasses.central_mk_iff]
  exact forall_congr' fun v =>
    ((q.localExtension v.val).componentQuotient (p.1 v)).central_map_iff hcomp (p.2 v)

/-- Centrality in the quotient for an invariant basis vector. -/
def CentralΓ (γS : D.Γ) : Prop :=
  (quotientClass q (D.semisimple γS)).Central

/-- Centrality of the semisimple part of an extended endoscopic basis
vector, tested on its transfer row in the quotient. -/
def CentralΔE (δ : D.ΔE) : Prop :=
  ∀ γS ∈ (D.transfer δ).support, CentralΓ q D γS

theorem centralΓ_iff (hcomp : RationalComponentRatioStatement.{u}) (γS : D.Γ)
    (p : G.Points S) (hp : p ∈ (D.semisimple γS).val) :
    CentralΓ q D γS ↔ CentralPoint p := by
  rw [CentralΓ, ← projectClass_eq q (D.semisimple γS) p hp, central_projectClass_iff q hcomp]

theorem centralΔE_iff (hcomp : RationalComponentRatioStatement.{u}) (δ : D.ΔE) :
    CentralΔE q D δ ↔ ∀ p ∈ D.semisimplePart δ, CentralPoint p := by
  constructor
  · intro h p hp
    obtain ⟨γS, hp⟩ := Set.mem_iUnion.mp hp
    obtain ⟨hγS, hp⟩ := Set.mem_iUnion.mp hp
    exact (centralΓ_iff q D hcomp γS p hp).mp (h γS hγS)
  · intro h γS hγS
    obtain ⟨j, x, hx, _⟩ := (D.semisimple γS).property
    have hp : (⟨j, x.val⟩ : G.Points S) ∈ (D.semisimple γS).val := by
      rw [hx]
      exact ⟨1, 1, by simp⟩
    exact (centralΓ_iff q D hcomp γS _ hp).mpr
      (h _ (Set.mem_iUnion.mpr ⟨γS, Set.mem_iUnion.mpr ⟨hγS, hp⟩⟩))

end Langlands.Stabilization.Geometric.Descent
