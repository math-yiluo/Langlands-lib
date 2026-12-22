import Langlands.Endoscopy.Weighted.FacetCommon
import Langlands.Endoscopy.Weighted.FacetCoordinatesProof
import Langlands.Endoscopy.Weighted.FacetFixedGradeProof
import Langlands.Endoscopy.Weighted.FacetLiftGradeProof
import Langlands.Endoscopy.Weighted.FacetFiniteGradeProof
import Langlands.Endoscopy.Weighted.FacetWeightImageProof
import Langlands.Endoscopy.Weighted.FacetDenominatorProof

/-! # Comparing the rational Lie quotients of realized charts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u' u''
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 120000

variable {D : BasedDatum.{i,x,y}} {R S W : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
  {C : Chart R P} {E : Chart R Q} {t : Transport R k}
  {v : ToralPoint D ℚ} (d : ℚ)

namespace Chart

/-- The geometric expansion determines every tame coefficient uniquely. -/
theorem Coordinates.unique (f g : C.Coordinates) : f = g := by
  have he : f.coords = g.coords := by
    apply AddMonoidHom.ext
    intro X
    have h := (Denominator.vec_eq C f X).symm.trans (Denominator.vec_eq C g X)
    refine Prod.ext ?_ ?_
    · exact LinearMap.ext fun χ => Subtype.ext (congrArg (fun z => z.1 χ) h)
    · exact funext fun a => Subtype.ext (congrArg (fun z => z.2 a) h)
  cases f
  cases g
  congr

/-- The additive quotient of a rational lattice by its strict lattice. -/
abbrev Coordinates.GradeQuotient (f : C.Coordinates) (v : ToralPoint D ℚ) (d : ℚ) :=
  f.lattice v d ⧸ (f.strict v d).comap (f.lattice v d).subtype

namespace Realizes

variable (hc : C.Realizes t) (he : E.Realizes t)
  (f : C.Coordinates) (g : E.Coordinates) (hv : t.Position v)

/-- A realized chart has canonical rational coordinates. -/
def coordinates (hc : C.Realizes t) : C.Coordinates := (coordinatesStatement hc).some

include hc he in
/-- One tame grid for the transport and both families of rational lattices. -/
theorem common_grid (f : C.Coordinates) (g : E.Coordinates) :
    ∃ e : ℕ, 0 < e ∧ ¬ ringChar k ∣ e ∧ t.Grid e ∧ f.Gridded e ∧ g.Gridded e :=
  Coordinates.common_grid t f g (weightImageStatement hc)
    (denominatorStatement hc f) (denominatorStatement he g)

include hc hv in
theorem leading_range (f : C.Coordinates) : (f.leading v d).range = t.grade v d :=
  le_antisymm (fixedGrade hc f v d hv) (liftGradeStatement hc f v d hv)

/-- Identify the quotient at any fixed position with the common finite grade. -/
def gradeEquiv (hc : C.Realizes t) (hv : t.Position v) (f : C.Coordinates) :
    f.GradeQuotient v d ≃+ t.grade v d :=
  f.quotient v d t (hc.leading_range d hv f)

include hc hv in
theorem finite_quotient (f : C.Coordinates) : Finite (f.GradeQuotient v d) := by
  let _ := finiteGrade t v d
  exact Finite.of_injective _ (hc.gradeEquiv d hv f).injective

/-- Compare the quotients in different fields using only the common transport. -/
def compare (hc : C.Realizes t) (he : E.Realizes t) (hv : t.Position v)
    (f : C.Coordinates) (g : E.Coordinates) :
    f.GradeQuotient v d ≃+ g.GradeQuotient v d :=
  (hc.gradeEquiv d hv f).trans (he.gradeEquiv d hv g).symm

theorem compare_mk_iff (X : f.lattice v d) (Y : g.lattice v d) :
    hc.compare d he hv f g (QuotientAddGroup.mk X) = QuotientAddGroup.mk Y ↔
      f.leading v d X = g.leading v d Y := by
  rw [compare, AddEquiv.trans_apply, AddEquiv.symm_apply_eq, Subtype.ext_iff]
  rfl

theorem compare_trans {F'' : Type u''} [Field F''] [ValuativeRel F''] [TopologicalSpace F'']
    [IsNonarchimedeanLocalField F''] {A'' : FieldFrame k F''} {B'' : TameFrame A''}
    {P'' : TameGrading B''} {L : Chart R P''} (hl : L.Realizes t) (b : L.Coordinates) :
    (hc.compare d he hv f g).trans (he.compare d hl hv g b) = hc.compare d hl hv f b := by
  ext X
  simp only [compare, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]

/-- Comparing representatives commutes with restriction to compatible subgroups. -/
theorem compare_restrict_iff {L : Chart S P} {L' : Chart S Q} {s : Transport S k}
    {h : S ⊆ R} {j : L.G ⟶ C.G} {j' : L'.G ⟶ E.G} {b : L.Coordinates} {b' : L'.Coordinates}
    (hs : t.Restricts s h) (hl : L.Realizes s) (hl' : L'.Realizes s)
    (hf : f.Restricts b h j) (hg : g.Restricts b' h j')
    (X : b.lattice v d) (Y : b'.lattice v d) :
    hc.compare d he hv f g (QuotientAddGroup.mk
      (⟨Lie.targetMapLinear j F X.val, (hf.lattice v d _).mpr X.property⟩ : f.lattice v d)) =
      QuotientAddGroup.mk
      (⟨Lie.targetMapLinear j' F' Y.val, (hg.lattice v d _).mpr Y.property⟩ : g.lattice v d) ↔
    hl.compare d hl' (hs.position hv) b b' (QuotientAddGroup.mk X) = QuotientAddGroup.mk Y := by
  simp only [compare, AddEquiv.trans_apply, AddEquiv.symm_apply_eq]
  change f.reduce v d t (hc.leading_range d hv f).le
      ⟨Lie.targetMapLinear j F X.val, (hf.lattice v d _).mpr X.property⟩ =
    g.reduce v d t (he.leading_range d hv g).le
      ⟨Lie.targetMapLinear j' F' Y.val, (hg.lattice v d _).mpr Y.property⟩ ↔
    b.reduce v d s (hl.leading_range d (hs.position hv) b).le X =
    b'.reduce v d s (hl'.leading_range d (hs.position hv) b').le Y
  rw [hf.reduce_map hs v d _ (hl.leading_range d (hs.position hv) b).le X,
    hg.reduce_map hs v d _ (hl'.leading_range d (hs.position hv) b').le Y]
  exact (hs.include_injective v d).eq_iff

end Realizes
end Chart

/-- Any common full model induces the intrinsic comparison. -/
theorem CommonFacets.compareQuotient_eq {e : ℕ} {w : Words W} (Z : CommonFacets C E w t e)
    (hv : t.Position v) :
    Z.compareQuotient v d hv = Z.real.compare d Z.real' hv Z.f Z.g := rfl

end Langlands.Endoscopy.Weighted.Facet
