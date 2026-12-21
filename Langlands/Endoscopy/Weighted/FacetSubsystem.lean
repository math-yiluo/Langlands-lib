import Langlands.Endoscopy.Weighted.FacetRestriction

/-! # Realizing a subsystem in the ambient coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- Restriction of the descent table is independent of all local choices. -/
theorem Transport.Restricts.unique {D : BasedDatum} {R S : Set D.I} {k : Type*} [Field k]
    {t : Transport R k} {s s' : Transport S k} {h : S ⊆ R}
    (hs : t.Restricts s h) (hs' : t.Restricts s' h) : s = s' := by
  have ew : s.weight = s'.weight := funext fun τ => (hs.weight τ).trans (hs'.weight τ).symm
  have ei : s.index = s'.index := by
    funext τ
    apply Equiv.ext
    intro a
    have he := congrArg (fun a : R => a.val) ((hs.index τ a).trans (hs'.index τ a).symm)
    exact Subtype.ext he
  have es : s.shift = s'.shift := funext fun τ => funext fun a =>
    (hs.shift τ a).trans (hs'.shift τ a).symm
  have er : s.residue = s'.residue := funext fun τ => funext fun a =>
    (hs.residue τ a).trans (hs'.residue τ a).symm
  cases s
  cases s'
  congr

/-- Supply a chart of the actual reductive subgroup, with the differential
in the coordinates of the ambient chart. -/
def SubsystemChartStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
    {P : TameGrading B} {C : Chart R P} {t : Transport R k}, C.Realizes t →
    ∀ {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
      {j : H ⟶ C.G} (h : C.Subsystem S j), ∃ (E : Chart S P) (e : E.G ≅ H),
        C.Restricts E h.subset (e.hom ≫ j)

/-- Galois descent on an inherited chart is restriction of the common table. -/
def SubsystemTransportStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
    {P : TameGrading B} {C : Chart R P} {E : Chart S P} {t : Transport R k},
    C.Realizes t → ∀ {h : S ⊆ R} {j : E.G ⟶ C.G}, C.Restricts E h j →
      ∃ s : Transport S k, t.Restricts s h ∧ E.Realizes s

/-- A compatible geometric chart induces the asserted lattice and grade
comparisons on rational vectors. -/
def SubsystemLatticeStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
    {P : TameGrading B} {C : Chart R P} {E : Chart S P} {h : S ⊆ R} {j : E.G ⟶ C.G},
    C.Restricts E h j → ∀ (f : C.Coordinates) (b : E.Coordinates), f.Restricts b h j

/-- Restriction of a realized chart to a given same-torus reductive subgroup. -/
def SubsystemStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
    {P : TameGrading B} {C : Chart R P} {t : Transport R k}, C.Realizes t →
    ∀ {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
      {j : H ⟶ C.G} (h : C.Subsystem S j), ∃ (E : Chart S P) (e : E.G ≅ H) (s : Transport S k),
        C.Restricts E h.subset (e.hom ≫ j) ∧ t.Restricts s h.subset ∧ E.Realizes s ∧
          ∀ (f : C.Coordinates) (b : E.Coordinates), f.Restricts b h.subset (e.hom ≫ j)

theorem subsystem_of_pieces (hC : SubsystemChartStatement.{i,x,y,r,u})
    (hT : SubsystemTransportStatement.{i,x,y,r,u}) (hL : SubsystemLatticeStatement.{i,x,y,r,u}) :
    SubsystemStatement.{i,x,y,r,u} := by
  intro D R S k _ _ F _ _ _ _ A B P C t ht H _ j h
  obtain ⟨E, e, he⟩ := hC ht h
  obtain ⟨s, hs, hE⟩ := hT ht he
  exact ⟨E, e, s, he, hs, hE, hL he⟩

end Langlands.Endoscopy.Weighted.Facet
