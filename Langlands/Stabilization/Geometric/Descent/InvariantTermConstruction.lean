import Langlands.Stabilization.Geometric.Descent.DescendantHeight
import Langlands.Stabilization.Geometric.Descent.FibreSlice
import Langlands.Stabilization.Geometric.Descent.InvariantSumConstruction

/-! # The induced central character and the term at a bounded representative -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GroupScheme Global

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {Z : GlobalCentralTorus H} {W : GlobalCentralTorus G}

namespace GlobalCentralTorus.Character

/-- Pull back an automorphic character along a morphism of the central tori. -/
def comap (χ : W.Character) (f : Z.Z.toGrp ⟶ W.Z.toGrp) : Z.Character where
  character := χ.character.comp (AdelicGroupPoints.map F _ _ f)
  principal z := by
    have he : AdelicGroupPoints.map F _ _ f (AdelicGroupPoints.rational F Z.Z.toGrp z) =
        AdelicGroupPoints.rational F W.Z.toGrp
          (affinePointsTarget Z.Z.toGrp f (CommAlgCat.of F F) z) :=
      (DFunLike.congr_fun (AdelicGroupPoints.rational_naturality F Z.Z.toGrp f) z).symm
    exact (congrArg χ.character he).trans (χ.principal _)

theorem IsUnitary.comap {χ : W.Character} (h : χ.IsUnitary) (f : Z.Z.toGrp ⟶ W.Z.toGrp) :
    (χ.comap (Z := Z) f).IsUnitary := fun z => h (AdelicGroupPoints.map F _ _ f z)

end GlobalCentralTorus.Character

namespace Descent.RationalFibre.BoundedRep

variable {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {K : ∀ i, Levels (G.component i).G} {l : H.Index}
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)

section Slice

variable {c : χ.SS S} {a : RationalFibre q c} (p : BoundedRep K a)
    {E : GlobalDescendant q p.s H l}
    {d : LocalDescendant q (q.quotientAt S p.i p.s) (H.indices S l)}
    (hd : E.IsLocalization d) {eZ : Z.Z.toGrp ≅ q.globalKernel.Z.toGrp}
    (he : Z.embed l ≫ E.inclusion = eZ.hom ≫ q.globalKernel.embed p.i)

/-- The slice at the rational tuple, with central character induced from
the ambient one. -/
def jordanSlice : JordanSlice d χ (χ.comap (Z := Z) eZ.hom) where
  s := p.heightPoint hS
  projects := rfl
  semisimple := p.semisimple_at hS
  center := eZ
  respects := hd.respects he
  character _ := rfl
  height := hd.mem_domain he hS

theorem localizes_jordanSlice : E.Localizes (p.jordanSlice hS hd he) :=
  ⟨he, hd⟩

end Slice

variable {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {a : RationalFibre q (A.semisimple e)} (p : BoundedRep K a)
    {E : GlobalDescendant q p.s H l}
    {d : LocalDescendant q (q.quotientAt S p.i p.s) (H.indices S l)}
    (hd : E.IsLocalization d) {eZ : Z.Z.toGrp ≅ q.globalKernel.Z.toGrp}
    (he : Z.embed l ≫ E.inclusion = eZ.hom ≫ q.globalKernel.embed p.i)
    {U : GeometricTests (χ.comap (Z := Z) eZ.hom) S}
    {D : DistributionBasis (χ.comap (Z := Z) eZ.hom) S U}
    (C : CoefficientFamilies.{u,v,w,r} D)
    (hc : ConjugationCompatible (d.testValues U) (D.invariantUnipAt (H.indices S l)))
    (R : (p.jordanSlice hS hd he).GermTransport A D .ordinary)
    (hb : R.BasisOn ((p.jordanSlice hS hd he).ordinaryFamily A e.1))

/-- Supply the coefficient and germ data on the induced slice. The
representative determines the lift, its component and the ambient label. -/
def invariantTerm : InvariantTerm.{u,v,w,r} A e where
  i := p.i
  s := p.s
  semisimple := p.semisimple
  H := H
  l := l
  E := E
  Z := Z
  character := χ.comap eZ.hom
  U := U
  D := D
  C := C
  d := d
  J := p.jordanSlice hS hd he
  localizes := p.localizes_jordanSlice hS hd he
  lift := rfl
  onSlice := p.mem_ordinaryLabels hS _
  compatible := hc
  R := R
  basis := hb

theorem invariantTerm_atRep : (p.invariantTerm hS hd he C hc R hb).AtRep p := rfl

theorem invariantTerm_fibre : (p.invariantTerm hS hd he C hc R hb).fibre = a :=
  (p.invariantTerm_atRep hS hd he C hc R hb).spec.1

end Descent.RationalFibre.BoundedRep

end Langlands.Stabilization.Geometric
