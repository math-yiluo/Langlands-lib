import Langlands.Stabilization.Geometric.Descent.CentralFibre
import Langlands.Stabilization.Geometric.Descent.ConnectedCentralizer
import Langlands.Stabilization.Geometric.Descent.WeightConjugation
import Langlands.Stabilization.Geometric.RationalUnipotentOrbitProof

/-! # A bounded rational central lift contributes to the rational fibre -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

section Field

variable {F : Type} [Field F] [CharZero F] {Q : GroupScheme (Spec (CommRingCat.of F))}
    {x : rationalPoints Q}

/-- The actual inclusion of the neutral centralizer is an isomorphism. -/
def CentralSection.neutralEquiv (hx : CentralSection x) (hQ : IsConnectedReductive Q) :
    identityComponent (fullCentralizer hQ x).group ≅ Q :=
  (ConnectedCentralizer.neutral_represents hQ x
    (ConnectedCentralizer.reductive hQ x hx.represents hQ)).isoOfIsRepresentedBy hx.represents

theorem CentralSection.neutralEquiv_hom (hx : CentralSection x) (hQ : IsConnectedReductive Q) :
    (hx.neutralEquiv hQ).hom = neutralι hQ x := by
  have he := (ConnectedCentralizer.neutral_represents hQ x
    (ConnectedCentralizer.reductive hQ x hx.represents hQ)).isoOfIsRepresentedBy_hom_comp
      hx.represents
  rw [Category.comp_id] at he
  exact he

theorem CentralSection.isElliptic (hx : CentralSection x) (hQ : IsConnectedReductive Q) :
    IsElliptic hQ x := by
  intro ν hν
  rw [← hx.neutralEquiv_hom hQ]
  exact hν.comp_iso _

end Field

variable {F : Type} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q}
    {ζ : q.globalKernel.Character} {c : ζ.SS S}

/-- A bounded rational central point with the prescribed localized image.
No outside levels or coefficient values enter this condition. -/
structure CentralOrigin (q : GlobalCentralExtension G Q) {ζ : q.globalKernel.Character}
    (c : ζ.SS S) where
  centre : GlobalCentre G
  z : centre.boundedOutside S
  i : G.Index
  semisimple : (G.component i).Semisimple (centre.onPoints i z.val)
  localizes : localize Q S ⟨q.index i, RationalSS.ofPoint
    (rationalPoints.map (q.map i) (centre.onPoints i z.val)) (semisimple.map (q.map i))⟩ =
    quotientClass q c

namespace CentralOrigin

variable (O : CentralOrigin q c) {K : ∀ i, Levels (G.component i).G}

def fibre : RationalFibre q c := ⟨_, O.localizes⟩

theorem central : CentralSection (O.centre.onPoints O.i O.z.val) := by
  unfold CentralSection
  rw [← (O.centre.represents O.i).2]
  exact ⟨_, rfl⟩

/-- The identity conjugator suffices at the actual hyperspecial levels. -/
def representative (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (hK : ∀ i, HyperspecialOutside S (K i)) : RationalFibre.BoundedRep K O.fibre where
  i := O.i
  s := O.centre.onPoints O.i O.z.val
  semisimple := O.semisimple
  represents := rfl
  bounded := (O.centre.boundedOutside_onPoints O.z.property O.i).descent
  elliptic := O.central.isElliptic _
  g := 1
  conjugates := by
    let := (G.component O.i).reductive.isAffineHom
    let := isAffine_of_isAffineHom (G.component O.i).G.X.hom
    have hcen : IsCentral (O.centre.embed O.i) :=
      (isCentral_iff_range_le_center _).mpr (O.centre.represents O.i).2.le
    have hm := (mem_centralUnits_iff_bounded hcen hS (hK O.i) O.z.val).mpr
      (O.centre.boundedOutside_onPoints O.z.property O.i).descent
    intro v hv
    rw [map_one, one_mul, inv_one, mul_one]
    exact hm v hv

theorem weight_ne_zero {T : GeometricTests ζ S} {D : DistributionBasis ζ S T} {e : D.Γ}
    (O : CentralOrigin q (D.semisimple e)) (L : InvariantSum.{0,0,0,0} D e K)
    (hK : ∀ i, HyperspecialOutside S (K i)) : L.weight O.fibre ≠ 0 := by
  rw [L.weight_eq_image (fun d => d.val.2.rep) (fun d => d.val.2.mk_rep)]
  exact (O.representative T.arch hK).weight_ne_zero rationalComponentRatio

end CentralOrigin
end Langlands.Stabilization.Geometric.Descent
