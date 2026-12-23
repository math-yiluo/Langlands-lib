import Langlands.Stabilization.Geometric.Descent.RationalPairs
import Langlands.Stabilization.Geometric.Descent.NormalizedRows
import Langlands.Stabilization.Geometric.Descent.JordanSlice

/-! # Global models of the descendant, their levels and rational points -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u t

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.GaloisPointComparison Global Global.AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {q : GlobalCentralExtension G Q} {i : G.Index} {l : H.Index}
    {s : (G.component i).points} {S : Finset (Place F)}

/-- A component of the global group used for descendant coefficients, identified
with the preimage of the neutral centralizer of the projected semisimple lift. -/
structure GlobalDescendant (q : GlobalCentralExtension G Q) {i : G.Index}
    (s : (G.component i).points) (H : GlobalKGroup F) (l : H.Index) where
  iso : (H.component l).G ≅ descendant (Q.component (q.index i)).reductive
    (rationalPoints.map (q.map i) s) (q.map i)

namespace GlobalDescendant

variable (E : GlobalDescendant q s H l)

def inclusion : (H.component l).G ⟶ (G.component i).G :=
  E.iso.hom ≫ descendantι (Q.component (q.index i)).reductive
    (rationalPoints.map (q.map i) s) (q.map i)

variable (K : Levels (G.component i).G) (g : AdelicGroupPoints F (G.component i).G)

/-- Pull back the level of (1.5) to this component. -/
def levels : Levels (H.component l).G := fun v =>
  (descendantLevels (Q.component (q.index i)).reductive (rationalPoints.map (q.map i) s)
    (q.map i) K g v).comap ((H.component l).G.affinePointsTarget E.iso.hom (placeCompletion F v))

theorem mem_levels (v : Place F) (u : PlaceGroupPoints F (H.component l).G v) :
    u ∈ E.levels K g v ↔ atPlace F _ v g *
      (H.component l).G.affinePointsTarget E.inclusion (placeCompletion F v) u *
      (atPlace F _ v g)⁻¹ ∈ K v := by
  rw [levels, Subgroup.mem_comap, mem_descendantLevels]
  simp only [inclusion, affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]

theorem conjugatesOutside_iff (u : (H.component l).points)
    (a : AdelicGroupPoints F (H.component l).G) :
    ConjugatesOutside S (E.levels K g) u a ↔
      ConjugatesOutside S K (rationalPoints.map E.inclusion u)
        (g * AdelicGroupPoints.map F _ _ E.inclusion a) := by
  unfold ConjugatesOutside
  refine forall_congr' fun v => forall_congr' fun _ => ?_
  rw [E.mem_levels, map_mul, map_mul, map_inv, map_mul, atPlace_map, localSection_map,
    mul_inv_rev]
  simp only [mul_assoc]

variable {d : LocalDescendant q (q.quotientAt S i s) (H.indices S l)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {χ : q.globalKernel.Character}

/-- Compatibility of the global embedding with the slice, including the same
central torus identification over the number field. -/
structure Localizes (J : JordanSlice d χ ζ) : Prop where
  center : Z.embed l ≫ E.inclusion = J.center.hom ≫ q.globalKernel.embed i
  localizes : ∀ v : S, ((H.localization v.val).component l).iso.hom ≫ d.map v =
    (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v.val))).map E.inclusion ≫
      ((G.localization v.val).component i).iso.hom

variable {J : JordanSlice d χ ζ} (he : E.Localizes J)

include he in
theorem inclusion_rationalAt (u : (H.component l).points) :
    d.inclusion (H.rationalAt S l u) = G.rationalAt S i (rationalPoints.map E.inclusion u) := by
  funext v
  change rationalPoints.map (d.map v) (rationalPoints.map
    ((H.localization v.val).component l).iso.hom (rationalExtend F (AtPlace F v.val) _ u)) =
    rationalPoints.map ((G.localization v.val).component i).iso.hom
      (rationalExtend F (AtPlace F v.val) _ (rationalPoints.map E.inclusion u))
  rw [rationalExtend_map]
  have hh := congrArg (fun f => rationalPoints.map f (rationalExtend F (AtPlace F v.val) _ u))
    (he.localizes v)
  simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using hh

include he in
theorem pair_point {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    {B : Type t} {P : D.UnipotentLifts B} (N : NormalizedRows P (H.indices S l))
    (b : B) (u : (H.component l).points) (p : RationalPair G i s)
    (hu : (⟨l, u⟩ : Σ j, (H.component j).points) =
      ⟨(P.rep b).i, (P.rep b).s⁻¹ * (P.rep b).x⟩)
    (hp : p.element = s * rationalPoints.map E.inclusion u) :
    p.unipotentAt S = d.inclusion (N.lift b).point.val := by
  have ht := congrArg (fun a : Σ j, (H.component j).points =>
    (⟨H.indices S a.1, H.rationalAt S a.1 a.2⟩ : H.Points S)) hu
  have hh : (N.lift b).point.val = H.rationalAt S l u :=
    eq_of_heq (Sigma.mk.inj ((N.point b).trans ht.symm)).2
  rw [hh, E.inclusion_rationalAt he, RationalPair.unipotentAt, hp, inv_mul_cancel_left]

end GlobalDescendant
end Langlands.Stabilization.Geometric.Descent
