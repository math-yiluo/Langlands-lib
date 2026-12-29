import Langlands.Ngo.OrdinaryParameter
import Langlands.Ngo.OrdinaryFramesProof
import Langlands.Ngo.OrdinaryCupProof
import Langlands.Ngo.CameralLatticeProof
import Langlands.Ngo.Counting.OrbitClassChangeProof

/-! # Descent of the dual point from the transferred cameral charts -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite Multiplicative
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open ToralTwist Nonstandard Nonstandard.ReductiveLieOrbit Counting
universe u v i y

attribute [local instance] finite_weylGroup

namespace ToralTwist.CameralTorus.LatticeChart
variable {D : Type v} [Group D] {S : Scheme.{u}} {ρ : EtaleRightTorsor S D}
  {R : Type u} [CommRing R] {X : Type u} [AddCommGroup X] {I : Type i} [Finite I]
  {Y : Type y} [AddCommGroup Y] {P : RootDatum I X Y} {f : S ⟶ Spec (.of R)}
  {a : D →* P.Aut} {A : ToralTwist f ρ a} {W : A.Weyl}
  {F K : Type u} [Field F] [Field K] [Algebra F K] {r : Spec (.of F) ⟶ S}
  {c : Over.mk r ⟶ A.base.bundle} {J : CameralTorus W c}
  {s s' : ρ.F.obj (op ((Over.map r).obj (Over.mk (algebraBaseMap F K))))}
  {x x' : LiftOver c (Over.mk (algebraBaseMap F K))}
  (L : J.LatticeChart (algebraBaseMap F K) s x)
  (q : P.weylGroup ⋊[weylAction a] D)

private theorem cochar_move (L' : J.LatticeChart (algebraBaseMap F K) s' x')
    (hs : s' = ρ.act s (LocallyConstant.const _ q.right)) (hx : x' = W.moveLift s x q) (ν : Y) :
    L'.cochar ν = L.cochar ((weylLift a q).coweightEquiv.symm ν) := by
  subst s' x'
  exact L.cochar_change q L' ν

private theorem cochar_at (σ : Gal(K/F))
    (hs : ρ.F.map ((Over.map r).map (fieldMap σ)).op s =
      ρ.act s (LocallyConstant.const (Over.mk (algebraBaseMap F K)).left q.right))
    (hx : (Over.map r).map (fieldMap σ) ≫ x.val = (W.moveLift s x q).val) (ν : Y) :
    cocharacterLattice.galoisRepresentation F K J.group σ (L.cochar ν) =
      L.cochar ((weylLift a q).coweightEquiv.symm ν) := by
  have he : restrictLift (fieldMap σ) x = W.moveLift s x q := Subtype.ext hx
  have hχ (χ : X) : characterLattice.galoisRepresentation F K J.group σ (L.char χ) =
      L.char ((weylLift a q).weightEquiv χ) := by
    apply characterLattice.ext_points
    intro U y
    rw [characterLattice.galoisRepresentation_points, L.char_eval, L.char_eval,
      coordinate_descent, hs, he]
    exact J.coordinate_change s x q _ _ χ
  apply L.cochar_ext
  intro χ
  obtain ⟨χ, rfl⟩ := (weylLift a q).weightEquiv.surjective χ
  rw [L.pairing, pairing_action, ← hχ, latticePairing_galoisRepresentation, L.pairing]

end ToralTwist.CameralTorus.LatticeChart

private theorem fixed_of_chart {Γ : Type u} [Group Γ] {M : Type v} [AddCommGroup M]
    {Y : Type y} [AddCommGroup Y] (ρ : Representation ℤ Γ M) (L : Y ≃ₗ[ℤ] M)
    (κ : Multiplicative Y →* ℂˣ) (h : ∀ σ ν, κ (ofAdd (L.symm (ρ σ (L ν)))) = κ (ofAdd ν))
    (test : fixedDual ρ → Prop)
    (ht : ∀ ξ, test ξ ↔ ∀ ν, ξ.val (ofAdd (L ν)) = κ (ofAdd ν)) : ∃! ξ, test ξ := by
  let χ := κ.comp L.symm.toAddEquiv.toAddMonoidHom.toMultiplicative
  have hc (ν : Y) : χ (ofAdd (L ν)) = κ (ofAdd ν) := by
    change κ (ofAdd (L.symm (L ν))) = _
    rw [L.symm_apply_apply]
  have hi : χ ∈ fixedDual ρ := by
    intro σ x
    obtain ⟨ν, rfl⟩ := L.surjective x
    exact (h σ ν).trans (hc ν).symm
  refine ⟨⟨χ, hi⟩, (ht _).mpr hc, ?_⟩
  intro ζ hζ
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  obtain ⟨ν, hv⟩ := L.surjective x.toAdd
  exact (congrArg (fun a => ζ.val (ofAdd a)) hv.symm).trans (((ht ζ).mp hζ ν).trans
    ((hc ν).symm.trans (congrArg (fun a => χ (ofAdd a)) hv)))

attribute [local instance] OrdinaryPair.baseField OrdinaryPair.algebra OrdinaryPair.field
  OrdinaryPair.valuation OrdinaryPair.topology OrdinaryPair.localField fieldL algebraL galoisL closedL

namespace OrdinaryPair
variable (P : OrdinaryPair.{u,i,y})
private local instance : IsSepClosure P.F P.s.L := ⟨P.s.closedL, inferInstance⟩
local notation "Y" => Endoscopy.LocalDuality.torusAction P.F P.s.L P.J.group

private abbrev Chart (p : P.Lift) := P.J.LatticeChart (algebraBaseMap P.F P.s.L)
  (P.ambientFrame p).outer.s (P.ambientFrame p).toLift

private theorem chart_exists (p : P.Lift) : Nonempty (P.Chart p) :=
  cameralLattice P.J (algebraBaseMap P.F P.s.L) (P.ambientFrame p).outer.s (P.ambientFrame p).toLift

private theorem kappa_symm (q : ExtendedWeyl P.D) (hq : q ∈ kappaStabilizer P.D P.d.κ)
    (ν : P.D.Y) : P.d.κ (ofAdd ((extendedAut P.D q).coweightEquiv.symm ν)) = P.d.κ (ofAdd ν) := by
  have h := (mem_kappaStabilizer P.D P.d.κ q).mp hq
  have hv := DFunLike.congr_fun h (ofAdd ((extendedAut P.D q).coweightEquiv.symm ν))
  rw [dualAction_apply, LinearEquiv.apply_symm_apply] at hv
  exact hv.symm

private theorem invariant_at (p : P.Lift) (L : P.Chart p) (σ : Gal(P.s.L/P.F))
    (ν : P.D.Y) : P.d.κ (ofAdd (L.cochar.symm ((Y) σ (L.cochar ν)))) = P.d.κ (ofAdd ν) := by
  have hr := (ordinaryFrames P).2.2 p σ
  let q : ExtendedWeyl P.D := hr.choose
  have ht := hr.choose_spec
  have h := L.cochar_at q σ ht.2.1 ht.2.2 ν
  unfold Endoscopy.LocalDuality.torusAction
  rw [h, L.cochar.symm_apply_apply]
  exact P.kappa_symm q ht.1 ν

private theorem all_charts (ξ : fixedDual Y) (hξ : P.IsParameter ξ)
    (p' : P.Lift) (L' : P.Chart p') (ν : P.D.Y) :
    ξ.val (ofAdd (L'.cochar ν)) = P.d.κ (ofAdd ν) := by
  let p := hξ.choose
  let L := hξ.choose_spec.choose
  have hL := hξ.choose_spec.choose_spec
  have hr := (ordinaryFrames P).2.1 p p'
  let q := hr.choose
  have he := hr.choose_spec.2
  have hs := congrArg Cameral.Frame.s he.symm
  have hx := congrArg Cameral.Frame.lift he.symm
  rw [Cameral.Frame.move_lift _ P.W] at hx
  have h := L.cochar_move q L' hs (Subtype.ext hx) ν
  exact (congrArg (fun y => ξ.val (ofAdd y)) h).trans
    ((hL _).trans (P.kappa_symm q hr.choose_spec.1 ν))

private theorem unique_parameter : ∃! ξ, P.IsParameter ξ := by
  let p := (ordinaryFrames P).1.some
  let L := (P.chart_exists p).some
  refine fixed_of_chart Y L.cochar P.d.κ (P.invariant_at p L) P.IsParameter ?_
  exact fun ξ => ⟨fun h => P.all_charts ξ h p L, fun h => ⟨p, L, h⟩⟩

private theorem unique_character : ∃! χ, P.HasCharacter χ := by
  have h := P.unique_parameter
  let ξ := h.choose
  have hξ := h.choose_spec.1
  obtain ⟨d, hd, -⟩ := (torusDuality P.F P.s.L P.J.group P.J.torus.isTorus).1.2.2.1
  let χ := (torsionRestriction Y ξ).comp d.toMonoidHom
  refine ⟨χ, ⟨hξ.choose, hξ.choose_spec.choose, ξ, hξ.choose_spec.choose_spec, hd ξ⟩, ?_⟩
  intro ψ hψ
  have hp := hψ.choose_spec.choose_spec
  have he : hp.choose = ξ := h.choose_spec.2 hp.choose
    ⟨hψ.choose, hψ.choose_spec.choose, hp.choose_spec.1⟩
  have hh := hp.choose_spec.2
  rw [he] at hh
  exact MonoidHom.ext fun z => (hh z (χ z)).mpr ((hd ξ z (χ z)).mp rfl)

private theorem completed_exists (e : P.s.L ≃ₐ[P.F] SeparableClosure P.F) :
    ∃ ξ', P.IsCompletedParameter e ξ' := by
  obtain ⟨ξ, hξ⟩ := P.unique_parameter.exists
  obtain ⟨r, ⟨hr, -⟩, -⟩ := orbitClassChange.{u,u} P.F P.s.L (SeparableClosure P.F) e P.J.group
  obtain ⟨ξ', hξ'⟩ := (ordinaryCup P e r hr).1 ξ
  exact ⟨ξ', ξ, hξ, hξ'⟩

end OrdinaryPair

/-- Descend the chart value of κ, use its independence of the lift and
apply the local duality pairing followed by transport of coefficients. -/
theorem ordinaryParameter : OrdinaryParameterStatement.{u,i,y} := by
  intro P
  have : IsSepClosure P.F P.s.L := ⟨P.s.closedL, inferInstance⟩
  exact ⟨P.unique_parameter, P.chart_exists, P.all_charts, P.unique_character,
    ⟨IsSepClosure.equiv P.F P.s.L (SeparableClosure P.F)⟩, P.completed_exists⟩

end Langlands.Ngo
