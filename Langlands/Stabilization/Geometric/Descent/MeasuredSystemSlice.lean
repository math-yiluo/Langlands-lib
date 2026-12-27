import Langlands.Stabilization.Geometric.Descent.RationalTransport
import Langlands.Stabilization.Geometric.Descent.OrdinaryPairComparison

/-! # Measured slices from the simultaneous raw coefficient families -/

noncomputable section

open Langlands.Global Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent.SystemSlice

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} {d : RationalFibre q (A.semisimple e)}
    {hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S}
    {P : CoefficientSystem.{u,v,w,r} F} {X : P.Resolved}
    {p : RationalFibre.BoundedRep K d} (Y : SystemSlice X hS p) (B : X.RawFamilies)
    {hb : UnipotentBoundedStatement.{u}} {f : RawInvariant χ S}
    {hK : HyperspecialOutside S (K p.i)}

/-- Local and arithmetic inputs before choosing the measures of the rational rows.
The two coefficient hypotheses use the very same raw family on the descendant. -/
structure RawInputs (f : RawInvariant χ S) (hb : UnipotentBoundedStatement.{u})
    (hK : HyperspecialOutside S (K p.i)) : Prop where
  hyperspecial : HyperspecialOutside S (Y.E.levels (K p.i) p.g)
  reps : ∀ V : Finset (Place F), Nonempty (Y.H.UnipotentRepresentatives V)
  localTransport : ∀ b : UnipotentLift Y.data.D (Y.H.indices S Y.l), Y.data.term.d.Transportable b
  invariant : Y.data.term.RawConjugation (B.a Y.mem) hb hS
  ordinary : Y.data.term.OrdinaryDescent K hS hK p.bounded f (B.a Y.mem)

variable (hp : UnipotentRawProjectionStatement.{u,v,w,r,u}) (hcl : UnipotentClassStatement.{u})
    (hR : RationalUnipotentRatioStatement.{u}) (hζ : χ.TrivialOnBoundedOutside S)

include B hp hcl hR hζ in
/-- Use the projection to get initial measures, then choose one ratio per local orbit. -/
theorem exists_ratios (hb : UnipotentBoundedStatement.{u})
    (h : HyperspecialOutside S (Y.E.levels (K p.i) p.g))
    (ht : ∀ b : UnipotentLift Y.data.D (Y.H.indices S Y.l), Y.data.term.d.Transportable b) :
    ∃ M : UnipotentIndices.Ratios Y.data.D Y.l hb hS, M.ConstantOnOrbits Y.data.term.d := by
  let M : UnipotentIndices.Ratios Y.data.D Y.l hb hS :=
    (B.source Y.mem).ratios hp (B.finite Y.mem) hcl hR Y.l hb hS
  let N := M.normalize h hR ((Y.E.character_trivial_iff χ).mpr hζ)
  exact UnipotentIndices.Ratios.exists_constantOnOrbits Y.data.compatible N (fun _ => ht _)

set_option maxHeartbeats 700000 in
/-- Choose all data in the measured slice at the bounded representative, without
changing the raw functions when the measures and ratios are chosen. -/
def measured (hc : RationalComponentRatioStatement.{u}) (hadm : A.admissibleΓ e)
    (ha : AdelicLevels (K p.i)) (I : Y.RawInputs B f hb hK) :
    Y.data.MeasuredSlice f hc hb hK := by
  let hm := Y.exists_ratios B hp hcl hR hζ hb I.hyperspecial I.localTransport
  exact {
    L := Y.levels B
    atLift := Y.levels_atLift B
    hyperspecial := Y.levels_hyperspecial B I.hyperspecial
    reps := I.reps
    M := hm.choose
    a := B.a Y.mem
    projection := Y.projection B hp I.hyperspecial ha
    preserves := fun N => I.invariant.preservesRows hm.choose_spec N (fun _ => I.localTransport _)
    transport := fun _ _ => I.localTransport _
    comparison := I.ordinary.comparison (B.source Y.mem) hp (B.finite Y.mem) Y.elliptic hc hcl hadm
      hm.choose }

variable (hint : ∀ i, ∀ᶠ v in cofinite, G.integralLevels i v ≤ K i v)
    (R : ∀ d : RationalFibre q (A.semisimple e),
      fibreWeight q (A.semisimple e) (q.imageLevels K) (fun a => a.val.2.rep) d ≠ 0 →
        RationalFibre.BoundedRep K d)
    (W : ∀ d h, SystemSlice X hS (R d h))

set_option maxHeartbeats 800000 in
/-- Assemble complete invariant rows on the supported rational fibres. -/
def completeRowsOfRaw (hc : RationalComponentRatioStatement.{u}) (hadm : A.admissibleΓ e)
    (ho : UnipotentOutsideStatement.{u}) (hu : UnipotentCentralProjectionStatement.{u,v,w,r,u})
    (hK : ∀ i, HyperspecialOutside S (K i))
    (I : ∀ d h, (W d h).RawInputs B f hb (hK (R d h).i)) :
    (sum hint R W).CompleteRows f :=
  completeRows hint R W f hc hb ho hR hζ hu hcl hK fun d h =>
    ⟨(W d h).measured B hp hcl hR hζ hc hadm
      (adelicLevels_of_integral (G := G) (i := (R d h).i) (hint _)) (I d h)⟩

end Langlands.Stabilization.Geometric.Descent.SystemSlice
