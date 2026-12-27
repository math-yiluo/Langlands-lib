import Langlands.Stabilization.Geometric.Descent.StableFibreTransport
import Langlands.Stabilization.Geometric.Descent.StableSliceLift
import Langlands.Stabilization.Geometric.Descent.TamagawaSequence

/-! # The common quotient step of stable descent -/

noncomputable section

open CategoryTheory Langlands.Global Langlands.GroupScheme
open Langlands.GroupScheme.AlgebraicFundamentalGroup
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}
    {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}
    {G G' Q : GlobalKGroup F} {q : GlobalCentralExtension G Q} {q' : GlobalCentralExtension G' Q}
    {χ : q.globalKernel.Character} {χ' : q'.globalKernel.Character}
    {T : GeometricTests χ S} {T' : GeometricTests χ' S}
    {A : DistributionBasis χ S T} {A' : DistributionBasis χ' S T'} {e : A.ΔE}
    {B : StableBase A e} {l : GlobalCentralExtension G' G}

section Term

variable {P : BasisTransport A A'} {B' : StableBase A' (P.endoscopic e)}
    {d : B.Fibre} {d' : B'.Fibre} {p : B.Representative d} {p' : B'.Representative d'}
    {Y : StableBase.Term W p}

/-- Data over one nonzero indicator. The upper coordinate is not part of the data. -/
structure StableTermLift (l : GlobalCentralExtension G' G) (P : BasisTransport A A')
    {B' : StableBase A' (P.endoscopic e)} {d' : B'.Fibre}
    (Y : StableBase.Term W p) (p' : B'.Representative d') where
  H : GlobalKGroup F
  k : H.Index
  E : GlobalDescendant q' p'.s H k
  slice : StableSliceData.{0,0,0,0} A' (P.endoscopic e) E
  mem : (⟨H, E.center, E.character χ', S, slice.U, slice.D, slice.C⟩ : CoefficientCase F) ∈ W.cases
  compare : StableSliceLift W.b P Y.slice slice
  choice : Choice F (descendant (Q.component (q'.index B'.i)).reductive p'.image (q'.map B'.i))
  kernel : l.globalKernel.Z.toGrp ⟶ descendant (Q.component (q'.index B'.i)).reductive
    p'.image (q'.map B'.i)
  kernel_comp : kernel ≫ descendantι (Q.component (q'.index B'.i)).reductive p'.image
    (q'.map B'.i) = l.globalKernel.embed B'.i
  arithmetic : TamagawaSequence kernel Y.choice choice
  extendsCharacters : Function.Surjective (characterRestrict
    (descendantι (Q.component (q'.index B'.i)).reductive p'.image (q'.map B'.i)))

namespace StableTermLift

variable (L : StableTermLift l P Y p')

/-- The Jordan decomposition for the upper summand starts at the transported label. -/
def term : StableBase.Term W p' where
  H := L.H
  l := L.k
  E := L.E
  slice := L.slice
  mem := L.mem
  a := L.compare.lift Y.a
  jordan := L.compare.jordan Y.a Y.jordan
  choice := L.choice

theorem inner (ht : InvariantLeviTransportStatement) : Y.inner = L.term.inner :=
  L.compare.valueAt ht W.solves Y.a

theorem weight {a : Choice F (G.component B.i).G} {a' : Choice F (G'.component B'.i).G}
    (R : TamagawaSequence (l.globalKernel.embed B'.i) a a') (hi : p'.indicator = p.indicator) :
    Y.weight a = L.term.weight a' := by
  have hr := R.ratio L.arithmetic _ L.kernel_comp L.extendsCharacters
  change p.indicator * (tamagawaFactor a : ℂ) * (tamagawaFactor Y.choice : ℂ)⁻¹ =
    p'.indicator * (tamagawaFactor a' : ℂ) * (tamagawaFactor L.choice : ℂ)⁻¹
  rw [hi, mul_assoc, mul_assoc, hr]

end StableTermLift
end Term

variable {X : EllipticTransport M A A'} {Z : ZExtensionReduction l X}
    {Y : StableSum W (X.left W.b) B}

/-- A common quotient and comparison data for the nonvanishing branches of (2.9). -/
structure StableExtension (Z : ZExtensionReduction l X) (Y : StableSum W (X.left W.b) B) where
  trace : Z.HasTraceSystem W.b
  base : StableBase A' (X.basis.endoscopic e)
  index : l.index base.i = B.i
  same : base.tuple = B.tuple
  commutes : q'.map base.i ≫ eqToHom (congrArg (fun z : StableTuple Q S =>
    (Q.component z.1).G) same) = l.map base.i ≫
    eqToHom (congrArg (fun i => (G.component i).G) index) ≫ q.map B.i
  choice : Choice F (G'.component base.i).G
  arithmetic : TamagawaSequence (l.globalKernel.embed base.i) Y.choice choice
  projection : arithmetic.projection = l.map base.i ≫
    eqToHom (congrArg (fun i => (G.component i).G) index)
  lifts : ∀ (d : base.Fibre) (h : (Y.rep (StableTuple.identify same d)).indicator ≠ 0),
    StableTermLift l X.basis (Y.term (StableTuple.identify same d) h)
      (StableBase.liftRepresentative same d (Y.rep (StableTuple.identify same d)))

namespace StableExtension

variable (L : StableExtension Z Y)

abbrev outer : L.base.Fibre ≃ B.Fibre := StableTuple.identify L.same

abbrev rep (d : L.base.Fibre) : L.base.Representative d :=
  StableBase.liftRepresentative L.same d (Y.rep (L.outer d))

theorem indicator (d : L.base.Fibre) : (L.rep d).indicator = (Y.rep (L.outer d)).indicator :=
  StableBase.liftRepresentative_indicator L.same d _

/-- A presentation upstairs constructed from the given lower presentation. -/
def upper : StableSum W (X.right W.b) L.base where
  ambient := ⟨⟨_, X.tgt⟩, rfl⟩
  choice := L.choice
  rep := L.rep
  term d h := (L.lifts d (fun hz => h ((L.indicator d).trans hz))).term

theorem summand (ht : InvariantLeviTransportStatement) (d : L.base.Fibre) :
    L.upper.summand d = Y.summand (L.outer d) := by
  have hi : (L.upper.rep d).indicator = (Y.rep (L.outer d)).indicator := L.indicator d
  unfold StableSum.summand
  by_cases h : (Y.rep (L.outer d)).indicator ≠ 0
  · have h' : (L.upper.rep d).indicator ≠ 0 := fun hz => h (hi.symm.trans hz)
    rw [dite_eq_left h', dite_eq_left h]
    exact congrArg₂ (· * ·) ((L.lifts d h).weight L.arithmetic hi).symm
      ((L.lifts d h).inner ht).symm
  · rw [dite_eq_right (fun hn => h (fun hz => hn (hi.trans hz))), dite_eq_right h]

theorem ambient (ht : InvariantLeviTransportStatement) (ha : A.admissibleΔE e) :
    (X.left W.b).bEll ⟨B.i, B.ambient⟩ e =
      (X.right W.b).bEll ⟨L.base.i, L.base.ambient⟩ (X.basis.endoscopic e) :=
  X.stable W.solves (L.trace.invariant ht W.solves) ⟨B.i, B.ambient⟩ e ha

include L in
theorem elliptic_of_ne_zero (ht : InvariantLeviTransportStatement) (ha : A.admissibleΔE e)
    (hn : (X.left W.b).bEll ⟨B.i, B.ambient⟩ e ≠ 0) :
    X.basis.endoscopic e ∈ (X.right W.b).Δell ∧ A'.admissibleΔE (X.basis.endoscopic e) := by
  have hs := ((coefficientRecursion (X.right W.b)).2.2.2.2.2.2 (X.support W.solves).2.1).1
  rw [L.ambient ht ha] at hn
  exact ⟨⟨hs _ hn, L.base.stable⟩, X.admissible_extended Z.weyl e ha⟩

/-- Comparison of the two covering-group normalizations of `StableSum.Formula`
for the common quotient step of Corollary 2.2(b). -/
theorem formula_iff (ht : InvariantLeviTransportStatement) (ha : A.admissibleΔE e) :
    Y.Formula ↔ L.upper.Formula := by
  exact Y.formula_iff L.upper L.same (L.ambient ht ha) (L.summand ht)

end StableExtension
end Langlands.Stabilization.Geometric.Descent
