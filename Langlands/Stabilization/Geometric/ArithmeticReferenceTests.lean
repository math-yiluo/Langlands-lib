import Langlands.Stabilization.Geometric.ArithmeticWeylRows
import Langlands.Stabilization.Geometric.UnipotentWeylGenerators

/-! # From reference comparisons and arithmetic support to Weyl tests -/

noncomputable section
open Filter Langlands.Global Langlands.Endoscopy.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

namespace Langlands.Stabilization.Geometric

open Coefficient CoefficientCase CoefficientCase.IdentityAuxiliaries

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {q : FinitePlace F} {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}

namespace CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization

variable {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {Y : R.LeviLists} {G : Y.Original}
    {C : G.Comparison q (H.FlagPosition R K)}

/-- Arithmetic identifications for omitted positions with a nonempty image
on the zero test. A flag may instead be excluded by stable support. -/
structure OmittedSupport (N : C.Normalization) (L : H.Sources R K)
    (U : H.LinearTests R K) : Prop where
  proper : ∀ x i (c : ProperClass (Y.data i).M S),
    L.base.position (L.base.parameters x) = ⟨i,some (Y.index i c)⟩ →
    ¬ (Y.data i).M.IsUnramifiedAt ((Y.data i).rep c).datum q →
    ((U.matched 0).base.indexFactor x).image ≠ none →
    ∃ (T : UnramifiedLeviSystem.{0,0,0}) (a : T.Pair) (m : T.Datum a)
      (Z : R.ArithmeticComparison x q T a m),
      (⟨Z.J.M,Setting.ClassesWith.mk Z.J.D Z.J.model.elliptic⟩ : Σ M : Setting F, M.Eell) =
        ⟨(Y.data i).M,c.val.toEell⟩
  flag : ∀ y, L.position (L.flagParameters y) ∉ Set.range N.positions.group →
    ((U.matched 0).indexFactor y).image ≠ none → H.NoFlagSupport R K y ∨
    ∃ (E : CoefficientCase.{0,0,0,0} F) (T : UnramifiedLeviSystem.{0,0,0})
      (a : T.Pair) (m : T.Datum a) (Z : ArithmeticRow A E q T a m)
      (W : T.Matching) (e : T.Ext a m) (l : Z.model.Y.endoClasses Z.places),
      H.ArithmeticFlag R K q W (Z.targetEntry e l) y ∧ ¬ Z.M.IsUnramifiedAt Z.D q

end CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization

namespace CoefficientSystem.Resolved.RawFamilies.IdentityFamily

open CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization

variable {hl : UnipotentRawLiftsStatement.{0,0,0,0,0}}
    {hr : UnipotentRestrictionStatement.{0,0,0,0,0,0}}
    {P : X.RawFamilies} {hf : UnipotentFactorizationStatement.{0,0,0,0,0}}
    (D : P.IdentityFamily hl hf hr S) (hi : UnipotentInductionStatement.{0,0,0,0})
    (hm : ∀ {B}, B ∈ X.cases → B.C.proper.Matches)

/-- Use the same product presentations in the comparisons on generating
sets and in the transfer calculations at the reference positions. -/
def ReferenceTests : Prop :=
  ∀ {B a} (c : X.AtIdentity S B a), ∀ᶠ v in cofinite, ∀ (h : D.Ready c v)
    (k : ∀ e, D.Ready (D.down hi c e) v),
    let R := D.level hi c v h
    let K := fun e => D.level hi (D.down hi c e) v (k e)
    let L := D.sources hi c v h k
    ∃ (Y : R.LeviLists) (G : Y.Original) (C : G.Comparison v ((D.aux hi c).FlagPosition R K))
      (N : C.Normalization) (J : Fibres (C := C) L X)
      (Z : Pullbacks N J (D.testLaws hi c v h k transferRows (hm c.member))
        (D.stability hi c v h transferRows)) (O : G.OrbitalAction)
      (V : Z.Products) (U : (D.aux hi c).LinearTests R K),
      V.Generators U ∧ N.OmittedSupport L U ∧ ∀ b, Z.References O b

theorem weyl_of_references (hc : ConjugacyMeasureStatement.{0}) (ht : D.ReferenceTests hi hm) :
    D.WeylTests hi hm := by
  intro B a c
  filter_upwards [ht c, Sum.inr_injective.tendsto_cofinite.eventually
    B.V.eventually_cofinite_notMem] with v hv hq
  intro h k
  obtain ⟨Y,G,C,N,J,Z,O,V,U,g,om,hz⟩ := hv h k
  have hS := congrArg (insert (Sum.inr v)) c.places.symm
  have hR := D.members hi c v h
  have hK := fun e => D.members hi (D.down hi c e) v (k e)
  exact ⟨Y,G,C,N,Z.blocks,g.span_of_arithmetic P hR hK hc hS hq om.proper om.flag,
    fun b => ((hz b).localRows P hR hK hc).measurements hS⟩

end CoefficientSystem.Resolved.RawFamilies.IdentityFamily
end Langlands.Stabilization.Geometric
