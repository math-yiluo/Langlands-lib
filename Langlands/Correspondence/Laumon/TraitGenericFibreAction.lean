import Langlands.Correspondence.Laumon.TraitSpecialization
import Langlands.Correspondence.Laumon.NearbyCyclesGaloisStalk
import Langlands.Correspondence.Laumon.NearbyCyclesGaloisCoherence
import WeilConjectures.TraceFormula.Specialization.NearbyDualizingRebase
import Langlands.Correspondence.Laumon.TraitGenericFibreComparisonIso
import Langlands.Tactic.ApplyUnchecked

/-!
# Galois equivariance of the geometric generic fibre comparison on the origin trait

For a complex `D` on the punctured origin trait `η`, the module
`Langlands.Correspondence.Laumon.TraitSpecialization` defines the comparison
`traitGenericFibreComparison Λ D : RΓ(η̄, D) ⟶ (Ψ_id(Dj_! D))_x` from the geometric generic fibre
to the stalk of the identity-chart nearby cycles at the rational closed point, together with the
actions of `σ ∈ Gal(endGenericClosure k/endField k)` on both sides (`traitGenericFibreAction`,
`rationalNearbyStalkAction`).

## Main results

* `traitGenericFibreAction_comp_comparison`: the comparison intertwines the two actions of `σ`.
* `traitGenericFibreComparisonIso`: over a finite field, the comparison as an isomorphism.
* `isTraitGenericFibreComparison`: over a finite field, `IsTraitGenericFibreComparison Λ D`
  holds, combining the theorem above with `isIso_traitGenericFibreComparison`.

## Proof

Both actions are adjoint, under derived pullback and direct image to `Spec ℤ`, to a composition
isomorphism, a counit and a semilinear structure. The section `Abstract` proves the equivariance
for arbitrary adjunctions and natural transformations (`homEquivAction_comparison_aux` and its
reformulations): the unit map is semilinear, the passage to the total space of the chart and the
restriction to the closed point respect the actions, and the three steps compose. Its hypotheses
are identities between composition isomorphisms, pullback comparisons of commutative squares and
counits of derived adjunctions, proved for arbitrary schemes in the section `Coherence`
(`compOfEq_unit_semilinear`, `compOfEq_generic_paste`, `compOfEq_point_paste`,
`map_rightDerivedLowerStarComp_hom_counit`).

The concrete theorem states the equations defining the Library constructions (their equation
lemmas) and the coherence identities at the origin trait as hypotheses, reverts them into the
goal, replaces the closed proof arguments met in the goal by one proof for each expected type
(`canonicalize_proofs`), replaces each isomorphism, adjunction and defined
morphism by a variable (`generalize_found`), and applies the abstract lemma by syntactic matching
(`apply_unchecked`); the tactics are those of `Langlands.Tactic.ApplyUnchecked`. The kernel
checks the resulting proof term, in which the derived-category constructions occur only as
arguments of the abstract lemma.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

set_option maxHeartbeats 60000

namespace Langlands.Henniart.Laumon

section Abstract

variable {CZ CG CX CS CF E : Type*} [Category CZ] [Category CG] [Category CX] [Category CS]
  [Category CF] [Category E]

/-- The counit recovers a morphism from its adjoint. -/
private theorem map_homEquiv_comp_counit_aux {L : CZ ⥤ CX} {R : CX ⥤ CZ} (adj : L ⊣ R) {A : CZ}
    {B : CX} (f : L.obj A ⟶ B) : L.map (adj.homEquiv A B f) ≫ adj.counit.app B = f := by
  simp [Adjunction.homEquiv_unit]

/-- A morphism compatible with semilinear structures `θY`, `θP` along `La` commutes with the
actions `AY`, `AP` on direct images whose adjoints are `ca ≫ La(ε) ≫ θ`. -/
private theorem homEquivAction_comp_map_aux {LG : CZ ⥤ CG} {RG : CG ⥤ CZ} (adjG : LG ⊣ RG)
    (La : CG ⥤ CG) (ca : LG ⟶ LG ⋙ La) {Y P : CG} (U : Y ⟶ P) (θY : La.obj Y ⟶ Y)
    (θP : La.obj P ⟶ P) (hU : La.map U ≫ θP = θY ≫ U)
    (AY : RG.obj Y ⟶ RG.obj Y) (AP : RG.obj P ⟶ RG.obj P)
    (hAY : LG.map AY ≫ adjG.counit.app Y =
      ca.app (RG.obj Y) ≫ La.map (adjG.counit.app Y) ≫ θY)
    (hAP : LG.map AP ≫ adjG.counit.app P =
      ca.app (RG.obj P) ≫ La.map (adjG.counit.app P) ≫ θP) :
    AY ≫ RG.map U = RG.map U ≫ AP := by
  apply (adjG.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  have h₁ : LG.map (RG.map U) ≫ ca.app (RG.obj P) =
      ca.app (RG.obj Y) ≫ La.map (LG.map (RG.map U)) := ca.naturality (RG.map U)
  have h₂ : LG.map (RG.map U) ≫ adjG.counit.app P = adjG.counit.app Y ≫ U :=
    adjG.counit.naturality U
  rw [h₂, reassoc_of% hAY, hAP, reassoc_of% h₁, ← La.map_comp_assoc, h₂, La.map_comp_assoc, hU]

/-- The identification `φinv : RX Rj P ⟶ RG P` of direct images, adjoint to
`κj ≫ Lj(ε) ≫ ε`, intertwines the action on `RG P` with the action on `RX Rj P` given by the
base change `θF : Lc Rj P ⟶ Rj P` of `θP`, provided the comparisons satisfy the pasting
identity `hC`. -/
private theorem homEquivAction_pushforward_aux {LG : CZ ⥤ CG} {RG : CG ⥤ CZ} (adjG : LG ⊣ RG)
    {LX : CZ ⥤ CX} {RX : CX ⥤ CZ} (adjX : LX ⊣ RX) {Lj : CX ⥤ CG} {Rj : CG ⥤ CX}
    (adjj : Lj ⊣ Rj) (La : CG ⥤ CG) (Lc : CX ⥤ CX) (ca : LG ⟶ LG ⋙ La) (cc : LX ⟶ LX ⋙ Lc)
    (κj : LG ⟶ LX ⋙ Lj) (sqj : Lc ⋙ Lj ⟶ Lj ⋙ La) (P : CG) (θP : La.obj P ⟶ P)
    (θF : Lc.obj (Rj.obj P) ⟶ Rj.obj P)
    (hθF : Lj.map θF ≫ adjj.counit.app P =
      sqj.app (Rj.obj P) ≫ La.map (adjj.counit.app P) ≫ θP)
    (φinv : RX.obj (Rj.obj P) ⟶ RG.obj P)
    (hφinv : LG.map φinv ≫ adjG.counit.app P =
      κj.app (RX.obj (Rj.obj P)) ≫ Lj.map (adjX.counit.app (Rj.obj P)) ≫ adjj.counit.app P)
    (AP : RG.obj P ⟶ RG.obj P)
    (hAP : LG.map AP ≫ adjG.counit.app P =
      ca.app (RG.obj P) ≫ La.map (adjG.counit.app P) ≫ θP)
    (AF : RX.obj (Rj.obj P) ⟶ RX.obj (Rj.obj P))
    (hAF : LX.map AF ≫ adjX.counit.app (Rj.obj P) =
      cc.app (RX.obj (Rj.obj P)) ≫ Lc.map (adjX.counit.app (Rj.obj P)) ≫ θF)
    (hC : ca.app (RX.obj (Rj.obj P)) ≫ La.map (κj.app (RX.obj (Rj.obj P))) =
      κj.app (RX.obj (Rj.obj P)) ≫ Lj.map (cc.app (RX.obj (Rj.obj P))) ≫
        sqj.app (LX.obj (RX.obj (Rj.obj P)))) :
    φinv ≫ AP = AF ≫ φinv := by
  apply (adjG.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  have n₁ : LG.map φinv ≫ ca.app (RG.obj P) =
      ca.app (RX.obj (Rj.obj P)) ≫ La.map (LG.map φinv) := ca.naturality φinv
  have n₂ : LG.map AF ≫ κj.app (RX.obj (Rj.obj P)) =
      κj.app (RX.obj (Rj.obj P)) ≫ Lj.map (LX.map AF) := κj.naturality AF
  have n₃ : Lj.map (Lc.map (adjX.counit.app (Rj.obj P))) ≫ sqj.app (Rj.obj P) =
      sqj.app (LX.obj (RX.obj (Rj.obj P))) ≫ La.map (Lj.map (adjX.counit.app (Rj.obj P))) :=
    sqj.naturality _
  rw [hAP, reassoc_of% n₁, ← La.map_comp_assoc, hφinv, reassoc_of% n₂, ← Lj.map_comp_assoc, hAF]
  simp only [Functor.map_comp, Category.assoc]
  rw [hθF, reassoc_of% n₃, reassoc_of% hC]

/-- The direct image of the unit of `Lh ⊣ Rh`, followed by a map `r ≫ e` adjoint to
`κh ≫ Lh(ε) ≫ ε` and a further map `t`, is adjoint to `κh ≫ Lh(ε) ≫ t`. -/
private theorem restriction_counit_aux {LX : CZ ⥤ CX} {RX : CX ⥤ CZ} (adjX : LX ⊣ RX)
    {LF : CZ ⥤ CF} {RF : CF ⥤ CZ} (adjF : LF ⊣ RF) {Lh : CX ⥤ CF} {Rh : CF ⥤ CX}
    (adjh : Lh ⊣ Rh) (κh : LF ⟶ LX ⋙ Lh) (F : CX) {O : CZ}
    (r : RX.obj (Rh.obj (Lh.obj F)) ⟶ O) (e : O ⟶ RF.obj (Lh.obj F))
    (hre : LF.map r ≫ LF.map e ≫ adjF.counit.app (Lh.obj F) =
      κh.app (RX.obj (Rh.obj (Lh.obj F))) ≫ Lh.map (adjX.counit.app (Rh.obj (Lh.obj F))) ≫
        adjh.counit.app (Lh.obj F))
    {St : CF} (t : Lh.obj F ⟶ St) :
    LF.map (RX.map (adjh.unit.app F) ≫ r ≫ e ≫ RF.map t) ≫ adjF.counit.app St =
      κh.app (RX.obj F) ≫ Lh.map (adjX.counit.app F) ≫ t := by
  have n₁ : LF.map (RX.map (adjh.unit.app F)) ≫ κh.app (RX.obj (Rh.obj (Lh.obj F))) =
      κh.app (RX.obj F) ≫ Lh.map (LX.map (RX.map (adjh.unit.app F))) := κh.naturality _
  have n₂ : LX.map (RX.map (adjh.unit.app F)) ≫ adjX.counit.app (Rh.obj (Lh.obj F)) =
      adjX.counit.app F ≫ adjh.unit.app F := adjX.counit.naturality _
  have n₃ : LF.map (RF.map t) ≫ adjF.counit.app St = adjF.counit.app (Lh.obj F) ≫ t :=
    adjF.counit.naturality t
  have tri : Lh.map (adjh.unit.app F) ≫ adjh.counit.app (Lh.obj F) = 𝟙 _ :=
    adjh.left_triangle_components F
  simp only [Functor.map_comp, Category.assoc]
  rw [n₃, reassoc_of% hre, reassoc_of% n₁, ← Lh.map_comp_assoc, n₂, Lh.map_comp_assoc,
    reassoc_of% tri]

/-- The restriction `ρ : RX F ⟶ RF (Lx Li F)` to a point, adjoint to `κh ≫ Lh(ε) ≫ cxi`,
intertwines the action on `RX F` given by `θF` with the action on the stalk given by the
transport `θst`, provided the comparisons satisfy the pasting identity `hC`. -/
private theorem homEquivAction_restriction_aux {LX : CZ ⥤ CX} {RX : CX ⥤ CZ} (adjX : LX ⊣ RX)
    {LF : CZ ⥤ CF} {RF : CF ⥤ CZ} (adjF : LF ⊣ RF) (Lh : CX ⥤ CF) (Li : CX ⥤ CS)
    (Lx : CS ⥤ CF) (Lc : CX ⥤ CX) (Ls : CS ⥤ CS) (Lτ : CF ⥤ CF)
    (cc : LX ⟶ LX ⋙ Lc) (cτ : LF ⟶ LF ⋙ Lτ) (κh : LF ⟶ LX ⋙ Lh) (cxi : Lh ⟶ Li ⋙ Lx)
    (sqi : Li ⋙ Ls ⟶ Lc ⋙ Li) (sqx : Lx ⋙ Lτ ⟶ Ls ⋙ Lx) (F : CX) (θF : Lc.obj F ⟶ F)
    (ρ : RX.obj F ⟶ RF.obj (Lx.obj (Li.obj F)))
    (hρ : LF.map ρ ≫ adjF.counit.app (Lx.obj (Li.obj F)) =
      κh.app (RX.obj F) ≫ Lh.map (adjX.counit.app F) ≫ cxi.app F)
    (AF : RX.obj F ⟶ RX.obj F)
    (hAF : LX.map AF ≫ adjX.counit.app F = cc.app (RX.obj F) ≫ Lc.map (adjX.counit.app F) ≫ θF)
    (θst : Lτ.obj (Lx.obj (Li.obj F)) ⟶ Lx.obj (Li.obj F))
    (hst : θst = sqx.app (Li.obj F) ≫ Lx.map (sqi.app F ≫ Li.map θF))
    (Ast : RF.obj (Lx.obj (Li.obj F)) ⟶ RF.obj (Lx.obj (Li.obj F)))
    (hAst : LF.map Ast ≫ adjF.counit.app (Lx.obj (Li.obj F)) =
      cτ.app (RF.obj (Lx.obj (Li.obj F))) ≫ Lτ.map (adjF.counit.app (Lx.obj (Li.obj F))) ≫ θst)
    (hC : cτ.app (RX.obj F) ≫ Lτ.map (κh.app (RX.obj F)) ≫
        Lτ.map (cxi.app (LX.obj (RX.obj F))) ≫ sqx.app (Li.obj (LX.obj (RX.obj F))) ≫
        Lx.map (sqi.app (LX.obj (RX.obj F))) =
      κh.app (RX.obj F) ≫ Lh.map (cc.app (RX.obj F)) ≫ cxi.app (Lc.obj (LX.obj (RX.obj F)))) :
    AF ≫ ρ = ρ ≫ Ast := by
  apply (adjF.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  have n₁ : LF.map AF ≫ κh.app (RX.obj F) = κh.app (RX.obj F) ≫ Lh.map (LX.map AF) :=
    κh.naturality AF
  have n₂ : Lh.map θF ≫ cxi.app F = cxi.app (Lc.obj F) ≫ Lx.map (Li.map θF) := cxi.naturality θF
  have n₃ : Lh.map (Lc.map (adjX.counit.app F)) ≫ cxi.app (Lc.obj F) =
      cxi.app (Lc.obj (LX.obj (RX.obj F))) ≫ Lx.map (Li.map (Lc.map (adjX.counit.app F))) :=
    cxi.naturality _
  have n₄ : LF.map ρ ≫ cτ.app (RF.obj (Lx.obj (Li.obj F))) =
      cτ.app (RX.obj F) ≫ Lτ.map (LF.map ρ) := cτ.naturality ρ
  have n₅ : Lh.map (adjX.counit.app F) ≫ cxi.app F =
      cxi.app (LX.obj (RX.obj F)) ≫ Lx.map (Li.map (adjX.counit.app F)) :=
    cxi.naturality _
  have n₆ : Lτ.map (Lx.map (Li.map (adjX.counit.app F))) ≫ sqx.app (Li.obj F) =
      sqx.app (Li.obj (LX.obj (RX.obj F))) ≫ Lx.map (Ls.map (Li.map (adjX.counit.app F))) :=
    sqx.naturality _
  have n₇ : Ls.map (Li.map (adjX.counit.app F)) ≫ sqi.app F =
      sqi.app (LX.obj (RX.obj F)) ≫ Li.map (Lc.map (adjX.counit.app F)) :=
    sqi.naturality _
  -- left side
  rw [hρ, reassoc_of% n₁, ← Lh.map_comp_assoc, hAF]
  simp only [Functor.map_comp, Category.assoc]
  rw [n₂, reassoc_of% n₃]
  -- right side
  rw [hAst, reassoc_of% n₄, ← Lτ.map_comp_assoc, hρ, hst]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Lτ.map_comp_assoc (Lh.map (adjX.counit.app F)) (cxi.app F), n₅, Lτ.map_comp_assoc,
    reassoc_of% n₆, ← Lx.map_comp_assoc (Ls.map (Li.map (adjX.counit.app F))) (sqi.app F), n₇,
    Lx.map_comp_assoc, reassoc_of% hC]

/-- **Abstract form of the equivariance of the generic fibre comparison.** The comparison
`RG(U) ≫ e₁ ≫ r₁ ≫ RX(η) ≫ r₂ ≫ e₂ ≫ RF(cxi)` intertwines the action on `RG Y` defined by the
semilinear structure `θY` with the action on `RF (Lx Li Rj P)` defined by the transport `θst`,
provided `U` is semilinear for `θY` and `pε ≫ w`, the transport is the pullback exchange built
from the base change `bc`, the identifications of direct images are adjoint to the composites
of counits, and the comparisons satisfy the pasting identities `hC₂` and `hC₃`. -/
private theorem homEquivAction_comparison_aux {LG : CZ ⥤ CG} {RG : CG ⥤ CZ} (adjG : LG ⊣ RG)
    {LX : CZ ⥤ CX} {RX : CX ⥤ CZ} (adjX : LX ⊣ RX) {LF : CZ ⥤ CF} {RF : CF ⥤ CZ}
    (adjF : LF ⊣ RF) {Lj : CX ⥤ CG} {Rj : CG ⥤ CX} (adjj : Lj ⊣ Rj) {Lh : CX ⥤ CF}
    {Rh : CF ⥤ CX} (adjh : Lh ⊣ Rh) (Li : CX ⥤ CS) (Lx : CS ⥤ CF) (La : CG ⥤ CG)
    (Lc : CX ⥤ CX) (Ls : CS ⥤ CS) (Lτ : CF ⥤ CF) (ca : LG ⟶ LG ⋙ La) (cc : LX ⟶ LX ⋙ Lc)
    (cτ : LF ⟶ LF ⋙ Lτ) (κj : LG ⟶ LX ⋙ Lj) (κh : LF ⟶ LX ⋙ Lh) (cxi : Lh ⟶ Li ⋙ Lx)
    (sqj : Lc ⋙ Lj ⟶ Lj ⋙ La) (sqi : Li ⋙ Ls ⟶ Lc ⋙ Li) (sqx : Lx ⋙ Lτ ⟶ Ls ⋙ Lx)
    (Γ : CZ ⥤ E) {Y P Q : CG} (U : Y ⟶ P) (θY : La.obj Y ⟶ Y) (pε : La.obj P ⟶ Q)
    (w : Q ⟶ P) (hU : La.map U ≫ pε ≫ w = θY ≫ U)
    (bc : Lc.obj (Rj.obj P) ⟶ Rj.obj (La.obj P))
    (hbc : Lj.map bc ≫ adjj.counit.app (La.obj P) =
      sqj.app (Rj.obj P) ≫ La.map (adjj.counit.app P))
    {O₁ : CZ} (e₁ : RG.obj P ⟶ O₁) (r₁ : O₁ ⟶ RX.obj (Rj.obj P))
    (s₁ : RX.obj (Rj.obj P) ⟶ O₁) (f₁ : O₁ ⟶ RG.obj P)
    (hinv₁ : e₁ ≫ r₁ ≫ s₁ ≫ f₁ = 𝟙 _) (hinv₂ : s₁ ≫ f₁ ≫ e₁ ≫ r₁ = 𝟙 _)
    (hφ : LG.map s₁ ≫ LG.map f₁ ≫ adjG.counit.app P =
      κj.app (RX.obj (Rj.obj P)) ≫ Lj.map (adjX.counit.app (Rj.obj P)) ≫ adjj.counit.app P)
    {O₂ : CZ} (r₂ : RX.obj (Rh.obj (Lh.obj (Rj.obj P))) ⟶ O₂)
    (e₂ : O₂ ⟶ RF.obj (Lh.obj (Rj.obj P)))
    (hψ : LF.map r₂ ≫ LF.map e₂ ≫ adjF.counit.app (Lh.obj (Rj.obj P)) =
      κh.app (RX.obj (Rh.obj (Lh.obj (Rj.obj P)))) ≫
        Lh.map (adjX.counit.app (Rh.obj (Lh.obj (Rj.obj P)))) ≫
          adjh.counit.app (Lh.obj (Rj.obj P)))
    (nca : Ls.obj (Li.obj (Rj.obj P)) ⟶ Li.obj (Rj.obj P))
    (hnca : nca = (sqi.app (Rj.obj P) ≫ Li.map (bc ≫ Rj.map pε)) ≫ Li.map (Rj.map w))
    (θst : Lτ.obj (Lx.obj (Li.obj (Rj.obj P))) ⟶ Lx.obj (Li.obj (Rj.obj P)))
    (hst : θst = sqx.app (Li.obj (Rj.obj P)) ≫ Lx.map nca)
    (hC₂ : ca.app (RX.obj (Rj.obj P)) ≫ La.map (κj.app (RX.obj (Rj.obj P))) =
      κj.app (RX.obj (Rj.obj P)) ≫ Lj.map (cc.app (RX.obj (Rj.obj P))) ≫
        sqj.app (LX.obj (RX.obj (Rj.obj P))))
    (hC₃ : cτ.app (RX.obj (Rj.obj P)) ≫ Lτ.map (κh.app (RX.obj (Rj.obj P))) ≫
        Lτ.map (cxi.app (LX.obj (RX.obj (Rj.obj P)))) ≫
        sqx.app (Li.obj (LX.obj (RX.obj (Rj.obj P)))) ≫
        Lx.map (sqi.app (LX.obj (RX.obj (Rj.obj P)))) =
      κh.app (RX.obj (Rj.obj P)) ≫ Lh.map (cc.app (RX.obj (Rj.obj P))) ≫
        cxi.app (Lc.obj (LX.obj (RX.obj (Rj.obj P))))) :
    Γ.map (adjG.homEquiv _ _ (ca.app (RG.obj Y) ≫ La.map (adjG.counit.app Y) ≫ θY)) ≫
        Γ.map (RG.map U ≫ e₁ ≫ r₁ ≫ RX.map (adjh.unit.app (Rj.obj P)) ≫ r₂ ≫ e₂ ≫
          RF.map (cxi.app (Rj.obj P))) =
      Γ.map (RG.map U ≫ e₁ ≫ r₁ ≫ RX.map (adjh.unit.app (Rj.obj P)) ≫ r₂ ≫ e₂ ≫
          RF.map (cxi.app (Rj.obj P))) ≫
        Γ.map (adjF.homEquiv _ _ (cτ.app (RF.obj (Lx.obj (Li.obj (Rj.obj P)))) ≫
          Lτ.map (adjF.counit.app (Lx.obj (Li.obj (Rj.obj P)))) ≫ θst)) := by
  rw [← Γ.map_comp, ← Γ.map_comp]
  congr 1
  -- Step A: the unit map is semilinear.
  have hA := homEquivAction_comp_map_aux adjG La ca U θY (pε ≫ w) hU
    (adjG.homEquiv _ _ (ca.app (RG.obj Y) ≫ La.map (adjG.counit.app Y) ≫ θY))
    (adjG.homEquiv _ _ (ca.app (RG.obj P) ≫ La.map (adjG.counit.app P) ≫ pε ≫ w))
    (map_homEquiv_comp_counit_aux adjG _) (map_homEquiv_comp_counit_aux adjG _)
  -- Step B: passage to the total space.
  have hθF : Lj.map (bc ≫ Rj.map pε ≫ Rj.map w) ≫ adjj.counit.app P =
      sqj.app (Rj.obj P) ≫ La.map (adjj.counit.app P) ≫ pε ≫ w := by
    have n₁ : Lj.map (Rj.map pε) ≫ adjj.counit.app Q = adjj.counit.app (La.obj P) ≫ pε :=
      adjj.counit.naturality pε
    have n₂ : Lj.map (Rj.map w) ≫ adjj.counit.app P = adjj.counit.app Q ≫ w :=
      adjj.counit.naturality w
    simp only [Functor.map_comp, Category.assoc]
    rw [n₂, reassoc_of% n₁, reassoc_of% hbc]
  have hB := homEquivAction_pushforward_aux adjG adjX adjj La Lc ca cc κj sqj P (pε ≫ w)
    (bc ≫ Rj.map pε ≫ Rj.map w) hθF (s₁ ≫ f₁) (by rw [Functor.map_comp, Category.assoc, hφ])
    (adjG.homEquiv _ _ (ca.app (RG.obj P) ≫ La.map (adjG.counit.app P) ≫ pε ≫ w))
    (map_homEquiv_comp_counit_aux adjG _)
    (adjX.homEquiv _ _ (cc.app (RX.obj (Rj.obj P)) ≫ Lc.map (adjX.counit.app (Rj.obj P)) ≫
      bc ≫ Rj.map pε ≫ Rj.map w))
    (map_homEquiv_comp_counit_aux adjX _) hC₂
  have hB' : adjG.homEquiv _ _ (ca.app (RG.obj P) ≫ La.map (adjG.counit.app P) ≫ pε ≫ w) ≫
        e₁ ≫ r₁ =
      e₁ ≫ r₁ ≫ adjX.homEquiv _ _ (cc.app (RX.obj (Rj.obj P)) ≫
        Lc.map (adjX.counit.app (Rj.obj P)) ≫ bc ≫ Rj.map pε ≫ Rj.map w) := by
    calc _ = (e₁ ≫ r₁ ≫ s₁ ≫ f₁) ≫ adjG.homEquiv _ _ (ca.app (RG.obj P) ≫
          La.map (adjG.counit.app P) ≫ pε ≫ w) ≫ e₁ ≫ r₁ := by
          rw [hinv₁, Category.id_comp]
      _ = e₁ ≫ r₁ ≫ ((s₁ ≫ f₁) ≫ adjG.homEquiv _ _ (ca.app (RG.obj P) ≫
          La.map (adjG.counit.app P) ≫ pε ≫ w)) ≫ e₁ ≫ r₁ := by
          simp only [Category.assoc]
      _ = e₁ ≫ r₁ ≫ adjX.homEquiv _ _ (cc.app (RX.obj (Rj.obj P)) ≫
          Lc.map (adjX.counit.app (Rj.obj P)) ≫ bc ≫ Rj.map pε ≫ Rj.map w) ≫
            (s₁ ≫ f₁ ≫ e₁ ≫ r₁) := by
          rw [hB]; simp only [Category.assoc]
      _ = _ := by rw [hinv₂, Category.comp_id]
  -- Step C: restriction to the closed point.
  have hρ := restriction_counit_aux adjX adjF adjh κh (Rj.obj P) r₂ e₂ hψ (cxi.app (Rj.obj P))
  have hC := homEquivAction_restriction_aux adjX adjF Lh Li Lx Lc Ls Lτ cc cτ κh cxi sqi sqx
    (Rj.obj P) (bc ≫ Rj.map pε ≫ Rj.map w)
    (RX.map (adjh.unit.app (Rj.obj P)) ≫ r₂ ≫ e₂ ≫ RF.map (cxi.app (Rj.obj P))) hρ
    (adjX.homEquiv _ _ (cc.app (RX.obj (Rj.obj P)) ≫ Lc.map (adjX.counit.app (Rj.obj P)) ≫
      bc ≫ Rj.map pε ≫ Rj.map w))
    (map_homEquiv_comp_counit_aux adjX _) θst
    (by rw [hst, hnca]; simp only [Functor.map_comp, Category.assoc])
    (adjF.homEquiv _ _ (cτ.app (RF.obj (Lx.obj (Li.obj (Rj.obj P)))) ≫
      Lτ.map (adjF.counit.app (Lx.obj (Li.obj (Rj.obj P)))) ≫ θst))
    (map_homEquiv_comp_counit_aux adjF _) hC₃
  rw [reassoc_of% hA, reassoc_of% hB', hC]
  simp only [Category.assoc]
  try rfl

/-- An `eqToHom` into the target of a natural isomorphism, its inverse and its component, and
an `eqToHom` back compose to the identity. -/
private theorem eqToHom_natIso_inv_hom_eqToHom_aux {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (e : F ≅ G) (X : C) {Y : D} (p : Y = G.obj X) (q : G.obj X = Y) :
    eqToHom p ≫ e.inv.app X ≫ e.hom.app X ≫ eqToHom q = 𝟙 Y := by
  simp

/-- A component of a natural isomorphism, an `eqToHom`, an `eqToHom` back and the inverse
component compose to the identity. -/
private theorem natIso_hom_eqToHom_eqToHom_inv_aux {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (e : F ≅ G) (X : C) {Y : D} (p : Y = G.obj X) (q : G.obj X = Y) :
    e.hom.app X ≫ eqToHom q ≫ eqToHom p ≫ e.inv.app X = 𝟙 (F.obj X) := by
  simp

/-- `homEquivAction_comparison_aux` with the nearby cycles written as the composite
`Lε ⋙ Rj ⋙ Li` applied to `W`, the transport `θst` given through the action
`nca = α_W ≫ Ψ(w)` of a pullback exchange `α`, and `α` given by its defining formula from the
pullback comparisons `sqi`, `sqε` and the mate of `sqj`. -/
private theorem homEquivAction_comparison_aux₂ {CD CW : Type*} [Category CD] [Category CW]
    {LG : CZ ⥤ CG} {RG : CG ⥤ CZ} (adjG : LG ⊣ RG)
    {LX : CZ ⥤ CX} {RX : CX ⥤ CZ} (adjX : LX ⊣ RX) {LF : CZ ⥤ CF} {RF : CF ⥤ CZ}
    (adjF : LF ⊣ RF) {Lj : CX ⥤ CG} {Rj : CG ⥤ CX} (adjj : Lj ⊣ Rj) {Lh : CX ⥤ CF}
    {Rh : CF ⥤ CX} (adjh : Lh ⊣ Rh) (Li : CX ⥤ CS) (Lx : CS ⥤ CF) (La : CG ⥤ CG)
    (Lc : CX ⥤ CX) (Ls : CS ⥤ CS) (Lτ : CF ⥤ CF) (Lγ : CD ⥤ CG) (Lε : CW ⥤ CG)
    (Lc' : CW ⥤ CW) (ca : LG ⟶ LG ⋙ La) (cc : LX ⟶ LX ⋙ Lc)
    (cτ : LF ⟶ LF ⋙ Lτ) (κj : LG ⟶ LX ⋙ Lj) (κh : LF ⟶ LX ⋙ Lh) (cxi : Lh ⟶ Li ⋙ Lx)
    (sqj : Lc ⋙ Lj ⟶ Lj ⋙ La) (sqi : Li ⋙ Ls ⟶ Lc ⋙ Li) (sqx : Lx ⋙ Lτ ⟶ Ls ⋙ Lx)
    (sqε : Lε ⋙ La ⟶ Lc' ⋙ Lε) (Γ : CZ ⥤ E) (D : CD) (W : CW) (U : Lγ.obj D ⟶ Lε.obj W)
    (θY : (Lγ ⋙ La).obj D ⟶ Lγ.obj D) (w : Lc'.obj W ⟶ W)
    (hU : La.map U ≫ sqε.app W ≫ Lε.map w = θY ≫ U)
    {O₁ : CZ} (e₁ : RG.obj (Lε.obj W) ⟶ O₁) (r₁ : O₁ ⟶ (Rj ⋙ RX).obj (Lε.obj W))
    (s₁ : (Rj ⋙ RX).obj (Lε.obj W) ⟶ O₁) (f₁ : O₁ ⟶ RG.obj (Lε.obj W))
    (hinv₁ : e₁ ≫ r₁ ≫ s₁ ≫ f₁ = 𝟙 (RG.obj (Lε.obj W)))
    (hinv₂ : s₁ ≫ f₁ ≫ e₁ ≫ r₁ = 𝟙 ((Rj ⋙ RX).obj (Lε.obj W)))
    (hφ : LG.map s₁ ≫ LG.map f₁ ≫ adjG.counit.app (Lε.obj W) =
      κj.app (RX.obj (Rj.obj (Lε.obj W))) ≫ Lj.map (adjX.counit.app (Rj.obj (Lε.obj W))) ≫
        adjj.counit.app (Lε.obj W))
    {O₂ : CZ} (r₂ : (Rh ⋙ RX).obj (Lh.obj (Rj.obj (Lε.obj W))) ⟶ O₂)
    (e₂ : O₂ ⟶ RF.obj (Lh.obj (Rj.obj (Lε.obj W))))
    (hψ : LF.map r₂ ≫ LF.map e₂ ≫ adjF.counit.app (Lh.obj (Rj.obj (Lε.obj W))) =
      κh.app (RX.obj (Rh.obj (Lh.obj (Rj.obj (Lε.obj W))))) ≫
        Lh.map (adjX.counit.app (Rh.obj (Lh.obj (Rj.obj (Lε.obj W))))) ≫
          adjh.counit.app (Lh.obj (Rj.obj (Lε.obj W))))
    (α : (Lε ⋙ Rj ⋙ Li) ⋙ Ls ⟶ Lc' ⋙ Lε ⋙ Rj ⋙ Li)
    (hα : α = Functor.whiskerLeft (Lε ⋙ Rj) sqi ≫ Functor.whiskerRight
      (Functor.whiskerLeft Lε (mateEquiv adjj adjj sqj) ≫ Functor.whiskerRight sqε Rj) Li)
    (nca : Ls.obj ((Lε ⋙ Rj ⋙ Li).obj W) ⟶ (Lε ⋙ Rj ⋙ Li).obj W)
    (hnca : nca = α.app W ≫ (Lε ⋙ Rj ⋙ Li).map w)
    (θst : Lτ.obj (Lx.obj ((Lε ⋙ Rj ⋙ Li).obj W)) ⟶ Lx.obj ((Lε ⋙ Rj ⋙ Li).obj W))
    (hst : θst = sqx.app ((Lε ⋙ Rj ⋙ Li).obj W) ≫ Lx.map nca)
    (hC₂ : ca.app (RX.obj (Rj.obj (Lε.obj W))) ≫ La.map (κj.app (RX.obj (Rj.obj (Lε.obj W)))) =
      κj.app (RX.obj (Rj.obj (Lε.obj W))) ≫ Lj.map (cc.app (RX.obj (Rj.obj (Lε.obj W)))) ≫
        sqj.app (LX.obj (RX.obj (Rj.obj (Lε.obj W)))))
    (hC₃ : cτ.app (RX.obj (Rj.obj (Lε.obj W))) ≫ Lτ.map (κh.app (RX.obj (Rj.obj (Lε.obj W)))) ≫
        Lτ.map (cxi.app (LX.obj (RX.obj (Rj.obj (Lε.obj W))))) ≫
        sqx.app (Li.obj (LX.obj (RX.obj (Rj.obj (Lε.obj W))))) ≫
        Lx.map (sqi.app (LX.obj (RX.obj (Rj.obj (Lε.obj W))))) =
      κh.app (RX.obj (Rj.obj (Lε.obj W))) ≫ Lh.map (cc.app (RX.obj (Rj.obj (Lε.obj W)))) ≫
        cxi.app (Lc.obj (LX.obj (RX.obj (Rj.obj (Lε.obj W)))))) :
    Γ.map (adjG.homEquiv _ _ (ca.app (RG.obj (Lγ.obj D)) ≫ La.map (adjG.counit.app (Lγ.obj D)) ≫
        θY)) ≫
        Γ.map (RG.map U ≫ e₁ ≫ r₁ ≫ RX.map (adjh.unit.app (Rj.obj (Lε.obj W))) ≫ r₂ ≫ e₂ ≫
          RF.map (cxi.app (Rj.obj (Lε.obj W))) :
            RG.obj (Lγ.obj D) ⟶ RF.obj (Lx.obj ((Lε ⋙ Rj ⋙ Li).obj W))) =
      Γ.map (RG.map U ≫ e₁ ≫ r₁ ≫ RX.map (adjh.unit.app (Rj.obj (Lε.obj W))) ≫ r₂ ≫ e₂ ≫
          RF.map (cxi.app (Rj.obj (Lε.obj W))) :
            RG.obj (Lγ.obj D) ⟶ RF.obj (Lx.obj ((Lε ⋙ Rj ⋙ Li).obj W))) ≫
        Γ.map (adjF.homEquiv _ _ (cτ.app (RF.obj (Lx.obj ((Lε ⋙ Rj ⋙ Li).obj W))) ≫
          Lτ.map (adjF.counit.app (Lx.obj ((Lε ⋙ Rj ⋙ Li).obj W))) ≫ θst)) := by
  subst hα
  have hnca' : nca = (sqi.app (Rj.obj (Lε.obj W)) ≫
      Li.map ((mateEquiv adjj adjj sqj).app (Lε.obj W) ≫ Rj.map (sqε.app W))) ≫
        Li.map (Rj.map (Lε.map w)) := hnca
  exact homEquivAction_comparison_aux adjG adjX adjF adjj adjh Li Lx La Lc Ls Lτ ca cc cτ κj κh
    cxi sqj sqi sqx Γ U θY (sqε.app W) (Lε.map w) hU ((mateEquiv adjj adjj sqj).app (Lε.obj W))
    (mateEquiv_counit adjj adjj sqj (Lε.obj W)) e₁ r₁ s₁ f₁ hinv₁ hinv₂ hφ r₂ e₂ hψ nca hnca'
    θst hst hC₂ hC₃

/-- `homEquivAction_comparison_aux₂` for morphisms `a`, `c`, `s` given by their defining
equations. -/
private theorem homEquivAction_comparison_aux₃ {CD CW : Type*} [Category CD] [Category CW]
    {LG : CZ ⥤ CG} {RG : CG ⥤ CZ} (adjG : LG ⊣ RG)
    {LX : CZ ⥤ CX} {RX : CX ⥤ CZ} (adjX : LX ⊣ RX) {LF : CZ ⥤ CF} {RF : CF ⥤ CZ}
    (adjF : LF ⊣ RF) {Lj : CX ⥤ CG} {Rj : CG ⥤ CX} (adjj : Lj ⊣ Rj) {Lh : CX ⥤ CF}
    {Rh : CF ⥤ CX} (adjh : Lh ⊣ Rh) (Li : CX ⥤ CS) (Lx : CS ⥤ CF) (La : CG ⥤ CG)
    (Lc : CX ⥤ CX) (Ls : CS ⥤ CS) (Lτ : CF ⥤ CF) (Lγ : CD ⥤ CG) (Lε : CW ⥤ CG)
    (Lc' : CW ⥤ CW) (ca : LG ⟶ LG ⋙ La) (cc : LX ⟶ LX ⋙ Lc)
    (cτ : LF ⟶ LF ⋙ Lτ) (κj : LG ⟶ LX ⋙ Lj) (κh : LF ⟶ LX ⋙ Lh) (cxi : Lh ⟶ Li ⋙ Lx)
    (sqj : Lc ⋙ Lj ⟶ Lj ⋙ La) (sqi : Li ⋙ Ls ⟶ Lc ⋙ Li) (sqx : Lx ⋙ Lτ ⟶ Ls ⋙ Lx)
    (sqε : Lε ⋙ La ⟶ Lc' ⋙ Lε) (Γ : CZ ⥤ E) (D : CD) (W : CW) (U : Lγ.obj D ⟶ Lε.obj W)
    (θY : (Lγ ⋙ La).obj D ⟶ Lγ.obj D) (w : Lc'.obj W ⟶ W)
    (hU : La.map U ≫ sqε.app W ≫ Lε.map w = θY ≫ U)
    {O₁ : CZ} (e₁ : RG.obj (Lε.obj W) ⟶ O₁) (r₁ : O₁ ⟶ (Rj ⋙ RX).obj (Lε.obj W))
    (s₁ : (Rj ⋙ RX).obj (Lε.obj W) ⟶ O₁) (f₁ : O₁ ⟶ RG.obj (Lε.obj W))
    (hinv₁ : e₁ ≫ r₁ ≫ s₁ ≫ f₁ = 𝟙 (RG.obj (Lε.obj W)))
    (hinv₂ : s₁ ≫ f₁ ≫ e₁ ≫ r₁ = 𝟙 ((Rj ⋙ RX).obj (Lε.obj W)))
    (hφ : LG.map s₁ ≫ LG.map f₁ ≫ adjG.counit.app (Lε.obj W) =
      κj.app (RX.obj (Rj.obj (Lε.obj W))) ≫ Lj.map (adjX.counit.app (Rj.obj (Lε.obj W))) ≫
        adjj.counit.app (Lε.obj W))
    {O₂ : CZ} (r₂ : (Rh ⋙ RX).obj (Lh.obj (Rj.obj (Lε.obj W))) ⟶ O₂)
    (e₂ : O₂ ⟶ RF.obj (Lh.obj (Rj.obj (Lε.obj W))))
    (hψ : LF.map r₂ ≫ LF.map e₂ ≫ adjF.counit.app (Lh.obj (Rj.obj (Lε.obj W))) =
      κh.app (RX.obj (Rh.obj (Lh.obj (Rj.obj (Lε.obj W))))) ≫
        Lh.map (adjX.counit.app (Rh.obj (Lh.obj (Rj.obj (Lε.obj W))))) ≫
          adjh.counit.app (Lh.obj (Rj.obj (Lε.obj W))))
    (α : (Lε ⋙ Rj ⋙ Li) ⋙ Ls ⟶ Lc' ⋙ Lε ⋙ Rj ⋙ Li)
    (hα : α = Functor.whiskerLeft (Lε ⋙ Rj) sqi ≫ Functor.whiskerRight
      (Functor.whiskerLeft Lε (mateEquiv adjj adjj sqj) ≫ Functor.whiskerRight sqε Rj) Li)
    (nca : Ls.obj ((Lε ⋙ Rj ⋙ Li).obj W) ⟶ (Lε ⋙ Rj ⋙ Li).obj W)
    (hnca : nca = α.app W ≫ (Lε ⋙ Rj ⋙ Li).map w)
    (θst : Lτ.obj (Lx.obj ((Lε ⋙ Rj ⋙ Li).obj W)) ⟶ Lx.obj ((Lε ⋙ Rj ⋙ Li).obj W))
    (hst : θst = sqx.app ((Lε ⋙ Rj ⋙ Li).obj W) ≫ Lx.map nca)
    (hC₂ : ca.app (RX.obj (Rj.obj (Lε.obj W))) ≫ La.map (κj.app (RX.obj (Rj.obj (Lε.obj W)))) =
      κj.app (RX.obj (Rj.obj (Lε.obj W))) ≫ Lj.map (cc.app (RX.obj (Rj.obj (Lε.obj W)))) ≫
        sqj.app (LX.obj (RX.obj (Rj.obj (Lε.obj W)))))
    (hC₃ : cτ.app (RX.obj (Rj.obj (Lε.obj W))) ≫ Lτ.map (κh.app (RX.obj (Rj.obj (Lε.obj W)))) ≫
        Lτ.map (cxi.app (LX.obj (RX.obj (Rj.obj (Lε.obj W))))) ≫
        sqx.app (Li.obj (LX.obj (RX.obj (Rj.obj (Lε.obj W))))) ≫
        Lx.map (sqi.app (LX.obj (RX.obj (Rj.obj (Lε.obj W))))) =
      κh.app (RX.obj (Rj.obj (Lε.obj W))) ≫ Lh.map (cc.app (RX.obj (Rj.obj (Lε.obj W)))) ≫
        cxi.app (Lc.obj (LX.obj (RX.obj (Rj.obj (Lε.obj W))))))
    (a : Γ.obj (RG.obj (Lγ.obj D)) ⟶ Γ.obj (RG.obj (Lγ.obj D)))
    (ha : a = Γ.map (adjG.homEquiv _ _ (ca.app (RG.obj (Lγ.obj D)) ≫
      La.map (adjG.counit.app (Lγ.obj D)) ≫ θY)))
    (c : Γ.obj (RG.obj (Lγ.obj D)) ⟶ Γ.obj (RF.obj (Lx.obj ((Lε ⋙ Rj ⋙ Li).obj W))))
    (hc : c = Γ.map (RG.map U ≫ e₁ ≫ r₁ ≫ RX.map (adjh.unit.app (Rj.obj (Lε.obj W))) ≫ r₂ ≫ e₂ ≫
      RF.map (cxi.app (Rj.obj (Lε.obj W)))))
    (s : Γ.obj (RF.obj (Lx.obj ((Lε ⋙ Rj ⋙ Li).obj W))) ⟶
      Γ.obj (RF.obj (Lx.obj ((Lε ⋙ Rj ⋙ Li).obj W))))
    (hs : s = Γ.map (adjF.homEquiv _ _ (cτ.app (RF.obj (Lx.obj ((Lε ⋙ Rj ⋙ Li).obj W))) ≫
      Lτ.map (adjF.counit.app (Lx.obj ((Lε ⋙ Rj ⋙ Li).obj W))) ≫ θst))) :
    a ≫ c = c ≫ s := by
  subst ha hc hs
  exact homEquivAction_comparison_aux₂ adjG adjX adjF adjj adjh Li Lx La Lc Ls Lτ Lγ Lε Lc' ca cc
    cτ κj κh cxi sqj sqi sqx sqε Γ D W U θY w hU e₁ r₁ s₁ f₁ hinv₁ hinv₂ hφ r₂ e₂ hψ α hα nca hnca
    θst hst hC₂ hC₃

/-- `homEquivAction_comparison_aux₃` with the unit `U`, the restriction `R` and the action `s`
given through further defining equations. -/
private theorem homEquivAction_comparison_aux₄ {CD CW : Type*} [Category CD] [Category CW]
    {LG : CZ ⥤ CG} {RG : CG ⥤ CZ} (adjG : LG ⊣ RG)
    {LX : CZ ⥤ CX} {RX : CX ⥤ CZ} (adjX : LX ⊣ RX) {LF : CZ ⥤ CF} {RF : CF ⥤ CZ}
    (adjF : LF ⊣ RF) {Lj : CX ⥤ CG} {Rj : CG ⥤ CX} (adjj : Lj ⊣ Rj) {Lh : CX ⥤ CF}
    {Rh : CF ⥤ CX} (adjh : Lh ⊣ Rh) (Li : CX ⥤ CS) (Lx : CS ⥤ CF) (La : CG ⥤ CG)
    (Lc : CX ⥤ CX) (Ls : CS ⥤ CS) (Lτ : CF ⥤ CF) (Lγ : CD ⥤ CG) (Lε : CW ⥤ CG)
    (Lc' : CW ⥤ CW) (ca : LG ⟶ LG ⋙ La) (cc : LX ⟶ LX ⋙ Lc)
    (cτ : LF ⟶ LF ⋙ Lτ) (κj : LG ⟶ LX ⋙ Lj) (κh : LF ⟶ LX ⋙ Lh) (cxi : Lh ⟶ Li ⋙ Lx)
    (sqj : Lc ⋙ Lj ⟶ Lj ⋙ La) (sqi : Li ⋙ Ls ⟶ Lc ⋙ Li) (sqx : Lx ⋙ Lτ ⟶ Ls ⋙ Lx)
    (sqε : Lε ⋙ La ⟶ Lc' ⋙ Lε) (Γ : CZ ⥤ E) (D : CD) (W : CW) (U : Lγ.obj D ⟶ Lε.obj W)
    (U₀ : Lγ.obj D ⟶ Lε.obj W) (hU0 : U = U₀)
    (θY : (Lγ ⋙ La).obj D ⟶ Lγ.obj D) (w : Lc'.obj W ⟶ W)
    (hU : La.map U₀ ≫ sqε.app W ≫ Lε.map w = θY ≫ U₀)
    {O₁ : CZ} (e₁ : RG.obj (Lε.obj W) ⟶ O₁) (r₁ : O₁ ⟶ (Rj ⋙ RX).obj (Lε.obj W))
    (s₁ : (Rj ⋙ RX).obj (Lε.obj W) ⟶ O₁) (f₁ : O₁ ⟶ RG.obj (Lε.obj W))
    (hinv₁ : e₁ ≫ r₁ ≫ s₁ ≫ f₁ = 𝟙 (RG.obj (Lε.obj W)))
    (hinv₂ : s₁ ≫ f₁ ≫ e₁ ≫ r₁ = 𝟙 ((Rj ⋙ RX).obj (Lε.obj W)))
    (hφ : LG.map s₁ ≫ LG.map f₁ ≫ adjG.counit.app (Lε.obj W) =
      κj.app (RX.obj (Rj.obj (Lε.obj W))) ≫ Lj.map (adjX.counit.app (Rj.obj (Lε.obj W))) ≫
        adjj.counit.app (Lε.obj W))
    {O₂ : CZ} (r₂ : (Rh ⋙ RX).obj (Lh.obj (Rj.obj (Lε.obj W))) ⟶ O₂)
    (e₂ : O₂ ⟶ RF.obj (Lh.obj (Rj.obj (Lε.obj W))))
    (hψ : LF.map r₂ ≫ LF.map e₂ ≫ adjF.counit.app (Lh.obj (Rj.obj (Lε.obj W))) =
      κh.app (RX.obj (Rh.obj (Lh.obj (Rj.obj (Lε.obj W))))) ≫
        Lh.map (adjX.counit.app (Rh.obj (Lh.obj (Rj.obj (Lε.obj W))))) ≫
          adjh.counit.app (Lh.obj (Rj.obj (Lε.obj W))))
    (α : (Lε ⋙ Rj ⋙ Li) ⋙ Ls ⟶ Lc' ⋙ Lε ⋙ Rj ⋙ Li)
    (hα : α = Functor.whiskerLeft (Lε ⋙ Rj) sqi ≫ Functor.whiskerRight
      (Functor.whiskerLeft Lε (mateEquiv adjj adjj sqj) ≫ Functor.whiskerRight sqε Rj) Li)
    (nca : Ls.obj ((Lε ⋙ Rj ⋙ Li).obj W) ⟶ (Lε ⋙ Rj ⋙ Li).obj W)
    (hnca : nca = α.app W ≫ (Lε ⋙ Rj ⋙ Li).map w)
    (θst : Lτ.obj (Lx.obj ((Lε ⋙ Rj ⋙ Li).obj W)) ⟶ Lx.obj ((Lε ⋙ Rj ⋙ Li).obj W))
    (hst : θst = sqx.app ((Lε ⋙ Rj ⋙ Li).obj W) ≫ Lx.map nca)
    (hC₂ : ca.app (RX.obj (Rj.obj (Lε.obj W))) ≫ La.map (κj.app (RX.obj (Rj.obj (Lε.obj W)))) =
      κj.app (RX.obj (Rj.obj (Lε.obj W))) ≫ Lj.map (cc.app (RX.obj (Rj.obj (Lε.obj W)))) ≫
        sqj.app (LX.obj (RX.obj (Rj.obj (Lε.obj W)))))
    (hC₃ : cτ.app (RX.obj (Rj.obj (Lε.obj W))) ≫ Lτ.map (κh.app (RX.obj (Rj.obj (Lε.obj W)))) ≫
        Lτ.map (cxi.app (LX.obj (RX.obj (Rj.obj (Lε.obj W))))) ≫
        sqx.app (Li.obj (LX.obj (RX.obj (Rj.obj (Lε.obj W))))) ≫
        Lx.map (sqi.app (LX.obj (RX.obj (Rj.obj (Lε.obj W))))) =
      κh.app (RX.obj (Rj.obj (Lε.obj W))) ≫ Lh.map (cc.app (RX.obj (Rj.obj (Lε.obj W)))) ≫
        cxi.app (Lc.obj (LX.obj (RX.obj (Rj.obj (Lε.obj W))))))
    (a : Γ.obj (RG.obj (Lγ.obj D)) ⟶ Γ.obj (RG.obj (Lγ.obj D)))
    (ha : a = Γ.map (adjG.homEquiv _ _ (ca.app (RG.obj (Lγ.obj D)) ≫
      La.map (adjG.counit.app (Lγ.obj D)) ≫ θY)))
    (R : RG.obj (Lε.obj W) ⟶ RF.obj (Lx.obj ((Lε ⋙ Rj ⋙ Li).obj W)))
    (hR : R = e₁ ≫ r₁ ≫ RX.map (adjh.unit.app (Rj.obj (Lε.obj W))) ≫ r₂ ≫ e₂ ≫
      RF.map (cxi.app (Rj.obj (Lε.obj W))))
    (c : Γ.obj (RG.obj (Lγ.obj D)) ⟶ Γ.obj (RF.obj (Lx.obj ((Lε ⋙ Rj ⋙ Li).obj W))))
    (hc : c = Γ.map (RG.map U ≫ R))
    (s₂ : Γ.obj (RF.obj (Lx.obj ((Lε ⋙ Rj ⋙ Li).obj W))) ⟶
      Γ.obj (RF.obj (Lx.obj ((Lε ⋙ Rj ⋙ Li).obj W))))
    (hs₂ : s₂ = Γ.map (adjF.homEquiv _ _ (cτ.app (RF.obj (Lx.obj ((Lε ⋙ Rj ⋙ Li).obj W))) ≫
      Lτ.map (adjF.counit.app (Lx.obj ((Lε ⋙ Rj ⋙ Li).obj W))) ≫ θst)))
    (s : Γ.obj (RF.obj (Lx.obj ((Lε ⋙ Rj ⋙ Li).obj W))) ⟶
      Γ.obj (RF.obj (Lx.obj ((Lε ⋙ Rj ⋙ Li).obj W))))
    (hs : s = s₂) :
    a ≫ c = c ≫ s := by
  subst hU0 hR hs
  exact homEquivAction_comparison_aux₃ adjG adjX adjF adjj adjh Li Lx La Lc Ls Lτ Lγ Lε Lc' ca cc
    cτ κj κh cxi sqj sqi sqx sqε Γ D W _ θY w hU e₁ r₁ s₁ f₁ hinv₁ hinv₂ hφ r₂ e₂ hψ α hα nca hnca
    θst hst hC₂ hC₃ _ ha _ hc _ hs₂

end Abstract

section AbstractCoherence

variable {C C₁ D' : Type*} [Category C] [Category C₁] [Category D']

/-- A composite `L(s) ≫ L(eqToHom p) ≫ ε` with `p : B = B`, computed from `L(s) ≫ ε = κ ≫ εc` and
`εc = m ≫ εf`. -/
private theorem map_eqToHom_counit_aux (L : D' ⥤ C) {A B : D'} {P Q R : C} (s : A ⟶ B) (p : B = B)
    (ε : L.obj B ⟶ R) (κ : L.obj A ⟶ P) (εc : P ⟶ R) (m : P ⟶ Q) (εf : Q ⟶ R)
    (key : L.map s ≫ ε = κ ≫ εc) (key2 : εc = m ≫ εf) :
    L.map s ≫ L.map (eqToHom p) ≫ ε = κ ≫ m ≫ εf := by
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, key, key2]

/-- The diagram chase behind `compOfEq_generic_paste`. -/
private theorem paste_generic_aux {P0 P1 P2 Q1 Q2 R1 R1' : C}
    {x1 : P0 ⟶ P1} {x2 : P1 ⟶ P2} {y1 : P0 ⟶ Q1} {y2 : Q1 ⟶ Q2} {z : Q2 ⟶ P2}
    {u : P0 ⟶ R1} {v : R1 ⟶ P2} {u' : P0 ⟶ R1'} {mh : R1' ⟶ Q2} {mi : Q2 ⟶ R1'}
    {n : R1' ⟶ P2} (A₁ : u ≫ v = x1 ≫ x2) (A₂ : u' ≫ mh = y1 ≫ y2) (D₁ : z = mi ≫ n)
    (S₁ : u ≫ v = u' ≫ n) (hm : mh ≫ mi = 𝟙 R1') :
    x1 ≫ x2 = y1 ≫ y2 ≫ z := by
  rw [D₁, ← reassoc_of% A₂, reassoc_of% hm, ← S₁, A₁]

/-- The diagram chase behind `compOfEq_point_paste`. -/
private theorem paste_point_aux (Lx : D' ⥤ C) {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 : C} {B0 B1 B2 B3 : D'}
    {t1 : A0 ⟶ A1} {t2 : A1 ⟶ A2} {t3 : A2 ⟶ A3} {t4 : A3 ⟶ Lx.obj B0} {t5 : B0 ⟶ B1}
    {r1 : A0 ⟶ A4} {r2 : A4 ⟶ A5} {r3 : A5 ⟶ Lx.obj B1}
    {u1 : A0 ⟶ A6} {k1 : A6 ⟶ A2} {u2 : A6 ⟶ A7} {k2 : A7 ⟶ A3} {k2i : A3 ⟶ A7}
    {k3 : A7 ⟶ Lx.obj B0} {u3 : A6 ⟶ Lx.obj B2} {k4 : B2 ⟶ B0} {k4i : B0 ⟶ B2} {k5 : B2 ⟶ B1}
    {v0 : A0 ⟶ A8} {v1 : A8 ⟶ Lx.obj B3} {v2 : B3 ⟶ B1}
    {w1 : A0 ⟶ A9} {w2 : A9 ⟶ A5} {w3 : A9 ⟶ Lx.obj B3}
    (L1 : u1 ≫ k1 = t1 ≫ t2) (L2 : u2 ≫ k2 = k1 ≫ t3) (Dx : t4 = k2i ≫ k3)
    (hk2 : k2 ≫ k2i = 𝟙 A7) (L3 : u2 ≫ k3 = u3 ≫ Lx.map k4) (Di : t5 = k4i ≫ k5)
    (hk4 : k4 ≫ k4i = 𝟙 B2) (T₁ : u1 ≫ u3 ≫ Lx.map k5 = v0 ≫ v1 ≫ Lx.map v2)
    (R1 : w1 ≫ w2 = r1 ≫ r2) (R2 : w2 ≫ r3 = w3 ≫ Lx.map v2)
    (T₂ : w1 ≫ w3 ≫ Lx.map v2 = v0 ≫ v1 ≫ Lx.map v2) :
    t1 ≫ t2 ≫ t3 ≫ t4 ≫ Lx.map t5 = r1 ≫ r2 ≫ r3 := by
  subst Dx Di
  rw [Functor.map_comp]
  simp only [Category.assoc]
  rw [← reassoc_of% L1, ← reassoc_of% L2, reassoc_of% hk2, reassoc_of% L3,
    ← Functor.map_comp_assoc, hk4, CategoryTheory.Functor.map_id, Category.id_comp, T₁,
    ← reassoc_of% R1, R2, T₂]

/-- The diagram chase behind `compOfEq_unit_semilinear`. -/
private theorem semilinear_aux (Lγ : C₁ ⥤ C) (Lg : C ⥤ C) (α : Lγ ⋙ Lg ⟶ Lγ) {D V' : C₁}
    (u : D ⟶ V') {A2 A3 B0 B1 : C} {hγi : Lγ.obj V' ⟶ A2} {ph : A2 ⟶ A3} {pi : A3 ⟶ A2}
    {sc : Lg.obj A3 ⟶ B0} {ci : B0 ⟶ A3} {gh' : Lγ.obj V' ⟶ Lg.obj (Lγ.obj V')}
    {wi : Lg.obj A3 ⟶ B1} {wh : B1 ⟶ Lg.obj A3} {ch : B1 ⟶ B0} {h1i : B1 ⟶ A2}
    {h2i : Lg.obj A2 ⟶ A2}
    (D₁ : sc = wi ≫ ch) (I1 : ch ≫ ci ≫ pi = h1i) (I2 : wh ≫ Lg.map pi ≫ h2i = h1i)
    (hw : wi ≫ wh = 𝟙 _) (I3 : gh' ≫ Lg.map hγi ≫ h2i = hγi) (hg' : α.app V' ≫ gh' = 𝟙 _)
    (hp : ph ≫ pi = 𝟙 _) (hp' : pi ≫ ph = 𝟙 _) :
    Lg.map (Lγ.map u ≫ hγi ≫ ph) ≫ sc ≫ ci = α.app D ≫ Lγ.map u ≫ hγi ≫ ph := by
  have nat : Lg.map (Lγ.map u) ≫ α.app V' = α.app D ≫ Lγ.map u := α.naturality u
  have I1' : ch ≫ ci = h1i ≫ ph := by
    rw [← I1]
    simp only [Category.assoc, hp', Category.comp_id]
  have I2' : wi ≫ h1i = Lg.map pi ≫ h2i := by rw [← I2, reassoc_of% hw]
  have I3' : Lg.map hγi ≫ h2i = α.app V' ≫ hγi := by
    calc Lg.map hγi ≫ h2i = α.app V' ≫ gh' ≫ Lg.map hγi ≫ h2i := by rw [reassoc_of% hg']
      _ = α.app V' ≫ hγi := by rw [I3]
  have hpp : Lg.map ph ≫ Lg.map pi = 𝟙 _ := by rw [← Lg.map_comp, hp, Lg.map_id]
  subst D₁
  simp only [Functor.map_comp, Category.assoc]
  rw [I1', reassoc_of% I2', reassoc_of% hpp, reassoc_of% I3', reassoc_of% nat]

end AbstractCoherence

section Coherence

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The composition isomorphism of derived direct images, followed by the counit of the
composite, is the composite of the counits. -/
theorem map_rightDerivedLowerStarComp_hom_counit {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {fg : X ⟶ Z} (h : f ≫ g = fg) (W : DΛ[Λ, X]) :
    L((fg)^*⟦Λ⟧).map ((rightDerivedLowerStarComp Λ f g).hom.app W) ≫
        L((fg)^*⟦Λ⟧).map (eqToHom (congrArg (fun m => R((m)_*⟦Λ⟧).obj W) h)) ≫
        (derivedUpperStarLowerStarAdjunction Λ fg).counit.app W =
      (leftDerivedUpperStarCompOfEq Λ h).hom.app (R((g)_*⟦Λ⟧).obj (R((f)_*⟦Λ⟧).obj W)) ≫
        L((f)^*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ g).counit.app
          (R((f)_*⟦Λ⟧).obj W)) ≫
        (derivedUpperStarLowerStarAdjunction Λ f).counit.app W := by
  subst h
  exact map_eqToHom_counit_aux L((f ≫ g)^*⟦Λ⟧) ((rightDerivedLowerStarComp Λ f g).hom.app W) _
    ((derivedUpperStarLowerStarAdjunction Λ (f ≫ g)).counit.app W)
    ((leftDerivedUpperStarCompOfEq Λ (rfl : f ≫ g = f ≫ g)).hom.app
      (R((g)_*⟦Λ⟧).obj (R((f)_*⟦Λ⟧).obj W)))
    (((derivedUpperStarLowerStarAdjunction Λ g).comp
      (derivedUpperStarLowerStarAdjunction Λ f)).counit.app W)
    (L((f)^*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ g).counit.app (R((f)_*⟦Λ⟧).obj W)))
    ((derivedUpperStarLowerStarAdjunction Λ f).counit.app W)
    (conjugateEquiv_counit ((derivedUpperStarLowerStarAdjunction Λ g).comp
      (derivedUpperStarLowerStarAdjunction Λ f)) (derivedUpperStarLowerStarAdjunction Λ (f ≫ g))
      (leftDerivedUpperStarComp Λ f g).hom W)
    (Adjunction.comp_counit_app (derivedUpperStarLowerStarAdjunction Λ g)
      (derivedUpperStarLowerStarAdjunction Λ f) W)

/-- The pullback comparison of a square through any common value `m` of its two composites. -/
theorem pullbackSquareComparison_hom_app_eq_of_eq {X Y X' Y' : Scheme.{u}} {p : X ⟶ Y}
    {g : Y' ⟶ Y} {p' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : CommSq g' p' p g) {m : X' ⟶ Y}
    (e : p' ≫ g = m) (e' : g' ≫ p = m) (K : DΛ[Λ, Y]) :
    (pullbackSquareComparison Λ sq).hom.app K =
      (leftDerivedUpperStarCompOfEq Λ e).inv.app K ≫
        (leftDerivedUpperStarCompOfEq Λ e').hom.app K := by
  subst e'
  exact NearbyCyclesModel.pullbackSquareComparison_hom_app_eq_compOfEq Λ sq e K

/-- Changing the middle factorization of a transported composition isomorphism. -/
theorem leftDerivedUpperStarCompOfEq_hom_app_comp_of_eq {W X Y Z : Scheme.{u}} (a : W ⟶ X)
    (b : X ⟶ Y) (c : Y ⟶ Z) {m : W ⟶ Y} {abc : W ⟶ Z} (e : a ≫ b = m) (h : m ≫ c = abc)
    (h₀ : (a ≫ b) ≫ c = abc) (K : DΛ[Λ, Z]) :
    (leftDerivedUpperStarCompOfEq Λ h₀).hom.app K ≫
        (leftDerivedUpperStarCompOfEq Λ (rfl : a ≫ b = a ≫ b)).hom.app (L((c)^*⟦Λ⟧).obj K) =
      (leftDerivedUpperStarCompOfEq Λ h).hom.app K ≫
        (leftDerivedUpperStarCompOfEq Λ e).hom.app (L((c)^*⟦Λ⟧).obj K) := by
  subst e
  rfl

/-- A transported composition isomorphism for `x ≫ (i ≫ c)`, written through arbitrary
factorizations `i ≫ c = n` and `x ≫ n = m`. -/
theorem leftDerivedUpperStarCompOfEq_hom_app_map_of_eq {F S X Y Z : Scheme.{u}} (x : F ⟶ S)
    (i : S ⟶ X) (c : X ⟶ Y) (πY : Y ⟶ Z) {πF : F ⟶ Z} {n : S ⟶ Y} {m : F ⟶ Y}
    (e : i ≫ c = n) (h : x ≫ n = m) (H : m ≫ πY = πF) (H₀ : (x ≫ (i ≫ c)) ≫ πY = πF)
    (W : DΛ[Λ, Z]) :
    (leftDerivedUpperStarCompOfEq Λ H).hom.app W ≫
        (leftDerivedUpperStarCompOfEq Λ h).hom.app (L((πY)^*⟦Λ⟧).obj W) ≫
        L((x)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ e).hom.app (L((πY)^*⟦Λ⟧).obj W)) =
      (leftDerivedUpperStarCompOfEq Λ H₀).hom.app W ≫
        (leftDerivedUpperStarCompOfEq Λ (rfl : x ≫ (i ≫ c) = x ≫ (i ≫ c))).hom.app
          (L((πY)^*⟦Λ⟧).obj W) ≫
        L((x)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ (rfl : i ≫ c = i ≫ c)).hom.app
          (L((πY)^*⟦Λ⟧).obj W)) := by
  subst e h
  rfl

/-- The pasting identity for the passage from a geometric generic fibre `G` to the total space
`X` along `j`, for automorphisms `g` of `G` and `c` of `X` with `g ≫ j = j ≫ c`. -/
theorem compOfEq_generic_paste {G X Z : Scheme.{u}} (g : G ⟶ G) (j : G ⟶ X) (c : X ⟶ X)
    {πG : G ⟶ Z} {πX : X ⟶ Z} (hg : g ≫ πG = πG) (hj : j ≫ πX = πG) (hc : c ≫ πX = πX)
    (sq : CommSq g j j c) (W : DΛ[Λ, Z]) :
    (leftDerivedUpperStarCompOfEq Λ hg).hom.app W ≫
        L((g)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hj).hom.app W) =
      (leftDerivedUpperStarCompOfEq Λ hj).hom.app W ≫
        L((j)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hc).hom.app W) ≫
        (pullbackSquareComparison Λ sq).hom.app (L((πX)^*⟦Λ⟧).obj W) :=
  have h₁ : (g ≫ j) ≫ πX = πG := (Category.assoc g j πX).trans ((congrArg (g ≫ ·) hj).trans hg)
  have h₁' : (j ≫ c) ≫ πX = πG := (Category.assoc j c πX).trans ((congrArg (j ≫ ·) hc).trans hj)
  paste_generic_aux
    (leftDerivedUpperStarCompOfEq_hom_app_assoc Λ (rfl : g ≫ j = g ≫ j) hj h₁ hg W)
    (leftDerivedUpperStarCompOfEq_hom_app_assoc Λ (rfl : j ≫ c = j ≫ c) hc h₁' hj W)
    (pullbackSquareComparison_hom_app_eq_of_eq Λ sq (rfl : j ≫ c = j ≫ c) sq.w
      (L((πX)^*⟦Λ⟧).obj W))
    (leftDerivedUpperStarCompOfEq_hom_app_comp_of_eq Λ g j πX sq.w h₁' h₁ W)
    (Iso.hom_inv_id_app (leftDerivedUpperStarCompOfEq Λ (rfl : j ≫ c = j ≫ c))
      (L((πX)^*⟦Λ⟧).obj W))

/-- The pasting identity for the restriction to a point `x` of the special fibre `i`, for
automorphisms `τ`, `s`, `c` of the point, the special fibre and the total space. -/
theorem compOfEq_point_paste {F S X Z : Scheme.{u}} (τ : F ⟶ F) (x : F ⟶ S) (i : S ⟶ X)
    (s : S ⟶ S) (c : X ⟶ X) {πF : F ⟶ Z} {πX : X ⟶ Z} (hτ : τ ≫ πF = πF)
    (hh : (x ≫ i) ≫ πX = πF) (hc : c ≫ πX = πX) (sqx : CommSq x τ s x) (sqi : CommSq i s c i)
    (W : DΛ[Λ, Z]) :
    (leftDerivedUpperStarCompOfEq Λ hτ).hom.app W ≫
        L((τ)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hh).hom.app W) ≫
        L((τ)^*⟦Λ⟧).map ((leftDerivedUpperStarComp Λ x i).hom.app (L((πX)^*⟦Λ⟧).obj W)) ≫
        (pullbackSquareComparison Λ sqx).hom.app (L((i)^*⟦Λ⟧).obj (L((πX)^*⟦Λ⟧).obj W)) ≫
        L((x)^*⟦Λ⟧).map ((pullbackSquareComparison Λ sqi).hom.app (L((πX)^*⟦Λ⟧).obj W)) =
      (leftDerivedUpperStarCompOfEq Λ hh).hom.app W ≫
        L((x ≫ i)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hc).hom.app W) ≫
        (leftDerivedUpperStarComp Λ x i).hom.app (L((c)^*⟦Λ⟧).obj (L((πX)^*⟦Λ⟧).obj W)) :=
  have H1 : (τ ≫ (x ≫ i)) ≫ πX = πF :=
    (Category.assoc τ (x ≫ i) πX).trans ((congrArg (τ ≫ ·) hh).trans hτ)
  have h₁ : (τ ≫ x) ≫ i = τ ≫ (x ≫ i) := Category.assoc τ x i
  have h₂ : x ≫ (s ≫ i) = τ ≫ (x ≫ i) :=
    ((Category.assoc x s i).symm.trans (congrArg (· ≫ i) sqx.w)).trans h₁
  have H7 : ((x ≫ i) ≫ c) ≫ πX = πF :=
    (Category.assoc (x ≫ i) c πX).trans ((congrArg ((x ≫ i) ≫ ·) hc).trans hh)
  have h₂' : x ≫ (i ≫ c) = (x ≫ i) ≫ c := (Category.assoc x i c).symm
  have H₀ : (x ≫ (i ≫ c)) ≫ πX = πF := (congrArg (· ≫ πX) h₂').trans H7
  paste_point_aux L((x)^*⟦Λ⟧)
    (leftDerivedUpperStarCompOfEq_hom_app_assoc Λ (rfl : τ ≫ (x ≫ i) = τ ≫ (x ≫ i)) hh H1 hτ W)
    (leftDerivedUpperStarCompOfEq_hom_app_assoc Λ (rfl : τ ≫ x = τ ≫ x) (rfl : x ≫ i = x ≫ i)
      h₁ rfl (L((πX)^*⟦Λ⟧).obj W))
    (pullbackSquareComparison_hom_app_eq_of_eq Λ sqx (rfl : τ ≫ x = τ ≫ x) sqx.w
      (L((i)^*⟦Λ⟧).obj (L((πX)^*⟦Λ⟧).obj W)))
    (Iso.hom_inv_id_app (leftDerivedUpperStarCompOfEq Λ (rfl : τ ≫ x = τ ≫ x))
      (L((i)^*⟦Λ⟧).obj (L((πX)^*⟦Λ⟧).obj W)))
    (leftDerivedUpperStarCompOfEq_hom_app_assoc Λ sqx.w (rfl : s ≫ i = s ≫ i) h₁ h₂
      (L((πX)^*⟦Λ⟧).obj W))
    (pullbackSquareComparison_hom_app_eq_of_eq Λ sqi (rfl : s ≫ i = s ≫ i) sqi.w
      (L((πX)^*⟦Λ⟧).obj W))
    (Iso.hom_inv_id_app (leftDerivedUpperStarCompOfEq Λ (rfl : s ≫ i = s ≫ i))
      (L((πX)^*⟦Λ⟧).obj W))
    (leftDerivedUpperStarCompOfEq_hom_app_map_of_eq Λ x i c πX sqi.w h₂ H1 H₀ W)
    (leftDerivedUpperStarCompOfEq_hom_app_assoc Λ (rfl : (x ≫ i) ≫ c = (x ≫ i) ≫ c) hc H7 hh W)
    (leftDerivedUpperStarCompOfEq_hom_app_assoc Λ (rfl : x ≫ i = x ≫ i) (rfl : i ≫ c = i ≫ c)
      (rfl : (x ≫ i) ≫ c = (x ≫ i) ≫ c) h₂' (L((πX)^*⟦Λ⟧).obj W))
    (leftDerivedUpperStarCompOfEq_hom_app_map_of_eq Λ x i c πX (rfl : i ≫ c = i ≫ c) h₂' H7 H₀ W)

/-- The unit map to the geometric generic fibre is semilinear: the pullback along `g` of
`Lγ^*(u) ≫ (γ ≫ j₀ = ε ≫ p) ≫ (ε, p)`, followed by the comparison of the square
`ε ≫ c = g ≫ ε` and by `c ≫ p = p`, is `g ≫ γ = γ` followed by the same map. -/
theorem compOfEq_unit_semilinear {G H T X : Scheme.{u}} (γ : G ⟶ H) (j₀ : H ⟶ T) (ε : G ⟶ X)
    (p : X ⟶ T) (g : G ⟶ G) (c : X ⟶ X) (hγ : γ ≫ j₀ = ε ≫ p) (hg : g ≫ γ = γ)
    (hcp : c ≫ p = p) (sq : CommSq ε g c ε) {D : DΛ[Λ, H]} {V : DΛ[Λ, T]}
    (u : D ⟶ L((j₀)^*⟦Λ⟧).obj V) :
    L((g)^*⟦Λ⟧).map (L((γ)^*⟦Λ⟧).map u ≫ (leftDerivedUpperStarCompOfEq Λ hγ).inv.app V ≫
        (leftDerivedUpperStarComp Λ ε p).hom.app V) ≫
        (pullbackSquareComparison Λ sq).hom.app (L((p)^*⟦Λ⟧).obj V) ≫
        L((ε)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hcp).inv.app V) =
      (leftDerivedUpperStarCompOfEq Λ hg).inv.app D ≫ L((γ)^*⟦Λ⟧).map u ≫
        (leftDerivedUpperStarCompOfEq Λ hγ).inv.app V ≫
        (leftDerivedUpperStarComp Λ ε p).hom.app V :=
  have h₁ : (ε ≫ c) ≫ p = ε ≫ p := (Category.assoc ε c p).trans (congrArg (ε ≫ ·) hcp)
  have h₂ : g ≫ (ε ≫ p) = ε ≫ p :=
    ((Category.assoc g ε p).symm.trans (congrArg (· ≫ p) sq.w.symm)).trans h₁
  semilinear_aux L((γ)^*⟦Λ⟧) L((g)^*⟦Λ⟧) (leftDerivedUpperStarCompOfEq Λ hg).inv u
    (pullbackSquareComparison_hom_app_eq_of_eq Λ sq sq.w.symm (rfl : ε ≫ c = ε ≫ c)
      (L((p)^*⟦Λ⟧).obj V))
    (leftDerivedUpperStarCompOfEq_inv_app_assoc Λ (rfl : ε ≫ c = ε ≫ c) hcp h₁
      (rfl : ε ≫ p = ε ≫ p) V)
    (leftDerivedUpperStarCompOfEq_inv_app_assoc Λ sq.w.symm (rfl : ε ≫ p = ε ≫ p) h₁ h₂ V)
    (Iso.inv_hom_id_app (leftDerivedUpperStarCompOfEq Λ sq.w.symm) (L((p)^*⟦Λ⟧).obj V))
    (leftDerivedUpperStarCompOfEq_inv_app_assoc Λ hg hγ hγ h₂ V)
    (Iso.inv_hom_id_app (leftDerivedUpperStarCompOfEq Λ hg) (L((j₀)^*⟦Λ⟧).obj V))
    (Iso.hom_inv_id_app (leftDerivedUpperStarComp Λ ε p) V)
    (Iso.inv_hom_id_app (leftDerivedUpperStarComp Λ ε p) V)

/-! The coherence identities with the isomorphisms and adjunctions of their statements given as
arguments, each equal to the corresponding construction. Instantiated with `rfl`, these keep the
terms passed for the isomorphisms as written. -/

/-- `compOfEq_unit_semilinear` with its isomorphisms as arguments. -/
private theorem compOfEq_unit_semilinear_lb {G H T X : Scheme.{u}} (γ : G ⟶ H) (j₀ : H ⟶ T)
    (ε : G ⟶ X) (p : X ⟶ T) (g : G ⟶ G) (c : X ⟶ X) (hγ : γ ≫ j₀ = ε ≫ p) (hg : g ≫ γ = γ)
    (hcp : c ≫ p = p) (sq : CommSq ε g c ε) {D : DΛ[Λ, H]} {V : DΛ[Λ, T]}
    (u : D ⟶ L((j₀)^*⟦Λ⟧).obj V)
    (Iγ : type_of% (leftDerivedUpperStarCompOfEq Λ hγ))
    (hIγ : Iγ = leftDerivedUpperStarCompOfEq Λ hγ)
    (Iεp : type_of% (leftDerivedUpperStarComp Λ ε p)) (hIεp : Iεp = leftDerivedUpperStarComp Λ ε p)
    (Psq : type_of% (pullbackSquareComparison Λ sq)) (hPsq : Psq = pullbackSquareComparison Λ sq)
    (Icp : type_of% (leftDerivedUpperStarCompOfEq Λ hcp))
    (hIcp : Icp = leftDerivedUpperStarCompOfEq Λ hcp)
    (Ig : type_of% (leftDerivedUpperStarCompOfEq Λ hg))
    (hIg : Ig = leftDerivedUpperStarCompOfEq Λ hg) :
    L((g)^*⟦Λ⟧).map (L((γ)^*⟦Λ⟧).map u ≫ Iγ.inv.app V ≫ Iεp.hom.app V) ≫
        Psq.hom.app (L((p)^*⟦Λ⟧).obj V) ≫ L((ε)^*⟦Λ⟧).map (Icp.inv.app V) =
      Ig.inv.app D ≫ L((γ)^*⟦Λ⟧).map u ≫ Iγ.inv.app V ≫ Iεp.hom.app V := by
  subst hIγ hIεp hPsq hIcp hIg
  exact compOfEq_unit_semilinear Λ γ j₀ ε p g c hγ hg hcp sq u

/-- `map_rightDerivedLowerStarComp_hom_counit` with its isomorphisms and adjunctions as
arguments. -/
private theorem map_rightDerivedLowerStarComp_hom_counit_lb {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    {fg : X ⟶ Z} (h : f ≫ g = fg) (W : DΛ[Λ, X])
    (ρ : type_of% (rightDerivedLowerStarComp Λ f g)) (hρ : ρ = rightDerivedLowerStarComp Λ f g)
    (adj : type_of% (derivedUpperStarLowerStarAdjunction Λ fg))
    (hadj : adj = derivedUpperStarLowerStarAdjunction Λ fg)
    (I : type_of% (leftDerivedUpperStarCompOfEq Λ h)) (hI : I = leftDerivedUpperStarCompOfEq Λ h)
    (adjg : type_of% (derivedUpperStarLowerStarAdjunction Λ g))
    (hadjg : adjg = derivedUpperStarLowerStarAdjunction Λ g)
    (adjf : type_of% (derivedUpperStarLowerStarAdjunction Λ f))
    (hadjf : adjf = derivedUpperStarLowerStarAdjunction Λ f) :
    L((fg)^*⟦Λ⟧).map (ρ.hom.app W) ≫
        L((fg)^*⟦Λ⟧).map (eqToHom (congrArg (fun m => R((m)_*⟦Λ⟧).obj W) h)) ≫
        adj.counit.app W =
      I.hom.app (R((g)_*⟦Λ⟧).obj (R((f)_*⟦Λ⟧).obj W)) ≫
        L((f)^*⟦Λ⟧).map (adjg.counit.app (R((f)_*⟦Λ⟧).obj W)) ≫ adjf.counit.app W := by
  subst hρ hadj hI hadjg hadjf
  exact map_rightDerivedLowerStarComp_hom_counit Λ f g h W

/-- `compOfEq_generic_paste` with its isomorphisms as arguments. -/
private theorem compOfEq_generic_paste_lb {G X Z : Scheme.{u}} (g : G ⟶ G) (j : G ⟶ X) (c : X ⟶ X)
    {πG : G ⟶ Z} {πX : X ⟶ Z} (hg : g ≫ πG = πG) (hj : j ≫ πX = πG) (hc : c ≫ πX = πX)
    (sq : CommSq g j j c) (W : DΛ[Λ, Z])
    (Ig : type_of% (leftDerivedUpperStarCompOfEq Λ hg))
    (hIg : Ig = leftDerivedUpperStarCompOfEq Λ hg)
    (Ij : type_of% (leftDerivedUpperStarCompOfEq Λ hj))
    (hIj : Ij = leftDerivedUpperStarCompOfEq Λ hj)
    (Ic : type_of% (leftDerivedUpperStarCompOfEq Λ hc))
    (hIc : Ic = leftDerivedUpperStarCompOfEq Λ hc)
    (Psq : type_of% (pullbackSquareComparison Λ sq)) (hPsq : Psq = pullbackSquareComparison Λ sq) :
    Ig.hom.app W ≫ L((g)^*⟦Λ⟧).map (Ij.hom.app W) =
      Ij.hom.app W ≫ L((j)^*⟦Λ⟧).map (Ic.hom.app W) ≫ Psq.hom.app (L((πX)^*⟦Λ⟧).obj W) := by
  subst hIg hIj hIc hPsq
  exact compOfEq_generic_paste Λ g j c hg hj hc sq W

/-- `compOfEq_point_paste` with its isomorphisms as arguments. -/
private theorem compOfEq_point_paste_lb {F S X Z : Scheme.{u}} (τ : F ⟶ F) (x : F ⟶ S) (i : S ⟶ X)
    (s : S ⟶ S) (c : X ⟶ X) {πF : F ⟶ Z} {πX : X ⟶ Z} (hτ : τ ≫ πF = πF)
    (hh : (x ≫ i) ≫ πX = πF) (hc : c ≫ πX = πX) (sqx : CommSq x τ s x) (sqi : CommSq i s c i)
    (W : DΛ[Λ, Z])
    (Iτ : type_of% (leftDerivedUpperStarCompOfEq Λ hτ))
    (hIτ : Iτ = leftDerivedUpperStarCompOfEq Λ hτ)
    (Ih : type_of% (leftDerivedUpperStarCompOfEq Λ hh))
    (hIh : Ih = leftDerivedUpperStarCompOfEq Λ hh)
    (Ic : type_of% (leftDerivedUpperStarCompOfEq Λ hc))
    (hIc : Ic = leftDerivedUpperStarCompOfEq Λ hc)
    (Ixi : type_of% (leftDerivedUpperStarComp Λ x i)) (hIxi : Ixi = leftDerivedUpperStarComp Λ x i)
    (Px : type_of% (pullbackSquareComparison Λ sqx)) (hPx : Px = pullbackSquareComparison Λ sqx)
    (Pi : type_of% (pullbackSquareComparison Λ sqi)) (hPi : Pi = pullbackSquareComparison Λ sqi) :
    Iτ.hom.app W ≫ L((τ)^*⟦Λ⟧).map (Ih.hom.app W) ≫
        L((τ)^*⟦Λ⟧).map (Ixi.hom.app (L((πX)^*⟦Λ⟧).obj W)) ≫
        Px.hom.app (L((i)^*⟦Λ⟧).obj (L((πX)^*⟦Λ⟧).obj W)) ≫
        L((x)^*⟦Λ⟧).map (Pi.hom.app (L((πX)^*⟦Λ⟧).obj W)) =
      Ih.hom.app W ≫ L((x ≫ i)^*⟦Λ⟧).map (Ic.hom.app W) ≫
        Ixi.hom.app (L((c)^*⟦Λ⟧).obj (L((πX)^*⟦Λ⟧).obj W)) := by
  subst hIτ hIh hIc hIxi hPx hPi
  exact compOfEq_point_paste Λ τ x i s c hτ hh hc sqx sqi W

end Coherence

section Concrete

set_option quotPrecheck false

variable {k : Type u} [Field k]

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "η₀" => puncturedEnd k FourierEnd.zero
local notation "j₀" => puncturedEndToTrait k FourierEnd.zero
local notation "i₀" => endClosedPoint k
local notation "f₀" => (𝟙 (endTrait k FourierEnd.zero))
local notation "ι₀" => endStrictRingHom k
local notation "Mε" => (traitNearbyModel (endStrictRingHom k) (𝟙 (endTrait k FourierEnd.zero))).ε
local notation "Mj" => (traitNearbyModel (endStrictRingHom k) (𝟙 (endTrait k FourierEnd.zero))).j
local notation "Mi" => (traitNearbyModel (endStrictRingHom k) (𝟙 (endTrait k FourierEnd.zero))).i
local notation "MX" =>
  (traitNearbyModel (endStrictRingHom k) (𝟙 (endTrait k FourierEnd.zero))).total
local notation "xt" => traitStrictClosedPoint (k := k)
local notation "hσ[" σ "]" => strictRingGalois_comp_endStrictRingHom (k := k) σ
local notation "gt[" σ "]" => traitNearbyGenericGalois (𝟙 (endTrait k FourierEnd.zero)) σ
  (strictRingGalois_comp_endStrictRingHom σ)
local notation "ct[" σ "]" => strictChartGalois (𝟙 (endTrait k FourierEnd.zero)) σ
  (strictRingGalois_comp_endStrictRingHom σ)
local notation "st[" σ "]" => strictChartSpecialGalois (𝟙 (endTrait k FourierEnd.zero)) σ
  (strictRingGalois_comp_endStrictRingHom σ)
local notation "φt[" σ "]" => traitNearbyModelGalois (𝟙 (endTrait k FourierEnd.zero)) σ
  (strictRingGalois_comp_endStrictRingHom σ)
local notation "τt[" σ "]" => Spec.map (CommRingCat.ofHom (strictResidueGalois (k := k) σ))
local notation "Bt[" Λ ", " D "]" => D((puncturedEndToTrait k FourierEnd.zero)_!open⟦Λ⟧).obj D
local notation "Wt[" Λ ", " D "]" => strictChartPullback Λ (endStrictRingHom k)
  (𝟙 (endTrait k FourierEnd.zero)) (D((puncturedEndToTrait k FourierEnd.zero)_!open⟦Λ⟧).obj D)
local notation "Pt[" Λ ", " D "]" => L(((traitNearbyModel (endStrictRingHom k)
  (𝟙 (endTrait k FourierEnd.zero))).ε)^*⟦Λ⟧).obj (strictChartPullback Λ (endStrictRingHom k)
  (𝟙 (endTrait k FourierEnd.zero)) (D((puncturedEndToTrait k FourierEnd.zero)_!open⟦Λ⟧).obj D))

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

local notation "hx[" σ "]" =>
  rationalStrictChartPoint_galois (f := (𝟙 (endTrait k FourierEnd.zero)))
    (endClosedPoint k) (Category.comp_id _) σ
local notation "RSCP" => rationalStrictChartPoint (f := (𝟙 (endTrait k FourierEnd.zero)))
  (endClosedPoint k) (Category.comp_id _)

set_option maxHeartbeats 400000 in
/-- **Galois equivariance of the geometric generic fibre comparison**: the comparison from the
geometric generic fibre of `D` to the stalk of the nearby cycles of `Dj_! D` at the rational
closed point intertwines the two actions of `σ`. -/
theorem traitGenericFibreAction_comp_comparison (D : DΛ[Λ, η₀])
    (σ : Gal(endGenericClosure k/endField k)) :
    traitGenericFibreAction Λ D σ ≫ traitGenericFibreComparison Λ D =
      traitGenericFibreComparison Λ D ≫
        rationalNearbyStalkAction (f := f₀) Λ (D((j₀)_!open⟦Λ⟧).obj D) i₀
          (Category.comp_id _) σ := by
  have ha := zeta_type% (traitGenericFibreAction.eq_1 Λ D σ)
  have hc := traitGenericFibreComparison.eq_1 Λ D
  have hR := zeta_type% (traitNearbySectionsRestriction.eq_1 Λ (Bt[Λ, D]))
  have hs := rationalNearbyStalkAction.eq_1 (f := f₀) Λ (Bt[Λ, D]) i₀ (Category.comp_id _) σ
  have hs₂ := zeta_type% (arithmeticNearbyStalkAction.eq_1 (ι := ι₀) (f := f₀) Λ (Bt[Λ, D])
    (F := strictResidueRing k) RSCP σ (hσ[σ]) (strictResidueGalois (k := k) σ) (hx[σ]))
  have hU0 := zeta_type% (traitGenericFibreUnit.eq_1 Λ D)
  have hα := zeta_type% (NearbyCyclesModel.Hom.pullbackExchange.eq_1 Λ (φt[σ]))
  have hnca := zeta_type% (nearbyCyclesAction.eq_1 Λ f₀ (Bt[Λ, D]) σ (hσ[σ]))
  have hst := arithmeticNearbyStalkTransport_eq Λ (Bt[Λ, D]) RSCP σ (hσ[σ])
    (strictResidueGalois (k := k) σ) (hx[σ])
  have hUb := compOfEq_unit_semilinear_lb Λ (traitGeometricGenericPoint k) j₀ Mε
    (strictChartProjection ι₀ f₀) (gt[σ]) (ct[σ]) (traitGeometricGenericPoint_comp (k := k))
    (traitNearbyGenericGalois_geometricGenericPoint σ) (strictChartGalois_projection σ (hσ[σ]))
    (φt[σ]).commSq_ε (D := D) (V := Bt[Λ, D])
    ((derivedOpenImmersionLowerShriekUpperStarAdjunction Λ j₀).unit.app D ≫
      (leftDerivedUpperStarIsoMapDerivedCategory_of_isOpenImmersion Λ j₀).inv.app (Bt[Λ, D]))
    (leftDerivedUpperStarCompOfEq Λ (traitGeometricGenericPoint_comp (k := k)) :) rfl
    (leftDerivedUpperStarComp Λ Mε (strictChartProjection ι₀ f₀) :) rfl
    (pullbackSquareComparison Λ (φt[σ]).commSq_ε :) rfl
    (leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ (hσ[σ])) :) rfl
    (leftDerivedUpperStarCompOfEq Λ (traitNearbyGenericGalois_geometricGenericPoint σ) :) rfl
  have hφ := map_rightDerivedLowerStarComp_hom_counit_lb Λ Mj (toSpecZ MX) (comp_toSpecZ Mj)
    (Pt[Λ, D])
    (rightDerivedLowerStarComp Λ Mj (toSpecZ MX) :) rfl
    (derivedUpperStarLowerStarAdjunction Λ (toSpecZ (traitNearbyGeneric ι₀ f₀)) :) rfl
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ Mj) :) rfl
    (derivedUpperStarLowerStarAdjunction Λ (toSpecZ MX) :) rfl
    (derivedUpperStarLowerStarAdjunction Λ Mj :) rfl
  have hψ := map_rightDerivedLowerStarComp_hom_counit_lb Λ (xt ≫ Mi) (toSpecZ MX)
    (comp_toSpecZ (xt ≫ Mi)) (L((xt ≫ Mi)^*⟦Λ⟧).obj (R((Mj)_*⟦Λ⟧).obj (Pt[Λ, D])))
    (rightDerivedLowerStarComp Λ (xt ≫ Mi) (toSpecZ MX) :) rfl
    (derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of (strictResidueRing k)))) :) rfl
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (xt ≫ Mi)) :) rfl
    (derivedUpperStarLowerStarAdjunction Λ (toSpecZ MX) :) rfl
    (derivedUpperStarLowerStarAdjunction Λ (xt ≫ Mi) :) rfl
  have hinv₁ := eqToHom_natIso_inv_hom_eqToHom_aux
    (rightDerivedLowerStarComp Λ Mj (toSpecZ MX) :) (Pt[Λ, D])
    (congrArg (fun h => (R((h)_*⟦Λ⟧)).obj (Pt[Λ, D])) (comp_toSpecZ Mj).symm)
    (congrArg (fun m => R((m)_*⟦Λ⟧).obj (Pt[Λ, D])) (comp_toSpecZ Mj))
  have hinv₂ := natIso_hom_eqToHom_eqToHom_inv_aux
    (rightDerivedLowerStarComp Λ Mj (toSpecZ MX) :) (Pt[Λ, D])
    (congrArg (fun h => (R((h)_*⟦Λ⟧)).obj (Pt[Λ, D])) (comp_toSpecZ Mj).symm)
    (congrArg (fun m => R((m)_*⟦Λ⟧).obj (Pt[Λ, D])) (comp_toSpecZ Mj))
  have hC₂ := compOfEq_generic_paste_lb Λ (gt[σ]) Mj (ct[σ])
    (comp_toSpecZ (gt[σ])) (comp_toSpecZ Mj) (comp_toSpecZ (ct[σ]))
    (φt[σ]).commSq_j (R((toSpecZ MX)_*⟦Λ⟧).obj (R((Mj)_*⟦Λ⟧).obj (Pt[Λ, D])))
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (gt[σ])) :) rfl
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ Mj) :) rfl
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (ct[σ])) :) rfl
    (pullbackSquareComparison Λ (φt[σ]).commSq_j :) rfl
  have hC₃ := compOfEq_point_paste_lb Λ (τt[σ]) xt Mi (st[σ]) (ct[σ])
    (comp_toSpecZ (τt[σ])) (comp_toSpecZ (xt ≫ Mi)) (comp_toSpecZ (ct[σ]))
    (CommSq.mk (hx[σ])) (φt[σ]).commSq_i
    (R((toSpecZ MX)_*⟦Λ⟧).obj (R((Mj)_*⟦Λ⟧).obj (Pt[Λ, D])))
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (τt[σ])) :) rfl
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (xt ≫ Mi)) :) rfl
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (ct[σ])) :) rfl
    (leftDerivedUpperStarComp Λ xt Mi :) rfl
    (pullbackSquareComparison Λ (CommSq.mk (hx[σ])) :) rfl
    (pullbackSquareComparison Λ (φt[σ]).commSq_i :) rfl
  revert ha hc hR hs hs₂ hU0 hα hnca hst hUb hφ hψ hinv₁ hinv₂ hC₂ hC₃
  canonicalize_proofs
  generalize_found a := traitGenericFibreAction Λ D σ
  generalize_found c := traitGenericFibreComparison Λ D
  generalize_found R := traitNearbySectionsRestriction Λ (Bt[Λ, D])
  generalize_found s :=
    rationalNearbyStalkAction (f := f₀) Λ (Bt[Λ, D]) i₀ (Category.comp_id _) σ
  generalize_found s₂ := arithmeticNearbyStalkAction (ι := ι₀) (f := f₀) Λ (Bt[Λ, D])
    (F := strictResidueRing k) RSCP σ (hσ[σ]) (strictResidueGalois (k := k) σ) (hx[σ])
  generalize_found U := traitGenericFibreUnit Λ D
  generalize_found nca := nearbyCyclesAction Λ f₀ (Bt[Λ, D]) σ (hσ[σ])
  generalize_found θst := arithmeticNearbyStalkTransport Λ (Bt[Λ, D]) RSCP σ (hσ[σ])
    (strictResidueGalois (k := k) σ) (hx[σ])
  generalize_found α := (φt[σ]).pullbackExchange Λ
  generalize_found adjG :=
    derivedUpperStarLowerStarAdjunction Λ (toSpecZ (traitNearbyGeneric ι₀ f₀))
  generalize_found adjX := derivedUpperStarLowerStarAdjunction Λ (toSpecZ MX)
  generalize_found adjF := derivedUpperStarLowerStarAdjunction Λ
    (toSpecZ (Spec (.of (strictResidueRing k))))
  generalize_found adjj := derivedUpperStarLowerStarAdjunction Λ Mj
  generalize_found adjh := derivedUpperStarLowerStarAdjunction Λ (xt ≫ Mi)
  generalize_found adjO := derivedOpenImmersionLowerShriekUpperStarAdjunction Λ j₀
  generalize_found isoO := leftDerivedUpperStarIsoMapDerivedCategory_of_isOpenImmersion Λ j₀
  generalize_found ca := leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (gt[σ]))
  generalize_found cc := leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (ct[σ]))
  generalize_found cτ := leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (τt[σ]))
  generalize_found κj := leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ Mj)
  generalize_found κh := leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (xt ≫ Mi))
  generalize_found Ig :=
    leftDerivedUpperStarCompOfEq Λ (traitNearbyGenericGalois_geometricGenericPoint σ)
  generalize_found Icp := leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ (hσ[σ]))
  generalize_found Iγ := leftDerivedUpperStarCompOfEq Λ (traitGeometricGenericPoint_comp (k := k))
  generalize_found cxi := leftDerivedUpperStarComp Λ xt Mi
  generalize_found Iεp := leftDerivedUpperStarComp Λ Mε (strictChartProjection ι₀ f₀)
  generalize_found sqj := pullbackSquareComparison Λ (φt[σ]).commSq_j
  generalize_found sqi := pullbackSquareComparison Λ (φt[σ]).commSq_i
  generalize_found sqx := pullbackSquareComparison Λ (CommSq.mk (hx[σ]))
  generalize_found sqε := pullbackSquareComparison Λ (φt[σ]).commSq_ε
  generalize_found ρ₁ := rightDerivedLowerStarComp Λ Mj (toSpecZ MX)
  generalize_found ρ₂ := rightDerivedLowerStarComp Λ (xt ≫ Mi) (toSpecZ MX)
  intro ρ₂ ρ₁ sqε sqx sqi sqj Iεp cxi Iγ Icp Ig κh κj cτ cc ca isoO adjO adjh adjj adjF adjX adjG
    α θst nca U s₂ s R c a ha hc hR hs hs₂ hU0 hα hnca hst hUb hφ hψ hinv₁ hinv₂ hC₂ hC₃
  apply_unchecked homEquivAction_comparison_aux₄ with [W := Wt[Λ, D]]
    using [hU0, hUb, hinv₁, hinv₂, hφ, hψ, hα, hnca, hst, hC₂, hC₃, ha, hR, hc, hs₂, hs]

/-- **The comparison isomorphism of the geometric generic fibre** over a finite field: the
comparison `traitGenericFibreComparison Λ D` from `RΓ(η̄, D)` to the stalk at the rational
closed point of the identity-chart nearby cycles of `Dj_! D`, as an isomorphism
(`isIso_traitGenericFibreComparison`). -/
def traitGenericFibreComparisonIso [Finite k] (D : DΛ[Λ, η₀]) :
    traitGenericFibreComplex Λ D ≅
      arithmeticNearbyStalkComplex Λ (D((j₀)_!open⟦Λ⟧).obj D) (traitStrictClosedPoint (k := k)) :=
  haveI := isIso_traitGenericFibreComparison Λ D
  asIso (traitGenericFibreComparison Λ D)

/-- The comparison isomorphism has the comparison as its underlying morphism. -/
theorem traitGenericFibreComparisonIso_hom [Finite k] (D : DΛ[Λ, η₀]) :
    (traitGenericFibreComparisonIso Λ D).hom = traitGenericFibreComparison Λ D :=
  rfl

/-- **The geometric generic fibre comparison on the origin trait** over a finite field is
invertible and intertwines the actions of `Gal(endGenericClosure k/endField k)` on the
geometric generic fibre and on the nearby stalk. -/
theorem isTraitGenericFibreComparison [Finite k] (D : DΛ[Λ, η₀]) :
    IsTraitGenericFibreComparison Λ D :=
  ⟨isIso_traitGenericFibreComparison Λ D, traitGenericFibreAction_comp_comparison Λ D⟩

end Concrete

end Langlands.Henniart.Laumon
