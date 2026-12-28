import Langlands.Stabilization.Geometric.UnipotentInsertedTransfer
import Langlands.Stabilization.Geometric.UnipotentHeckeUnits

/-! # The source projection of matching pairs at the added finite places -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Filter Set
open Langlands.Stabilization.Geometric Langlands.Stabilization.Geometric.PlaceProjection
open Langlands.Stabilization.Ordinary.RealizedTests
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization

attribute [local instance] Geometric.Component.pointTopology

variable {F : Type} [Field F] [NumberField F] {V W : Finset (Place F)}

namespace Ordinary.RealizedTests.LocalLabels

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G} (L : TransferLevels G)
    (ζ : Z.Character) (hw : ∀ w, Sum.inl w ∉ W) (a : ∀ i, (L.tests ζ).Local i)

include hw in
private theorem inserted_local (v : ↥W) (j : (G.localGroup v.val).Index) :
    let f := (ofLevels L ζ).insertedValue a v.val j
    IsLocallyConstant f ∧ (∀ z x, f (GroupScheme.rationalPoints.map ((Z.localTorus v.val).embed j) z * x) =
      ((ζ.localCharacter v.val z : ℂ)⁻¹) * f x) ∧
    ∃ K, IsCompact K ∧ ∀ x, f x ≠ 0 →
      ∃ z, GroupScheme.rationalPoints.map ((Z.localTorus v.val).embed j) z * x ∈ K := by
  rcases v with ⟨w | p,hp⟩
  · exact absurd hp (hw w)
  · have h := (a (some p) j).property
    refine ⟨h.1,fun z x => ?_,h.2.2⟩
    rw [← Units.val_inv_eq_inv_val]
    exact h.2.1 z x

include hw in
theorem inserted_mem : (ofLevels L ζ).inserted a W ∈ finiteHecke ζ W := by
  let c := ofLevels L ζ
  have hl : IsLocallyConstant (c.inserted a W) := by
    intro s
    rw [isOpen_sigma_iff]
    intro j
    have h : IsLocallyConstant (fun x : G.ComponentPoints W j => c.inserted a W ⟨j,x⟩) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      have e (v : W) := ((inserted_local L ζ hw a v (j v)).1.comp_continuous
        (continuous_apply (A := fun w : W => ((G.localGroup w.val).component (j w)).points) v)).eventually_eq x
      filter_upwards [eventually_all.mpr e] with y hy
      exact Finset.prod_congr rfl (fun v _ => hy v)
    exact h s
  refine ⟨?_,hl,?_⟩
  · intro j x z
    change (∏ v : W, c.insertedValue a v.val (j v) (Z.embedAt W j z v * x v)) =
      (((∏ v : W, ζ.localCharacter v.val (z v)) : ℂˣ) : ℂ)⁻¹ * ∏ v : W, c.insertedValue a v.val (j v) (x v)
    rw [Units.coe_prod,← Finset.prod_inv_distrib,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => (inserted_local L ζ hw a v (j v)).2.1 (z v) (x v)
  · let : Finite G.Index := G.finite
    have : Finite (G.Indices W) := Finite.of_surjective _ (G.onto W)
    choose K hK he using fun (j : G.Indices W) (v : W) => (inserted_local L ζ hw a v (j v)).2.2
    let C (j : G.Indices W) := (Sigma.mk j : G.ComponentPoints W j → G.Points W) ''
      Set.pi Set.univ (K j)
    have hc (j) : IsCompact (C j) := (isCompact_univ_pi (hK j)).image continuous_sigmaMk
    refine ⟨⋃ j, C j,isCompact_iUnion hc,?_⟩
    have hs : IsClosed (Function.support (c.inserted a W)) := (hl.isOpen_fiber 0).isClosed_compl
    rw [hs.closure_eq]
    rintro ⟨j,x⟩ hx
    have hn (v : W) : c.insertedValue a v.val (j v) (x v) ≠ 0 :=
      fun h => hx (Finset.prod_eq_zero (Finset.mem_univ v) h)
    choose z hz using fun v => he j v (x v) (hn v)
    exact ⟨z,mem_iUnion.mpr ⟨j,_,fun v _ => hz v,rfl⟩⟩

/-- The span of finite products of the local component tests, viewed as
functions on the complete set of local tuples. -/
def insertedHecke (W : Finset (Place F)) : Submodule ℂ (G.Points W → ℂ) :=
  Submodule.span ℂ (Set.range fun a => (ofLevels L ζ).inserted a W)

include hw in
theorem insertedHecke_le : insertedHecke L ζ W ≤ finiteHecke ζ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact inserted_mem L ζ hw a

end Ordinary.RealizedTests.LocalLabels

namespace Geometric.RealizedTransfer.Level

variable [DecidableEq (Place F)] {S : Setting F} {Z : GlobalCentralTorus S.G} {ζ : Z.Character}
    {T : GeometricTests ζ V} {U : GeometricTests ζ W} {D : DistributionBasis ζ V T}
    {E : DistributionBasis ζ W U} {c : ProperClass S V} {A : RealizedTransfer D c} {B : A.Level E}
    (P : GlobalCentralTorus.UnramifiedProduct D E) (Q : GlobalCentralTorus.UnramifiedProduct A.basis B.basis)

/-- Local transfer gives all finite products in the first projection of
the space of matching pairs, including their arbitrary linear combinations. -/
theorem insertedPairs_source (H : A.data.Hypotheses)
    (hs : finiteHecke ζ (W \ V) ≤ P.tests)
    (ht : finiteHecke A.setup.targetCharacter (W \ V) ≤ Q.tests) :
    (insertedPairs P Q).map (P.tests.subtype.comp (LinearMap.fst ℂ P.tests Q.tests)) =
      LocalLabels.insertedHecke A.setup.sourceLevels ζ (W \ V) := by
  have hw (w) (h : Sum.inl w ∈ W \ V) := (Finset.mem_sdiff.mp h).2 (T.arch w)
  rw [insertedPairs,LocalLabels.insertedHecke,Submodule.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨t,⟨a,b,_,he,_⟩,rfl⟩
    exact ⟨a,he.symm⟩
  · rintro ⟨a,rfl⟩
    choose b hb using fun i => (A.data.inputs H).existsMatches i (a i)
    let x : P.tests := ⟨_,hs (LocalLabels.inserted_mem A.setup.sourceLevels ζ hw a)⟩
    let y : Q.tests := ⟨_,ht (LocalLabels.inserted_mem A.setup.targetLevels A.setup.targetCharacter hw
      fun i => TargetLevels.block A.setup i (b i))⟩
    exact ⟨(x,y),⟨a,b,fun i _ _ => hb i,rfl,rfl⟩,rfl⟩

end Geometric.RealizedTransfer.Level
end Langlands.Stabilization
