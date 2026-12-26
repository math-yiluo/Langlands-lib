import Langlands.Stabilization.Geometric.UnipotentCellIntegrals
import Langlands.Stabilization.Geometric.UnipotentLeviMeasure

/-! # The induced measure from a normalized parabolic integral -/

noncomputable section
open Langlands.Global Langlands.TraceFormula Langlands.Aubert.General
open MeasureTheory MeasureTheory.Measure Topology Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

universe u v w r

namespace Langlands.Stabilization.Geometric

/-- The topological parabolic factors in the ambient height group,
with the Haar measures used in the constant term. -/
structure ParabolicFactors (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] where
  P : Subgroup G
  M : Subgroup G
  U : Subgroup G
  K : Subgroup G
  [compactM : LocallyCompactSpace M]
  [compactU : LocallyCompactSpace U]
  decomp : IsSemidirectDecomposition P M U
  continuous : Continuous decomp.projection
  closed : IsClosed (P : Set G)
  compact : IsCompact (K : Set G)
  iwasawa : ∀ g : G, ∃ p : P, ∃ k ∈ K, (p : G) * k = g
  modM : ∀ m : M, modularCharacter m = 1
  modU : ∀ a : U, modularCharacter a = 1
  dg : Measure G
  du : Measure U
  dk : Measure K
  [haarG : dg.IsHaarMeasure]
  [rightG : dg.IsMulRightInvariant]
  [haarU : du.IsHaarMeasure]
  [haarK : dk.IsHaarMeasure]

namespace LeviInduction
open Descent GeometricTests
attribute [local instance] partTopology GlobalCentralTorus.domain_group
  GlobalCentralTorus.domain_hausdorff GlobalCentralTorus.domain_secondCountable
  GlobalCentralTorus.domain_locallyCompact

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {A : CoefficientCase.{u,v,w,r} F} {H B : Type u}

local instance domainMeasurable (Z : GlobalCentralTorus G) (V : Finset (Place F))
    (j : G.Indices V) : MeasurableSpace (Z.domain V j) := borel _

local instance domainBorel (Z : GlobalCentralTorus G) (V : Finset (Place F))
    (j : G.Indices V) : BorelSpace (Z.domain V j) := ⟨rfl⟩

variable (I : LeviInduction A) (Q : UnipotentSeries I.M.D H) (y : H)

abbrev sourceIndex := I.M.G.indices I.M.V (Q.P.rep y).i
abbrev Source := I.M.Z.domain I.M.V (I.sourceIndex Q y)

/-- A choice of parabolic and a comparison of the two Levi height groups.
The smaller group embeds into the larger one, which in turn maps back
into the full product of the Levi components. -/
structure Parabolic where
  D : ParabolicFactors (I.Target Q y)
  e : I.Source Q y →* D.M
  closed : IsClosedEmbedding e
  forget : D.M →* I.M.G.ComponentPoints I.M.V (I.sourceIndex Q y)
  injective : Function.Injective forget
  compatible : ∀ a, forget (e a) = a.val
  point : (e (Q.P.rep y).heightPoint).val.val = A.G.rationalAt A.V (I.targetIndex Q.P y)
    (rationalPoints.map (I.embedding.map (Q.P.rep y).i) ((Q.P.rep y).s⁻¹ * (Q.P.rep y).x))

namespace Parabolic

variable {I Q y} (C : I.Parabolic Q y)

theorem lift (g : C.D.M) : ∃ l : I.Source Q y, ∀ t, g⁻¹ * C.e t * g = C.e (l⁻¹ * t * l) := by
  obtain ⟨z,hz,hm⟩ := I.M.Z.heightCorrection I.M.T.arch (I.sourceIndex Q y) (C.forget g)
  refine ⟨⟨_,hm⟩,fun t => C.injective ?_⟩
  rw [map_mul, map_mul, map_inv, C.compatible, C.compatible]
  change _ = (C.forget g * z)⁻¹ * t.val * (C.forget g * z)
  rw [mul_inv_rev]
  have hz' := Subgroup.mem_center_iff.mp hz ((C.forget g)⁻¹ * t.val * C.forget g)
  rw [show z⁻¹ * (C.forget g)⁻¹ * t.val * (C.forget g * z) =
    z⁻¹ * ((C.forget g)⁻¹ * t.val * C.forget g * z) by simp only [mul_assoc], hz', inv_mul_cancel_left]

/-- Restriction to the source representative's conjugates eliminates the
modular factor of the normalized constant term on unipotent points. -/
def Normalized : Prop :=
  ∀ f : A.T.space, ∃ g : I.M.T.space, I.constantTerm f g ∧ ∀ t : I.Source Q y,
    let a := t⁻¹ * (Q.P.rep y).heightPoint * t
    (∫ u : C.D.U, ∫ k : C.D.K,
      f.val ⟨A.G.indices A.V (I.targetIndex Q.P y),
        k.val⁻¹ * ((C.e a).val * u.val) * k.val⟩ ∂C.D.dk ∂C.D.du) =
      g.val ⟨I.sourceIndex Q y, a⟩

/-- The distribution measure is the pushforward of the product of the
actual quotient image, radical Haar measure and compact Haar measure. -/
def induced := parabolicMeasure ((Q.P.measure y).onLevi C.e) C.D.du C.D.dk

/-- The analytic input on the Levi consists of test functions nonzero at
individual points, with continuity there. Convergence comes from the series. -/
def radicalMeasure (P : UnipotentSeries A.D B) [Fintype B]
    (hb : UnipotentBoundedStatement.{u}) (hs : UnipotentRadicalSupportStatement.{u,v,w,r,u})
    (hc : ConjugacyMeasureStatement.{u}) (ho : OrbitalMeasureExpansionStatement.{u,u,u})
    (hp : ParabolicConjugacyMeasureStatement.{u})
    (ht : ∀ a : I.Source Q y, ∃ g : I.M.T.space,
      ContinuousAt (fun t : I.Source Q y => g.val ⟨I.sourceIndex Q y,t⟩) a ∧
      g.val ⟨I.sourceIndex Q y,a⟩ ≠ 0)
    (ha : ∀ᵐ u : C.D.U ∂C.D.du, (C.e (Q.P.rep y).heightPoint).val * u.val ∈ I.cells Q y)
    (hn : C.Normalized) : I.RadicalMeasure Q.P y := by
  let D := C.D
  let m := Q.P.measure y
  let ν := m.onLevi C.e
  have hν : IsFiniteMeasureOnCompacts ν := by
    apply m.onLevi_finite C.e hc C.closed
    intro a
    obtain ⟨g,hg,he⟩ := ht a
    exact ⟨_, hg, he, (Q.P.realizes y).integrable g⟩
  have : SecondCountableTopology C.D.M := IsEmbedding.subtypeVal.secondCountableTopology
  have hi := m.onLevi_invariant C.e hc C.closed.continuous.measurable C.lift
  have h := @hp (I.Target Q y) _ _ _ _ _ _ _ _ D.P D.M D.U D.K D.compactM D.compactU
    D.decomp D.continuous D.closed D.compact D.iwasawa D.modM D.modU D.dg D.haarG D.rightG
    D.du D.haarU D.dk D.haarK ν hν hi
  have hf : IsFiniteMeasureOnCompacts C.induced := h.1
  have hσ : SigmaFinite C.induced := inferInstance
  have hinv : ConjugacyInvariant C.induced := h.2.1
  have hcells : ∀ᵐ a ∂C.induced, a ∈ I.cells Q y := by
    refine (h.2.2.2.2 (m.onLevi_nonzero C.e hc C.closed.continuous.measurable)
      _ (m.onLevi_orbit C.e hc C.closed.measurableEmbedding) _
      (I.measurable_cells Q y P hb hs hc) ?_).mpr ha
    intro a g hmem
    exact (I.cells_conj Q y (isConj_iff.mpr ⟨g⁻¹,by rw [inv_inv]⟩)).mp hmem
  refine ⟨C.induced,hσ,hinv,hcells,?_⟩
  intro f g hfg
  have hint := I.integrable_cells Q y P hb hs ho C.induced hinv hcells f
  obtain ⟨g',hg',hval⟩ := hn f
  have he : OrbitalLift.value m g = OrbitalLift.value m g' := by
    rw [(Q.P.realizes y).value_eq, (Q.P.realizes y).value_eq,
      ← I.evaluates f g hfg, ← I.evaluates f g' hg']
  refine he.trans (Eq.trans ?_ (h.2.2.2.1 _ hint).symm)
  exact (m.onLevi_eval C.e hc C.closed.measurableEmbedding
    (fun t => g'.val ⟨I.sourceIndex Q y, t⟩) _ hval).symm

end Parabolic
end LeviInduction
end Langlands.Stabilization.Geometric
