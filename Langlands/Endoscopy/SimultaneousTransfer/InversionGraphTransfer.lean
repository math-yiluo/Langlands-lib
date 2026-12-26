import Langlands.Endoscopy.SimultaneousTransfer.InversionPairing
import Langlands.Endoscopy.SimultaneousTransfer.InversionRationalTransfer

/-! # Transfer from the rational inversion twist to quadratic Weil graphs -/

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer.Inversion
open LocalClassField Weil.Local MeasureTheory HarmonicAnalysis Langlands.GroupScheme
open scoped PointInstances CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 60000

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)
local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
local instance : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier

variable (H : Graph (localWeilGroup F))

/-- Pull the relative factor back to the matched rational points. -/
def rationalBifactor : Bifactor F.Carrier (rationalPoints (torus F.Carrier)) where
  roots x := (bifactor F H).roots (scalar x)
  cycles x y := (bifactor F H).cycles (scalar x) (scalar y)

/-- Normalize the relative factor at the identity of the chosen chart. -/
def rationalFactor (x : rationalPoints (torus F.Carrier)) : ℂˣ :=
  (rationalBifactor F H).relative x 1

theorem rationalFactor_eq (x : rationalPoints (torus F.Carrier)) :
    rationalFactor F H x = normalizedFactor F H (scalar x) := by
  change (bifactor F H).relative (scalar x) (scalar 1) = _
  rw [bifactor_relative, map_one, div_one]

theorem rationalFactor_ratio : (rationalBifactor F H).IsFactor (rationalFactor F H) := by
  intro x y
  rw [rationalFactor_eq, rationalFactor_eq]
  exact isFactor F H (scalar x) (scalar y)

theorem rationalFactor_conj (g x : rationalPoints (torus F.Carrier)) :
    rationalFactor F H ((rationalTwist (twist F.Carrier)).conj g x) = rationalFactor F H x := by
  apply Units.ext
  rw [rationalFactor_eq, rationalFactor_eq, normalizedFactor_val, normalizedFactor_val]
  exact congrArg (weilDatumEquiv F H) ((rational_conjugate_iff _ _).mp
    ⟨g, Subgroup.mem_top _, rfl⟩).symm

theorem finiteGraphs : Finite (Graph (localWeilGroup F)) := by
  let := finiteDatum (F := F.Carrier)
  exact Finite.of_equiv _ (weilDatumEquiv F).symm

theorem nontrivialGraphs : Nontrivial (Graph (localWeilGroup F)) := by
  let := finiteClasses (F := F.Carrier)
  let := classes_nontrivial F.Carrier
  obtain ⟨a, ha⟩ := exists_ne (0 : Classes F.Carrier)
  obtain ⟨χ, hχ⟩ := (AddChar.exists_apply_ne_zero (α := Classes F.Carrier) (a := a)).mpr ha
  refine ⟨(weilDatumEquiv F).symm χ, (weilDatumEquiv F).symm 0, ?_⟩
  intro h
  apply hχ
  rw [(weilDatumEquiv F).symm.injective h]
  rfl

variable [MeasurableSpace F.Carrierˣ] [BorelSpace F.Carrierˣ]
  (dg : Measure F.Carrierˣ) [dg.IsHaarMeasure]

/-- Both sets of indices consist of the Weil subgroups themselves. -/
def graphDiagram : Diagram.{0,0,0} where
  source := rationalTests dg
  Proper := Empty
  levi := fun i => nomatch i
  constant := fun i => nomatch i
  E := Graph (localWeilGroup F)
  Plus := Graph (localWeilGroup F)
  finiteE := finiteGraphs F
  finitePlus := finiteGraphs F
  top := Function.Embedding.refl _
  stable _ := point
  aut _ := ⊥
  Relevant _ := Empty
  pair := fun _ i => nomatch i
  restrict := fun _ i => nomatch i
  Irrelevant _ := Empty
  auxiliary := fun _ i => nomatch i
  auxRestrict := fun _ i => nomatch i

/-- The relative pairing at the base point, determinant and component index
supply the coefficients of the normalized orbital integrals. -/
def graphRows : (graphDiagram F dg).Rows := fun G =>
  { regular := Set.univ
    coeff := fun _ => ∑ᶠ a : Classes F.Carrier, Finsupp.single (rationalRep a)
      (sqrtDiscriminant (twist F.Carrier) 1 * (rationalFactor F G (rationalRep a).val : ℂ) *
        ((rationalSource dg).index (rationalRep a) : ℂ)⁻¹) }

theorem graphRows_eq : graphRows F dg H = rationalRows dg (weilDatumEquiv F H) := by
  unfold graphRows rationalRows
  simp_rw [rationalFactor_eq, normalizedFactor_val]

theorem graph_row (f : SchwartzBruhat (rationalPoints (torus F.Carrier))) :
    (graphRows F dg H).row ⟨(), Set.mem_univ _⟩ f = root F.Carrier * ∑ᶠ a : Classes F.Carrier,
      (rationalFactor F H (rationalRep a).val : ℂ) * (rationalSource dg).fullIntegral
        (rationalRep a) f := by
  have h : ∀ j : (graphRows F dg H).regular,
      (graphRows F dg H).row j f = root F.Carrier * ∑ᶠ a : Classes F.Carrier,
        factor (weilDatumEquiv F H) (rep a) * (rationalSource dg).fullIntegral
          (rationalRep a) f := by
    rw [graphRows_eq]
    exact fun j => rational_row dg (weilDatumEquiv F H) j f
  simp_rw [rationalFactor_eq, normalizedFactor_val, scalar_rep]
  exact h _

private def reindex : (Datum F.Carrier → point.Q) ≃ₗ[ℂ] (Graph (localWeilGroup F) → point.Q) where
  toFun v G := v (weilDatumEquiv F G)
  invFun v χ := v ((weilDatumEquiv F).symm χ)
  left_inv v := by funext χ; simp
  right_inv v := by funext G; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The simultaneous transform with coordinates indexed by the actual graphs. -/
def graphTransform : (graphDiagram F dg).source.Q ≃ₗ[ℂ] (graphDiagram F dg).Elliptic :=
  (rationalTransform dg).trans (reindex F)

theorem graph_transfers :
    (graphDiagram F dg).Transfers (graphRows F dg) (graphTransform F dg).toLinearMap := by
  intro G
  rw [graphRows_eq]
  exact rational_transfers dg (weilDatumEquiv F G)

/-- One test function realizes all the prescribed values at once. -/
theorem graph_prescribe (z : Graph (localWeilGroup F) → ℂ) :
    ∃ f : SchwartzBruhat (rationalPoints (torus F.Carrier)),
      ∀ G : Graph (localWeilGroup F), (graphRows F dg G).row ⟨(), Set.mem_univ _⟩ f = z G := by
  obtain ⟨x, hx⟩ := (graphTransform F dg).surjective (fun G => point.classOf (z G))
  obtain ⟨f, rfl⟩ := (graphDiagram F dg).source.kernel.mkQ_surjective x
  refine ⟨f, fun G => ?_⟩
  exact (graph_transfers F dg G f ⟨(), Set.mem_univ _⟩).symm.trans
    (congrArg (point.eval ()) (congrFun hx G))

theorem graph_unique (S : (graphDiagram F dg).source.Q →ₗ[ℂ] (graphDiagram F dg).Elliptic)
    (h : (graphDiagram F dg).Transfers (graphRows F dg) S) :
    S = (graphTransform F dg).toLinearMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := (graphDiagram F dg).source.kernel.mkQ_surjective x
  funext G
  apply (orbitalQuotient point).2
  rintro ⟨⟩
  let j : (graphRows F dg G).regular := ⟨(), Set.mem_univ _⟩
  exact (h G f j).trans (graph_transfers F dg G f j).symm

theorem graph_transfer : NonarchimedeanStatement (graphDiagram F dg) (graphRows F dg) := by
  refine ⟨(graphTransform F dg).toLinearMap, graph_transfers F dg, graph_unique F dg,
    (graphTransform F dg).injective, ?_, ?_⟩
  · rw [LinearMap.range_eq_top.mpr (graphTransform F dg).surjective]
    symm
    apply top_unique
    intro x _
    refine ⟨⟨x, ?_⟩, rfl⟩
    refine ⟨?_, fun _ i => Empty.elim i, fun _ i => Empty.elim i⟩
    intro i a ha
    change a = 1 at ha
    subst a
    rfl
  · have hc : (graphDiagram F dg).cuspidal = ⊤ := by
      apply top_unique
      intro x _
      rw [Diagram.cuspidal, Submodule.mem_iInf]
      exact fun i => Empty.elim i
    rw [hc, Submodule.map_top, LinearMap.range_eq_top.mpr (graphTransform F dg).surjective]
    symm
    apply top_unique
    intro x _ e _
    constructor
    · constructor <;> exact (Submodule.mem_iInf _).mpr (fun i => Empty.elim i)
    · intro a ha
      change a = 1 at ha
      subst a
      rfl

end Langlands.Endoscopy.SimultaneousTransfer.Inversion
