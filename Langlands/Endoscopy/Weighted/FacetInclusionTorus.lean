import Langlands.Endoscopy.Weighted.FacetApartmentRestriction
import Langlands.Endoscopy.Weighted.FacetLeviInclusion
import Langlands.Endoscopy.Weighted.FacetRadicalProof
import Langlands.Endoscopy.Weighted.FacetInclusionCentralizer

/-! # Lifting torus actions through chart inclusions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.Ngo.Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R R₀ S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {C₀ : Chart R₀ P} {v₀ v : ToralPoint D ℚ}

local notation "K" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F K

namespace Chart

/-- The geometric point of a rational section belongs to the chart torus. -/
def OnTorus (C : Chart R P) (g : rationalPoints C.G) : Prop :=
  ∃ h, geometricSection C.G g = C.point h

private theorem splitBound_line (C : Chart R P) (v : ToralPoint D ℚ) (d : ℚ)
    (a : R) (z : R → K) (hz : ∀ b, b ≠ a → z b = 0) :
    C.splitBound v d (C.expand (0, z)) ↔
      ((rootDepth v d a : ℝ) : WithTop ℝ) ≤ ord (z a) := by
  simp only [splitBound, LinearEquiv.symm_apply_apply]
  refine ⟨fun h => h.2 a, fun h => ⟨by simp, fun b => ?_⟩⟩
  by_cases e : b = a
  · exact e.symm ▸ h
  · simp [hz b e]

/-- A torus element in one full fixer fixes every position in the apartment. -/
theorem OnTorus.fixes {g : rationalPoints C.G} (ht : C.OnTorus g)
    (hg : C.Fixes v g) (w : ToralPoint D ℚ) : C.Fixes w g := by
  classical
  obtain ⟨h, hh⟩ := ht
  refine ⟨hg.1, fun d X => ?_⟩
  change Lie.affineMap C.G (Algebra.ofId F K) (AffineWeil.sectionsCoeffEquiv F C.G g) =
    C.point h at hh
  obtain ⟨⟨H, z⟩, rfl⟩ := C.expand.surjective X
  rw [hh, C.adjoint_point_expand]
  simp only [splitBound, LinearEquiv.symm_apply_apply]
  refine and_congr Iff.rfl (forall_congr' fun a => ?_)
  let d' := rootDepth w d a + v (D.datum.root a)
  have he : rootDepth v d' a = rootDepth w d a := add_sub_cancel_right _ _
  let f : R → K := fun b => if b = a then z a else 0
  have hf (b : R) (hne : b ≠ a) : f b = 0 := ite_eq_right hne
  have hf' (b : R) (hne : b ≠ a) :
      (Lie.characterValue (C.L.weight (D.datum.root b)) h : K) * f b = 0 := by
    rw [hf b hne, mul_zero]
  have e := hg.2 d' (C.expand (0, f))
  rw [hh, C.adjoint_point_expand, splitBound_line C v d' a _ hf',
    splitBound_line C v d' a f hf, he, show f a = z a from ite_eq_left rfl] at e
  exact e

/-- A rational torus element descends through any chart restriction. -/
theorem Restricts.mem_range_of_onTorus {s : R ⊆ R₀} {j : C.G ⟶ C₀.G}
    (hj : C₀.Restricts C s j) {b : rationalPoints C₀.G} (hb : C₀.OnTorus b) :
    b ∈ (rationalPoints.map j).range := by
  obtain ⟨h, hh⟩ := hb
  obtain ⟨a, ha, -⟩ := hj.torus h
  exact mem_range_of_geometricSection hj.closed b (C.point a) (ha.trans hh.symm)

end Chart

namespace Inherited.At.Inclusion

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {t : Transport R k} {t₀ : Transport R₀ k}
  {Y : Inherited t S W v₀ e P} {Y₀ : Inherited t₀ S W v₀ e P}
  {Z : Residual t v} {Z₀ : Residual t₀ v} {U : Y.At Z} {U₀ : Y₀.At Z₀}

/-- The torus in the enclosing full fixer lifts to the smaller full fixer,
with a representative fixing every position, including the base position. -/
theorem exists_lift_of_onTorus (i : U.Inclusion U₀) (b : U₀.compact.K)
    (hb : Y₀.C.OnTorus b.val) :
    ∃ x : U.compact.K, i.map x = b ∧ ∀ w, Y.C.Fixes w x.val := by
  obtain ⟨g, hg⟩ := i.restricts.mem_range_of_onTorus hb
  have hf (w : ToralPoint D ℚ) : Y.C.Fixes w g := by
    apply i.restricts.fixes_of_map
    rw [hg]
    exact hb.fixes ((U₀.full _).mp b.property) w
  exact ⟨⟨g, (U.full _).mpr (hf v)⟩, Subtype.ext hg, hf⟩

/-- An enclosing action fixing all embedded grades that has a torus
representative lifts to the intersection of the smaller grade kernel and base compact.
One lift works simultaneously at every enclosing depth. -/
theorem exists_gradePerm_lift_of_onTorus (i : U.Inclusion U₀) (y : U₀.compact.K)
    (hy : ∀ (d : ℚ) (z : t.grade v d),
      U₀.action d y (i.transport.gradeEmbedding v d z) = i.transport.gradeEmbedding v d z)
    (b : U₀.compact.K) (hb : Y₀.C.OnTorus b.val) (he : U₀.gradePerm b = U₀.gradePerm y) :
    ∃ x : U.compact.K, U.gradePerm x = 1 ∧ Y.C.Fixes v₀ x.val ∧
      U₀.gradePerm (i.map x) = U₀.gradePerm y := by
  obtain ⟨x, hx, hf⟩ := i.exists_lift_of_onTorus b hb
  have hxy := (congrArg U₀.gradePerm hx).trans he
  refine ⟨x, ?_, hf v₀, hxy⟩
  funext d
  apply Equiv.ext
  intro z
  change U.action d x z = z
  apply (i.transport.gradeEmbedding v d).injective
  rw [i.embed_action (subsystemLatticeStatement i.restricts Y₀.f Y.f)]
  have hd : i.action d x = U₀.action d y := congrFun hxy d
  rw [hd, hy]

end Inherited.At.Inclusion

end Langlands.Endoscopy.Weighted.Facet
