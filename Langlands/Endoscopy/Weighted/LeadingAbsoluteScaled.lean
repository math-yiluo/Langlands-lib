import Langlands.Endoscopy.Weighted.LeadingAbsolute
import Langlands.Endoscopy.Weighted.FacetPinning
import Langlands.Endoscopy.Weighted.FacetNormalization
import Langlands.Endoscopy.Weighted.FacetRadicalProof

/-! # The leading absolute statement for charts with scaled word vectors -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "Ω" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F Ω)) G

attribute [local instance] affineBaseChange rootsFinite

namespace Chart

/-- Rescale the root coordinates by units. -/
def scaleRoots (κ : R → Ωˣ) : (ToralPoint D Ω × (R → Ω)) ≃ₗ[Ω] (ToralPoint D Ω × (R → Ω)) :=
  LinearEquiv.prodCongr (LinearEquiv.refl Ω _)
    (LinearEquiv.piCongrRight fun a => LinearEquiv.smulOfUnit (κ a))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
@[simp] theorem scaleRoots_apply (κ : R → Ωˣ) (X : ToralPoint D Ω) (z : R → Ω) :
    scaleRoots κ (X, z) = (X, fun a => (κ a : Ω) * z a) := rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem scaleRoots_symm_apply (κ : R → Ωˣ) (X : ToralPoint D Ω) (z : R → Ω) :
    (scaleRoots κ).symm (X, z) = (X, fun a => ((κ a)⁻¹ : Ωˣ) * z a) := rfl

/-- The pinned data of a chart with root maps `m`, keeping the group, the
pinning, the Levi coordinates and the conjugator. -/
def withMaps (C : Chart R P) (m : KostantRootMaps C.p.toSplitPinning (fun _ => 1)) :
    PinnedData R P where
  G := C.G
  redG := C.redG
  p := C.p
  L := C.L
  g := C.g
  m := m

/-- If the word vectors are multiples `c a` of the chart's root vectors, the
pinned data has an expansion whose root coordinates are those of the chart
multiplied by `c a`. -/
def scaledExpansion (C : Chart R P) (m : KostantRootMaps C.p.toSplitPinning (fun _ => 1))
    (w : Words R) (b : w.base ≃ C.p.base.support) (hb : ∀ j, C.L.index (b j).val = j.val)
    (c : R → Ωˣ) (hv : ∀ a, (C.withMaps m).vector w b a = (c a : Ω) • C.raw a) :
    (C.withMaps m).Expansion w where
  b := b
  index := hb
  nonzero a := by
    rw [hv]
    exact smul_ne_zero (c a).ne_zero (C.nonzero a)
  mem a := by
    rw [hv]
    exact Submodule.smul_mem _ _ (C.mem a)
  expand := (scaleRoots c).trans C.expand
  toral X := by
    obtain ⟨ξ, hξ, he⟩ := C.toral X
    refine ⟨ξ, hξ, ?_⟩
    change C.expand (scaleRoots c (X, 0)) = _
    have h0 : (fun a => ((c a : Ωˣ) : Ω) * (0 : R → Ω) a) = 0 := funext fun a => mul_zero _
    rw [scaleRoots_apply, h0]
    exact he
  roots z := by
    change C.expand (scaleRoots c (0, z)) = _
    rw [scaleRoots_apply, C.roots]
    refine Finset.sum_congr rfl fun a _ => ?_
    change _ = z a • adjoint C.G Ω C.g
      (Lie.kernelBaseChangeLinearEquiv F Ω C.G Ω ((C.withMaps m).vector w b a))
    rw [hv, map_smul, map_smul, smul_smul, mul_comm (z a)]

theorem scaledExpansion_symm (C : Chart R P) {m w b hb c hv}
    (Y : Additive (lieKernel C.G Ω)) :
    (C.scaledExpansion m w b hb c hv).expand.symm Y =
      ((C.expand.symm Y).1, fun a => (((c a)⁻¹ : Ωˣ) : Ω) * (C.expand.symm Y).2 a) := rfl

end Chart

theorem withTop_eq_neg_of_add_eq_zero {x : WithTop ℝ} {q : ℝ}
    (h : x + (q : WithTop ℝ) = 0) : x = ((-q : ℝ) : WithTop ℝ) := by
  induction x using WithTop.recTopCoe with
  | top => simp at h
  | coe y =>
    norm_cast at h
    norm_cast
    linarith

theorem withTop_le_neg_add_iff (u q : ℝ) (x : WithTop ℝ) :
    ((u - q : ℝ) : WithTop ℝ) ≤ ((-q : ℝ) : WithTop ℝ) + x ↔ ((u : ℝ) : WithTop ℝ) ≤ x := by
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe y =>
    norm_cast
    constructor <;> intro h <;> linarith

namespace Chart

/-- If the root factors have valuations given by the linear form `ψ` on the
roots, the split bounds of the expansion at `v + ψ` are those of the chart at
`v`. -/
theorem scaledExpansion_splitBound (C : Chart R P) {m w b hb c hv} (ψ : ToralPoint D ℚ)
    (hψ : ∀ a : R, ord ((c a : Ωˣ) : Ω) = (((ψ (D.datum.root a) : ℚ) : ℝ) : WithTop ℝ))
    (v : ToralPoint D ℚ) (d : ℚ) (Y : Additive (lieKernel C.G Ω)) :
    (C.scaledExpansion m w b hb c hv).chart.splitBound (v + ψ) d Y ↔ C.splitBound v d Y := by
  have hinv (a : R) : ord ((((c a)⁻¹ : Ωˣ)) : Ω) =
      ((-((ψ (D.datum.root a) : ℚ) : ℝ) : ℝ) : WithTop ℝ) := by
    have h1 := congrArg ord (Units.inv_mul (c a))
    rw [AddValuation.map_mul, AddValuation.map_one, hψ a] at h1
    exact withTop_eq_neg_of_add_eq_zero h1
  show ((∀ χ, ((d : ℝ) : WithTop ℝ) ≤
      ord (((C.scaledExpansion m w b hb c hv).expand.symm Y).1 χ)) ∧
      ∀ a : R, ((rootDepth (v + ψ) d a : ℝ) : WithTop ℝ) ≤
        ord (((C.scaledExpansion m w b hb c hv).expand.symm Y).2 a)) ↔ C.splitBound v d Y
  simp only [scaledExpansion_symm, AddValuation.map_mul, hinv]
  unfold Chart.splitBound
  refine and_congr Iff.rfl (forall_congr' fun a => ?_)
  have e1 : ((rootDepth (v + ψ) d a : ℚ) : ℝ) =
      ((rootDepth v d a : ℚ) : ℝ) - ((ψ (D.datum.root a) : ℚ) : ℝ) := by
    simp only [rootDepth, LinearMap.add_apply]
    push_cast
    ring
  rw [e1]
  exact withTop_le_neg_add_iff _ _ _

end Chart

/-- `LeadingAbsoluteStatement` for a chart whose word vectors, for some words
on its own roots, are multiples of its root vectors by factors whose valuations
are given by a linear form on the roots. -/
theorem leadingAbsolute_of_scaled (hLA : LeadingAbsoluteStatement.{i,x,y,r,u}) (C : Chart R P)
    (m : KostantRootMaps C.p.toSplitPinning (fun _ => 1)) (w : Words R)
    (b : w.base ≃ C.p.base.support) (hb : ∀ j, C.L.index (b j).val = j.val) (c : R → Ωˣ)
    (hv : ∀ a, (C.withMaps m).vector w b a = (c a : Ω) • C.raw a) (ψ : ToralPoint D ℚ)
    (hψ : ∀ a, ord ((c a : Ωˣ) : Ω) = (((ψ (D.datum.root a) : ℚ) : ℝ) : WithTop ℝ))
    (hW : IsUnit (Nat.card C.p.toSplitPinning.rootDatum.weylGroup : k))
    {Z₀ X₀ : ToralPoint D B.tameField} {d : ℚ} {Z : ToralPoint D (AlgebraicClosure k)}
    (hp : LeadingPair P.graded R Z₀ X₀ d Z) (v : ToralPoint D ℚ) (g : GeometricLie.Points Ω C.G)
    (hg : C.splitBound v d (adjoint C.G Ω g⁻¹ (C.expand (B.geometricPoint (Z₀ + X₀), 0)))) :
    ∃ h : GeometricLie.Points Ω C.G,
      adjoint C.G Ω h (C.expand (B.geometricPoint Z₀, 0)) = C.expand (B.geometricPoint Z₀, 0) ∧
      h⁻¹ * g ∈ C.splitStabilizer v := by
  let e := C.scaledExpansion m w b hb c hv
  have htor (X : ToralPoint D Ω) : e.chart.expand (X, 0) = C.expand (X, 0) := by
    change C.expand _ = _
    simp
    rfl
  have hsb := C.scaledExpansion_splitBound (hb := hb) (hv := hv) ψ hψ
  obtain ⟨h, h1, h2'⟩ : ∃ h : GeometricLie.Points Ω C.G,
      adjoint C.G Ω h (e.chart.expand (B.geometricPoint Z₀, 0)) =
        e.chart.expand (B.geometricPoint Z₀, 0) ∧
      ∀ d X, e.chart.splitBound (v + ψ) d (adjoint C.G Ω (h⁻¹ * g) X) ↔
        e.chart.splitBound (v + ψ) d X :=
    hLA e.chart w e.fromWords hW hp (v + ψ) g (by
      show e.chart.splitBound (v + ψ) d (adjoint C.G Ω g⁻¹ (e.chart.expand _))
      rw [htor, hsb]
      exact hg)
  refine ⟨h, ?_, ?_⟩
  · rwa [htor] at h1
  · show ∀ d X, C.splitBound v d (adjoint C.G Ω (h⁻¹ * g) X) ↔ C.splitBound v d X
    intro d' X
    rw [← hsb, ← hsb]
    exact h2' d' X

end Langlands.Endoscopy.Weighted.Facet
