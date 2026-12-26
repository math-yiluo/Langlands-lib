import Langlands.Stabilization.Geometric.LocalOrbitChart
import Langlands.Topology.LocallyConstant.QuotientDescent

/-! # Choosing local heights modulo the centre -/

noncomputable section

open Set MeasureTheory Topology Langlands.Global Langlands.QuotientIntegration
open Langlands.TraceFormula Langlands.TraceFormula.Ordinary
open Langlands.HarmonicAnalysis Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.LocallyConstantQuotient
open scoped Classical Pointwise

set_option autoImplicit false

universe u v w s

namespace Langlands.Stabilization.Geometric

variable {M : Type u} [Group M] [TopologicalSpace M] {B : Type v} [AddCommGroup B]
  (D : HeightChart M B) (Z : Subgroup M)

/-- The set of heights attained by central translates, locally constant as a set. -/
def centralHeightOrbit : LocallyConstant M (Set B) where
  toFun x := range fun z : Z => D.height x + D.linear (Additive.ofMul z.val)
  isLocallyConstant := (D.loc.comp (fun a => D.origin + a)).comp
    (fun b => range fun z : Z => b + D.linear (Additive.ofMul z.val))

theorem mem_centralHeightOrbit (x : M) (b : B) :
    b ∈ centralHeightOrbit D Z x ↔ ∃ z : Z, D.height (z.val * x) = b := by
  simp only [height_mul_left]
  rfl

theorem centralHeightOrbit_eq {x x' : M} (z : Z) (hz : D.height (z.val * x) = D.height x') :
    centralHeightOrbit D Z x = centralHeightOrbit D Z x' := by
  ext b
  change (∃ w : Z, D.height x + D.linear (Additive.ofMul w.val) = b) ↔
    ∃ w : Z, D.height x' + D.linear (Additive.ofMul w.val) = b
  rw [← hz, height_mul_left]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨z⁻¹ * w, ?_⟩
    rw [add_assoc, ← map_add, ← ofMul_mul, ← Subgroup.coe_mul, mul_inv_cancel_left]
    exact hw
  · rintro ⟨w, hw⟩
    exact ⟨z * w, by rwa [Subgroup.coe_mul, ofMul_mul, map_add, ← add_assoc]⟩

private def selectHeight (s : Set B) : B := if h : s.Nonempty then h.choose else 0

/-- Select the same height for equal height orbits. -/
def selectedHeight : LocallyConstant M B where
  toFun x := selectHeight (centralHeightOrbit D Z x)
  isLocallyConstant := (centralHeightOrbit D Z).isLocallyConstant.comp selectHeight

theorem exists_translate_selectedHeight (x : M) :
    ∃ z : Z, D.height (z.val * x) = selectedHeight D Z x := by
  have h : (centralHeightOrbit D Z x).Nonempty := Set.range_nonempty _
  apply (mem_centralHeightOrbit D Z x _).mp
  change selectHeight (centralHeightOrbit D Z x) ∈ _
  rw [selectHeight, dite_eq_left h]
  exact h.choose_spec

variable {Y : Type s} [TopologicalSpace Y] (π : M → Y) (hq : IsQuotientMap π)
  (hπ : ∀ x x', π x = π x' → ∃ z : Z, D.height (z.val * x) = D.height x')

include hπ in
omit [TopologicalSpace Y] in
theorem selectedHeight_factorsThrough : Function.FactorsThrough (selectedHeight D Z) π := by
  intro x x' h
  obtain ⟨z, hz⟩ := hπ x x' h
  exact congrArg selectHeight (centralHeightOrbit_eq D Z z hz)

/-- Height on a quotient class space for which height modulo the centre is well defined. -/
def classHeight : LocallyConstant Y B :=
  Langlands.LocallyConstantQuotient.descend π hq (selectedHeight D Z)
    (selectedHeight_factorsThrough D Z π hπ)

theorem classHeight_apply (x : M) :
    classHeight D Z π hq hπ (π x) = selectedHeight D Z x :=
  descend_apply π hq (selectedHeight D Z) (selectedHeight_factorsThrough D Z π hπ) x

/-- In particular the height descends in this sense to the quotient by `Z`. -/
theorem quotient_height_translate [Z.Normal] (x x' : M)
    (h : (QuotientGroup.mk x : M ⧸ Z) = QuotientGroup.mk x') :
    ∃ z : Z, D.height (z.val * x) = D.height x' :=
  ⟨⟨x' / x, QuotientGroup.eq_iff_div_mem.mp h.symm⟩, congrArg D.height (div_mul_cancel x' x)⟩

variable {ι : Type w} (y : ι → M)

/-- All indices at the selected height, retaining translations by the height kernel. -/
def centralHeightSlice : Set (CentralTranslate Z ι) :=
  {j | D.height (j.z.val * y j.t) = selectedHeight D Z (y j.t)}

theorem centralHeightSlice_covers (i : CentralTranslate Z ι) :
    ∃ (z : Z) (j : CentralTranslate Z ι), j ∈ centralHeightSlice D Z y ∧ z • j = i := by
  obtain ⟨z, hz⟩ := exists_translate_selectedHeight D Z (y i.t)
  refine ⟨i.z * z⁻¹, ⟨z, i.t⟩, hz, ?_⟩
  rw [CentralTranslate.smul_def, inv_mul_cancel_right]

private local instance sliceBorel (a : M) :
    MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id M) a)) := borel _

variable [IsTopologicalGroup M] (haar : HaarFrame.{u})
  (m : ∀ t, OrbitalLift.QuotientMeasure (y t))
  (hint : ∀ t (f : SchwartzBruhat M),
    Integrable (twistedOrbitFunction (MonoidHom.id M) (y t) f) (m t).ν)

theorem centralHeightSlice_ht (j : centralHeightSlice D Z y) :
    (centralOrbitChart D haar y m hint Z).ht j.val = classHeight D Z π hq hπ (π (y j.val.t)) := by
  rw [classHeight_apply]
  exact j.property

variable (hp : Continuous π)
  (hi : ∀ (z : Z) (g x : M), π (z.val * (g * x * g⁻¹)) = π x)

include hp hi in
omit [IsTopologicalGroup M] in
/-- A single compact set of classes controls all translates and all quotient
weights on a fixed compact-modulo-centre test. -/
theorem bounded_weighted_orbitValues (f : M → ℂ) (hf : HasCompactSupportModulo Z f) :
    ∃ K : Set Y, IsCompact K ∧ ∀ (a : M) (z : Z) (μ : OrbitalLift.QuotientMeasure a)
      (w : LeftQuotient (twistedCentralizer (MonoidHom.id M) a) → ℂ),
      (∫ q, w q * twistedOrbitFunction (MonoidHom.id M) a (fun x => f (z.val * x)) q ∂μ.ν) ≠ 0 →
        π a ∈ K := by
  obtain ⟨C, hC, hfc⟩ := hf
  refine ⟨π '' C, hC.image hp, fun a z μ w hn => ?_⟩
  by_contra ho
  apply hn
  apply integral_eq_zero_of_ae
  filter_upwards with q
  suffices h : twistedOrbitFunction (MonoidHom.id M) a (fun x => f (z.val * x)) q = 0 by
    rw [h, mul_zero]; rfl
  refine Quotient.inductionOn q fun g => ?_
  change f (z.val * (g⁻¹ * a * g)) = 0
  by_contra h
  obtain ⟨b, hb, c, hc, he⟩ := hfc (subset_closure (show
    z.val * (g⁻¹ * a * g) ∈ Function.support f from h))
  apply ho
  refine ⟨c, hc, ?_⟩
  have h₁ : π (b * c) = π c := by simpa using hi ⟨b, hb⟩ 1 c
  have h₂ : π (z.val * (g⁻¹ * a * g)) = π a := by simpa only [inv_inv] using hi z g⁻¹ a
  exact h₁.symm.trans ((congrArg π he).trans h₂)

variable [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
  {ζ : Z →* Circle} {S : Set (CentralTranslate Z ι)}

include hp hi in
/-- The compact orbital quotient has bounded class support for any set of indices. -/
theorem bounded_centralCompactTests
    (e : (centralCompactTests (centralOrbitChart D haar y m hint Z) Z ζ S).Q) :
    ∃ K : Set Y, IsCompact K ∧ ∀ j : S,
      (centralCompactTests (centralOrbitChart D haar y m hint Z) Z ζ S).eval j e ≠ 0 →
        π (y j.val.t) ∈ K := by
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ e
  obtain ⟨K, hK, hb⟩ := bounded_weighted_orbitValues Z π hp hi φ.val.val
    (mem_centralCompact.mp φ.property).2
  refine ⟨K, hK, fun j hj => hb (y j.val.t) j.val.z (m j.val.t) (fun _ => 1) ?_⟩
  change (centralOrbitChart D haar y m hint Z).almost.orbital j.val φ.val ≠ 0 at hj
  rw [centralOrbitChart_almost] at hj
  simp only [one_mul]
  exact hj

end Langlands.Stabilization.Geometric
