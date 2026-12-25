import Langlands.Endoscopy.GlobalPacket.Exhaustion.AllowedLevels
import Langlands.Global.AdelicL2CommonLevel

/-! # From restricted Hecke products to admissible tensors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
open Langlands.HarmonicAnalysis Langlands.TraceFormula
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {H : HeckeData F G} {σ : HeckeData.Symmetries F G}

omit [IsAffine G.X.left] in
private theorem centre_one (hx : H.X = ⊥) (z : H.X) : z.val = 1 := by
  exact Subgroup.mem_bot.mp (show z.val ∈ (⊥ : Subgroup (AdelicGroupPoints F G)) from
    (show H.X ≤ ⊥ by rw [hx]) z.property)

private theorem slice_compact (hx : H.X = ⊥) (f : H.symmetric σ)
    {B : Type} [TopologicalSpace B] [T2Space B] (i : B → AdelicGroupPoints F G)
    (p : AdelicGroupPoints F G → B) (hp : Continuous p) (hi : ∀ b, p (i b) = b) :
    HasCompactSupport (fun b => f.val (i b)) := by
  obtain ⟨C, hC, h⟩ := f.property.1.2.1
  refine HasCompactSupport.of_support_subset_isCompact (hC.image hp) ?_
  intro b hb
  obtain ⟨y, hy, z, he⟩ := h (i b) hb
  rw [centre_one hx z, mul_one] at he
  exact ⟨y, hy, he ▸ hi b⟩

private theorem infinite_slice (hx : H.X = ⊥)
    {u : InfiniteAdelicGroupPoints F G → ℂ} (hu : u ∈ H.infiniteTests σ) :
    u ∈ InfinitePlotSmoothFunctions F G ∧ HasCompactSupport u := by
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨f, t, rfl⟩ := h
    exact ⟨f.property.1.1.2.1 t, slice_compact hx f (fun a => pair F G a t)
      (infinite F G) (infinite F G).continuous (fun a => infinite_pair F G a t)⟩
  | zero => exact ⟨Submodule.zero_mem _, .zero⟩
  | add _ _ _ _ h g => exact ⟨Submodule.add_mem _ h.1 g.1, h.2.add g.2⟩
  | smul c _ _ h => exact ⟨Submodule.smul_mem _ c h.1, h.2.comp_left (smul_zero c)⟩

private theorem finite_slice (hx : H.X = ⊥) (p : FinitePlace F)
    {u : PlaceGroupPoints F G (.inr p) → ℂ} (hu : u ∈ H.localTests σ (.inr p)) :
    IsLocallyConstant u ∧ HasCompactSupport u := by
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨f, y, rfl⟩ := h
    constructor
    · obtain ⟨b, hb⟩ := f.property.1.2.2.2
      rw [IsLocallyConstant.iff_eventually_eq]
      intro a
      let j := ofPlace F G (.inr p)
      have hc : Continuous (fun x => finite F G (j (x * a⁻¹))) :=
        (finite F G).continuous.comp ((continuous_ofPlace F G (.inr p)).comp
          (continuous_id.mul continuous_const))
      have hmem : ∀ᶠ x in 𝓝 a, finite F G (j (x * a⁻¹)) ∈ b.level :=
        hc.continuousAt (b.level.isOpen.mem_nhds (by simp))
      filter_upwards [hmem] with x hx'
      have e := hb.2.2.1 _ hx' (j a * y.val)
      rw [ofFinite_finite_of_atPlace_inl (fun w =>
        atPlace_ofPlace_of_ne F G (.inr p) (.inl w) (by simp) _), map_mul, map_inv,
        mul_assoc, inv_mul_cancel_left] at e
      exact e
    · apply slice_compact hx f _ (fun g => atPlace F G (.inr p) (g * y.val⁻¹))
      · exact (atPlace F G (.inr p)).continuous.comp (continuous_id.mul continuous_const)
      · intro a
        rw [mul_inv_cancel_right, atPlace_ofPlace_same]
  | zero => exact ⟨.zero, .zero⟩
  | add _ _ _ _ h g =>
    refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 (fun a => ?_), h.2.add g.2⟩
    filter_upwards [h.1.eventually_eq a, g.1.eventually_eq a] with x hx' hy
    exact congrArg₂ (· + ·) hx' hy
  | smul c _ _ h =>
    refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 (fun a => ?_), h.2.comp_left (smul_zero c)⟩
    filter_upwards [h.1.eventually_eq a] with x hx'
    exact congrArg (c • ·) hx'

open scoped Classical in
private theorem ordinary_outside (hx : H.X = ⊥)
    (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (S : Finset (FinitePlace F)) (x : AdelicGroupPoints F G) :
    H.outsideValue L S x =
      (if ∀ p ∉ S, atPlace F G (.inr p) x ∈ L p then (1 : ℂ) else 0) := by
  classical
  have e : (∃ z, H.OutsideShift L S x z) ↔ ∀ p ∉ S, atPlace F G (.inr p) x ∈ L p := by
    constructor
    · rintro ⟨z, -, -, hz⟩
      simpa only [centre_one hx z, inv_one, mul_one] using hz
    · intro hu
      exact ⟨1, by simpa [HeckeData.OutsideShift] using hu⟩
  unfold HeckeData.outsideValue
  split_ifs with h h' h'
  · have hz : h.choose = 1 := Subtype.ext (centre_one hx h.choose)
    simp [hz]
  · exact (h' (e.mp h)).elim
  · exact (h (e.mpr h')).elim
  · rfl

variable {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]

private theorem restricted_tensor (D : HeckeDiscrete X) (s : HeckeData.Symmetries F X.G)
    (S : Finset (FinitePlace F)) {d : ℕ} (hs : SmoothOfRelativeDimension d X.G.X.hom)
    (g : X.D.symmetric s) (hg : g ∈ X.D.products s X.U.K S) :
    g.val ∈ tensors hs X.U.K S := by
  classical
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F X.G hs
  obtain ⟨u, v, he⟩ := hg
  obtain ⟨hu, hc⟩ := infinite_slice D.central u.property
  have hv := fun p => finite_slice D.central p (v p).property
  refine ⟨D.test ⟨g.val, g.property.1⟩, u.val, fun p => ⟨(v p).val, (hv p).1, (hv p).2⟩,
    (isPlotSmooth_iff_contMDiff F X.G hs _).1 hu, hc, ?_⟩
  rw [he]
  funext x
  simp only [HeckeData.restricted, ordinary_outside D.central, restrictedAdelicTest,
    Set.indicator_apply, Set.mem_ofPred_eq]
  split <;> simp

/-- Combine the bound on the level of the test with the finite set needed for
restricted product expansion. -/
theorem allowedLevels : AllowedLevelsStatement := by
  classical
  intro places slices finitePlaces levels products F _ _ X _ _ D s cover f
  have sep : ∀ p : FinitePlace F, X.D.Separated (.inr p) := by
    intro p
    constructor
    · intro z w
      simp [HeckeData.splice, HeckeData.awayPart, centre_one D.central z, centre_one D.central w]
    · intro x y
      rw [D.ordinary]
      rfl
  obtain ⟨V, hV⟩ := products places slices finitePlaces levels X.D s X.U.K X.levels cover
    (fun z => by rw [centre_one D.central z, map_one, map_one]; exact X.D.X.one_mem) sep f
  obtain ⟨b, hb⟩ := f.property.1.2.2.2
  obtain ⟨W, hW, hw⟩ := (levels X.D X.U.K X.levels).2.1 b V
  refine ⟨W, ?_⟩
  intro S hS d hs
  refine ⟨⟨(hw S hS).2 f.val f.property.1 hb, f.property⟩, ?_⟩
  have hf := hV S (hW.trans hS)
  clear hb hV
  induction hf using Submodule.span_induction with
  | mem g hg => exact Submodule.subset_span (restricted_tensor D s S hs g hg)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h k => exact Submodule.add_mem _ h k
  | smul c _ _ h => exact Submodule.smul_mem _ c h

end Langlands.Endoscopy.GlobalPacket.Exhaustion
