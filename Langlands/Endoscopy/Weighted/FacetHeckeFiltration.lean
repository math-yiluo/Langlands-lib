import Langlands.Endoscopy.Weighted.FacetHeckeFormula
import Langlands.Endoscopy.Weighted.FacetCellCoveringReduction
import Langlands.Endoscopy.Weighted.FacetFixerTopologyProof

/-! # Geometric representatives of cuts on the common grades -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Filter _root_.Topology
open scoped CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v v' y y' v₀ p : ToralPoint D ℚ}
  [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {g : rationalPoints C.G}

local notation "Ω" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F Ω

namespace Chart.Coordinates

private theorem gap {d : ℚ} {z : WithTop ℝ} (hz : ((d : ℝ) : WithTop ℝ) < z) :
    ∀ᶠ δ in 𝓝 (0 : ℚ), (((d + δ : ℚ) : ℝ) : WithTop ℝ) ≤ z := by
  induction z using WithTop.recTopCoe with
  | top => exact Eventually.of_forall fun _ => le_top
  | coe z =>
    have h : Tendsto (fun δ : ℚ => ((d + δ : ℚ) : ℝ)) (𝓝 0) (𝓝 (d : ℝ)) := by
      simpa using (show Continuous (fun δ : ℚ => ((d + δ : ℚ) : ℝ)) by fun_prop).tendsto 0
    filter_upwards [h.eventually_lt_const (WithTop.coe_lt_coe.mp hz)] with δ hδ
    exact WithTop.coe_le_coe.mpr hδ.le

private theorem split_deeper {d : ℚ} {X : Additive (lieKernel C.G Ω)}
    (h₁ : ∀ χ, ((d : ℝ) : WithTop ℝ) < ord ((C.expand.symm X).1 χ))
    (h₂ : ∀ a : R, ((rootDepth v d a : ℝ) : WithTop ℝ) < ord ((C.expand.symm X).2 a)) :
    ∃ d' : ℚ, d < d' ∧ C.splitBound v d' X := by
  let b := Module.finBasis ℤ D.X
  have h : ∀ᶠ δ in 𝓝 (0 : ℚ), C.splitBound v (d + δ) X := by
    filter_upwards [eventually_all.mpr fun j => gap (h₁ (b j)),
      eventually_all.mpr fun a => gap (h₂ a)] with δ ht hr
    refine ⟨FixerTopology.le_ord_of_basis b _ _ ht, fun a => ?_⟩
    rw [show rootDepth v (d + δ) a = rootDepth v d a + δ by unfold rootDepth; ring]
    exact hr a
  have hp : ∀ᶠ δ in 𝓝[>] (0 : ℚ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hd⟩ := (hp.and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_, lt_add_of_pos_right d hδ, hd⟩

private theorem lt_ord_of_difference {d s d' : ℚ} {x z : Ω}
    (hs : d < s) (hd : d < d') (hz : ((s : ℝ) : WithTop ℝ) ≤ ord z)
    (hx : ((d' : ℝ) : WithTop ℝ) ≤ ord (x - z)) : ((d : ℝ) : WithTop ℝ) < ord x := by
  have h := (lt_min ((WithTop.coe_lt_coe.mpr (Rat.cast_lt.mpr hd)).trans_le hx)
    ((WithTop.coe_lt_coe.mpr (Rat.cast_lt.mpr hs)).trans_le hz)).trans_le
      (AddValuation.map_add ord (x - z) z)
  rwa [sub_add_cancel] at h

private theorem strict_iff {d : ℚ} (z : P.graded.piece d) :
    P.graded.reduce d z = 0 ↔ ((d : ℝ) : WithTop ℝ) < ord z.val.val := by
  rw [P.graded.ker_reduce, ← P.val_eq]
  exact (ratToRealTop_lt_iff (a := (d : WithTop ℚ)) (b := P.graded.val z.val)).symm

private theorem split_representative_iff {d s : ℚ} {X : Additive (lieKernel C.G Ω)}
    (hX : C.splitBound v d X) :
    ((d < s → ∀ χ, ((d : ℝ) : WithTop ℝ) < ord ((C.expand.symm X).1 χ)) ∧
      ∀ a : R, rootDepth v d a < rootDepth y s a →
        ((rootDepth v d a : ℝ) : WithTop ℝ) < ord ((C.expand.symm X).2 a)) ↔
    ∃ Y, C.splitBound y s Y ∧ ∃ d' : ℚ, d < d' ∧ C.splitBound v d' (X - Y) := by
  constructor
  · rintro ⟨ht, hr⟩
    let T := if d < s then 0 else (C.expand.symm X).1
    let Z := fun a : R => if rootDepth v d a < rootDepth y s a then 0 else (C.expand.symm X).2 a
    refine ⟨C.expand (T, Z), ?_, split_deeper ?_ ?_⟩
    · simp only [splitBound, LinearEquiv.symm_apply_apply]
      constructor
      · intro χ
        by_cases h : d < s
        · simp [T, h]
        · simpa only [T, ite_eq_right h] using
            (WithTop.coe_le_coe.mpr (Rat.cast_le.mpr (le_of_not_gt h))).trans (hX.1 χ)
      · intro a
        by_cases h : rootDepth v d a < rootDepth y s a
        · simp [Z, h]
        · simpa only [Z, ite_eq_right h] using
            (WithTop.coe_le_coe.mpr (Rat.cast_le.mpr (le_of_not_gt h))).trans (hX.2 a)
    · intro χ
      by_cases h : d < s
      · simpa [T, h] using ht h χ
      · simp [T, h]
    · intro a
      by_cases h : rootDepth v d a < rootDepth y s a
      · simpa [Z, h] using hr a h
      · simp [Z, h]
  · rintro ⟨Y, hy, d', hd', hd⟩
    simp only [splitBound, map_sub, Prod.fst_sub, Prod.snd_sub, LinearMap.sub_apply,
      Pi.sub_apply] at hd
    exact ⟨fun h χ => lt_ord_of_difference h hd' (hy.1 χ) (hd.1 χ),
      fun a h => lt_ord_of_difference h (by unfold rootDepth; linarith) (hy.2 a) (hd.2 a)⟩

/-- A cut is the image of the second split bound modulo vectors of strictly greater
first depth. The representative for the second bound may be geometric. -/
theorem mem_filtration_iff {f : C.Coordinates} {d s : ℚ} {X : f.lattice v d}
    {z : t.grade v d} (hz : f.leading v d X = z.val) :
    z.val ∈ t.filtration v y d s ↔ ∃ Y, C.splitBound y s Y ∧
      ∃ d' : ℚ, d < d' ∧ C.splitBound v d' ((GeometricLie.extend Ω C.G X.val).val - Y) := by
  rw [← split_representative_iff ((f.splitBound_iff v d X.val).mpr X.property), ← f.spec,
    LinearEquiv.symm_apply_apply]
  have ht (χ : D.X) : z.val.1 χ = 0 ↔
      ((d : ℝ) : WithTop ℝ) < ord (B.geometricPoint (f.coords X.val).1 χ) := by
    rw [← hz]
    exact strict_iff (P := P) (f.toralPiece v d X χ)
  have hr (a : R) : z.val.2 a = 0 ↔
      ((rootDepth v d a : ℝ) : WithTop ℝ) < ord ((f.coords X.val).2 a).val := by
    rw [← hz]
    exact strict_iff (P := P) (d := rootDepth v d a) ⟨(f.coords X.val).2 a, X.property.2 a⟩
  have hcut (a : R) : rootDepth v d a < rootDepth y s a ↔
      d + (y - v) (D.datum.root a) < s := by
    rw [rootDepth, rootDepth, LinearMap.sub_apply]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨-, h, h'⟩
    refine ⟨fun hs χ => (ht χ).mp (DFunLike.congr_fun (h hs) χ), fun a ha => (hr a).mp ?_⟩
    by_contra hn
    exact ((hcut a).mp ha).not_ge (h' a hn)
  · rintro ⟨h, h'⟩
    exact ⟨z.property, fun hs => LinearMap.ext fun χ => (ht χ).mpr (h hs χ),
      fun a ha => le_of_not_gt fun hlt => ha ((hr a).mpr (h' a ((hcut a).mpr hlt)))⟩

variable {f : C.Coordinates} {τ : ∀ d, t.grade v d ≃+ t.grade v' d}

/-- A graded translation transports a cut when it carries the second family of
geometric bounds as well. -/
theorem GradedTranslation.filtration_iff (hm : f.GradedTranslation v v' g τ)
    (hr : ∀ d, (f.leading v d).range = t.grade v d) (hy : C.CarriesBounds y y' g)
    (d s : ℚ) (z : t.grade v d) :
    z.val ∈ t.filtration v y d s ↔ (τ d z).val ∈ t.filtration v' y' d s := by
  obtain ⟨X, hX⟩ := (hr d).ge z.property
  rw [mem_filtration_iff (X := X) hX, mem_filtration_iff (hm.leading d X z hX)]
  simp only [extend_smul]
  have honto : Function.Surjective (C.geometricAdjoint g) := by
    refine fun Y => ⟨C.geometricAdjoint g⁻¹ Y, ?_⟩
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  conv_rhs => rw [honto.exists]
  apply exists_congr
  intro Y
  rw [← map_sub]
  exact and_congr (hy s Y).symm (exists_congr fun d' =>
    and_congr_right fun _ => (hm.bounds d' _).symm)

/-- A lift inducing the prescribed grade maps transports every cut by its motion. -/
theorem GradedTranslation.sends (hm : f.GradedTranslation v v' g τ)
    (hr : ∀ d, (f.leading v d).range = t.grade v d) {n : Equiv.Perm (ToralPoint D ℚ)}
    (hn : C.Lifts t n g) : t.Sends n (fun d z => τ d z) :=
  fun y hy => hm.filtration_iff hr (hn y hy).bounds

end Chart.Coordinates

/-- The reduction of a fixer element fixing the alcove pointwise belongs to the
simultaneous stabilizer on all grades. -/
theorem Inherited.At.red_mem_borel {I S : Set D.I} {V : Type w} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {Y : Inherited t S W v₀ e P} {Z : Residual t v} (U : Y.At Z) (g : U.compact.K)
    (hg : g.val ∈ Y.C.alcoveFixer t p) : U.compact.red g ∈ t.borel Z p := by
  intro y hy hp
  have h : Y.C.Fixes y g.val := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hg y) ⟨hy, hp⟩
  exact (U.gradedTranslation g).filtration_iff U.compact.range_eq h.2

end Langlands.Endoscopy.Weighted.Facet
