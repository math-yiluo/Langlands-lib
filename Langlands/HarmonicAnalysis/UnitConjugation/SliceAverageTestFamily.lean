import Langlands.HarmonicAnalysis.UnitConjugation.InvariantDistribution
import Langlands.HarmonicAnalysis.Distribution.ClopenCutoff
import Langlands.HarmonicAnalysis.SchwartzBruhatProduct

/-! # Finite test families for conjugation averages on a slice -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function Set _root_.Topology
open Langlands.Whittaker.BruhatCompatibleSupport

universe u v

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A]
  [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace Aˣ]
  (B : Subalgebra F A) (U : Set B)

private theorem exists_compact_slice_lifts
    (hOpen : IsOpenMap (fun p : Aˣ × U => conjugationHomeomorph p.1 p.2.val.val))
    {L : Set A} (hL : IsCompact L) (hLΩ : L ⊆ conjugationSaturation (Subtype.val '' U : Set A)) :
    ∃ C : Set Aˣ, IsCompact C ∧
      ∀ a ∈ L, ∃ g ∈ C, ∃ y ∈ U, conjugationHomeomorph g (y : A) = a := by
  let π := fun p : Aˣ × U => conjugationHomeomorph p.1 p.2.val.val
  choose K hK hKn using fun g : Aˣ => exists_compact_mem_nhds g
  let V (g : Aˣ) := π '' (interior (K g) ×ˢ (univ : Set U))
  have hV (g : Aˣ) : IsOpen (V g) := hOpen _ (isOpen_interior.prod isOpen_univ)
  have hcover : L ⊆ ⋃ g, V g := by
    intro a ha
    obtain ⟨g, _, ⟨y, hy, rfl⟩, rfl⟩ := mem_conjugationSaturation_iff.mp (hLΩ ha)
    exact mem_iUnion.mpr ⟨g, (g, ⟨y, hy⟩), ⟨mem_interior_iff_mem_nhds.mpr (hKn g), trivial⟩, rfl⟩
  obtain ⟨J, hJ⟩ := hL.elim_finite_subcover V hV hcover
  refine ⟨⋃ g ∈ J, K g, J.isCompact_biUnion (fun g _ => hK g), fun a ha => ?_⟩
  obtain ⟨g, hg, ⟨k, y⟩, hk, hky⟩ := mem_iUnion₂.mp (hJ ha)
  exact ⟨k, mem_iUnion₂.mpr ⟨g, hg, interior_subset hk.1⟩, y.val, y.property, hky⟩

variable [T2Space A]

private def conjugationParameterTest {C : Set Aˣ} (hC : IsCompact C) (h : SchwartzBruhat A) :
    SchwartzBruhat (C × A) := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let one : SchwartzBruhat C :=
    ⟨fun _ => 1, IsLocallyConstant.const 1, HasCompactSupport.of_compactSpace _⟩
  let p : C × A → C × A := fun z => (z.1, conjugationHomeomorph z.1.val z.2)
  let q : C × A → C × A := fun z => (z.1, conjugationHomeomorph z.1.val⁻¹ z.2)
  have hc : Continuous (fun z : C × A => (z.1.val : A)) :=
    Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)
  have hcInv : Continuous (fun z : C × A => (z.1.val⁻¹ : Aˣ).val) :=
    Units.continuous_coe_inv.comp (continuous_subtype_val.comp continuous_fst)
  exact SchwartzBruhat.compLeftInverse (SchwartzBruhat.tensor one h) p q
    (continuous_fst.prodMk ((hc.mul continuous_snd).mul hcInv))
    (continuous_fst.prodMk ((hcInv.mul continuous_snd).mul (by simpa only [inv_inv] using hc)))
    (fun z => Prod.ext rfl (by
      change conjugationHomeomorph z.1.val⁻¹ (conjugationHomeomorph z.1.val z.2) = z.2
      rw [← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one]))

omit [LocallyCompactSpace Aˣ] in
private theorem conjugationParameterTest_apply {C : Set Aˣ} (hC : IsCompact C)
    (h : SchwartzBruhat A) (g : C) (y : A) :
    conjugationParameterTest hC h (g, y) = h (conjugationHomeomorph g.val y) := by
  change 1 * h (conjugationHomeomorph g.val y) = _
  rw [one_mul]

variable [IsTopologicalRing B]

/-- Every restriction of a conjugate of one ambient test to the slice, extended by zero,
is a combination of translates by one slice unit of a fixed finite family of slice tests. -/
def SliceAverageTestFamilyStatement
    {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A] [TopologicalSpace A]
    [IsTopologicalRing A] [LocallyCompactSpace Aˣ] (B : Subalgebra F A) (U : Set B) [T2Space A]
    [IsTopologicalRing B] (h : SchwartzBruhat A) : Prop :=
  IsClosed (B : Set A) → IsClopen U →
  IsClosed (conjugationSaturation (Subtype.val '' U : Set A)) →
  IsOpenMap (fun p : Aˣ × U => conjugationHomeomorph p.1 p.2.val.val) →
  (∀ (m : Bˣ) (y : B), y ∈ U → conjugationHomeomorph m y ∈ U) →
  (∀ (g : Aˣ) (y z : B), y ∈ U → z ∈ U →
    conjugationHomeomorph g y.val = z.val → (g : A) ∈ B) →
  ∃ (n : ℕ) (b : Fin n → SchwartzBruhat B),
    ∀ g : Aˣ, ∃ (m : Bˣ) (c : Fin n → ℂ), ∀ y : B,
      U.indicator (fun x : B => h (conjugationHomeomorph g x.val)) y =
        ∑ i, c i * b i (conjugationHomeomorph m y)

theorem exists_sliceAverageTestFamily (h : SchwartzBruhat A) :
    SliceAverageTestFamilyStatement B U h := by
  classical
  intro hB hU hΩ hOpen hInv hTransport
  let L := support (h : A → ℂ) ∩ conjugationSaturation (Subtype.val '' U : Set A)
  have hL : IsCompact L := (Hecke.TestFunction.isCompact_support h).inter_right hΩ
  obtain ⟨C, hC, hLift⟩ := exists_compact_slice_lifts B U hOpen hL inter_subset_right
  obtain ⟨n, a, b, hb⟩ := SchwartzBruhat.exists_tensor_expansion (conjugationParameterTest hC h)
  let t (i : Fin n) := clopenCutoff hU (SchwartzBruhat.restrictClosed hB (b i))
  refine ⟨n, t, fun g => ?_⟩
  by_cases hg : ∃ y ∈ U, h (conjugationHomeomorph g (y : A)) ≠ 0
  · obtain ⟨y, hy, hyn⟩ := hg
    have hgy : conjugationHomeomorph g (y : A) ∈ L :=
      ⟨hyn, mem_conjugationSaturation_iff.mpr ⟨g, y.val, ⟨y, hy, rfl⟩, rfl⟩⟩
    obtain ⟨k, hk, z, hz, he⟩ := hLift _ hgy
    let m₀ := k⁻¹ * g
    have hm : conjugationHomeomorph m₀ y.val = z.val := by
      rw [show m₀ = k⁻¹ * g from rfl, conjugationHomeomorph_mul, ← he,
        ← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one]
    have hmInv : conjugationHomeomorph m₀⁻¹ z.val = y.val := by
      rw [← hm, ← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one]
    let m : Bˣ :=
      { val := ⟨m₀.val, hTransport m₀ y z hy hz hm⟩
        inv := ⟨(m₀⁻¹ : Aˣ).val, hTransport m₀⁻¹ z y hz hy hmInv⟩
        val_inv := Subtype.ext (Units.mul_inv m₀)
        inv_val := Subtype.ext (Units.inv_mul m₀) }
    have hj : Units.map B.val.toMonoidHom m = m₀ := Units.ext rfl
    have hgk : k * Units.map B.val.toMonoidHom m = g := by rw [hj]; simp [m₀]
    refine ⟨m, fun i => a i ⟨k, hk⟩, fun Y => ?_⟩
    have hConj : (conjugationHomeomorph m Y : B).val =
        conjugationHomeomorph (Units.map B.val.toMonoidHom m) Y.val := rfl
    by_cases hY : Y ∈ U
    · have hY' := hInv m Y hY
      rw [indicator_of_mem hY, ← hgk, conjugationHomeomorph_mul, ← hConj,
        ← conjugationParameterTest_apply hC h ⟨k, hk⟩, hb]
      apply Finset.sum_congr rfl
      intro i _
      rw [show t i (conjugationHomeomorph m Y) = b i (conjugationHomeomorph m Y).val by
        rw [show t i = clopenCutoff hU (SchwartzBruhat.restrictClosed hB (b i)) from rfl,
          clopenCutoff_apply_of_mem hU _ hY', SchwartzBruhat.restrictClosed_apply]]
    · have hY' : conjugationHomeomorph m Y ∉ U := by
        intro he'
        apply hY
        have he'' := hInv m⁻¹ _ he'
        rwa [← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one] at he''
      rw [indicator_of_notMem hY]
      change _ = ∑ i, a i ⟨k, hk⟩ * clopenCutoff hU
        (SchwartzBruhat.restrictClosed hB (b i)) (conjugationHomeomorph m Y)
      simp only [clopenCutoff_apply_of_notMem hU _ hY', mul_zero, Finset.sum_const_zero]
  · refine ⟨1, fun _ => 0, fun y => ?_⟩
    simp only [zero_mul, Finset.sum_const_zero]
    by_cases hy : y ∈ U
    · exact (indicator_of_mem hy _).trans (not_not.mp fun hn => hg ⟨y, hy, hn⟩)
    · exact indicator_of_notMem hy _

end Langlands.HarmonicAnalysis.UnitConjugation
