import Langlands.Endoscopy.CoTempered.ComponentAmbientRatio
import Langlands.Representation.Aubert.General.RationalGeometricCorrectionFactorization
import Langlands.Representation.Aubert.General.RationalLeviRegularity

/-! # The relative modulus depends only on the refined parabolic -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.Support
open Langlands.Aubert.Twisted Langlands.Aubert.General Induction Geometric
universe g i l

section Positive
variable {A : Type g} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    {χ ψ : A →* ℂˣ}

theorem IsPositiveSmooth.mul (h : IsPositiveSmooth χ) (k : IsPositiveSmooth ψ) :
    IsPositiveSmooth (χ * ψ) := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := k
  refine ⟨a * b, Subgroup.isOpen_mono (H₁ := a.ker ⊓ b.ker) ?_ (ha.inter hb), ?_⟩
  · intro x hx
    change a x * b x = 1
    rw [show a x = 1 from hx.1, show b x = 1 from hx.2, one_mul]
  · ext x
    simp only [MonoidHom.mul_apply, Units.val_mul, Jacquet.complexCharacter_apply,
      NNReal.coe_mul, Complex.ofReal_mul]

theorem IsPositiveSmooth.div (h : IsPositiveSmooth χ) (k : IsPositiveSmooth ψ) :
    IsPositiveSmooth (χ / ψ) := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := k
  refine ⟨a / b, Subgroup.isOpen_mono (H₁ := a.ker ⊓ b.ker) ?_ (ha.inter hb), ?_⟩
  · intro x hx
    change a x / b x = 1
    rw [show a x = 1 from hx.1, show b x = 1 from hx.2, div_one]
  · ext x
    simp only [MonoidHom.div_apply, Units.val_div_eq_div_val, Jacquet.complexCharacter_apply,
      NNReal.coe_div, Complex.ofReal_div]
end Positive

section Relative
variable {A : Type g} [Group A] [TopologicalSpace A]
    [LocallyCompactSpace A] {R F M : Subgroup A} (hR : IsClosed (R : Set A))
    (hF : IsClosed (F : Set A)) (hMR : M ≤ R) (hMF : M ≤ F)

/-- The modulus of conjugation on the refinement divided by that on the
stabilizer inside the refinement, evaluated on a common subgroup. -/
def relativeCharacter [IsTopologicalGroup A] : M →* ℂˣ :=
  Jacquet.complexCharacter (HaarModulus.closedRestrictCharacter R hR M
    (hMR.trans Subgroup.le_normalizer)) /
  Jacquet.complexCharacter (HaarModulus.closedRestrictCharacter (R ⊓ F) (hR.inter hF) M
    ((le_inf hMR hMF).trans Subgroup.le_normalizer))

theorem relativeCharacter_positive [NonarchimedeanGroup A] :
    IsPositiveSmooth (relativeCharacter hR hF hMR hMF) :=
  IsPositiveSmooth.div ⟨_, HaarModulus.isOpen_ker_closedRestrictCharacter _ _ _ _, rfl⟩
    ⟨_, HaarModulus.isOpen_ker_closedRestrictCharacter _ _ _ _, rfl⟩

variable [IsTopologicalGroup A] [SecondCountableTopology A] {L U : Subgroup A}
    (d : IsSemidirectDecomposition R L U) (hp : Continuous d.projection)
    (hL : IsClosed (L : Set A)) (hU : IsClosed (U : Set A)) (hLF : L ≤ F)

private theorem complex_product (x : A) (hr : x ∈ Subgroup.normalizer (R : Set A))
    (hl : x ∈ Subgroup.normalizer (L : Set A)) (hu : x ∈ Subgroup.normalizer (U : Set A))
    (dec : IsSemidirectDecomposition R L U) (hc : Continuous dec.projection) :
    Jacquet.complexCharacter (HaarModulus.closedNormalizerCharacter R hR) ⟨x, hr⟩ =
      Jacquet.complexCharacter (HaarModulus.closedNormalizerCharacter L hL) ⟨x, hl⟩ *
      Jacquet.complexCharacter (HaarModulus.closedNormalizerCharacter U hU) ⟨x, hu⟩ := by
  apply Units.ext
  rw [Jacquet.complexCharacter_apply, dec.closedNormalizerCharacter_eq_mul hc hR hL hU x hr hl hu]
  simp only [Units.val_mul, Jacquet.complexCharacter_apply, NNReal.coe_mul, Complex.ofReal_mul]

include hp hL hLF in
theorem relativeCharacter_radical (hML : M ≤ L) (m : M) :
    relativeCharacter hR hF hMR hMF m =
      Jacquet.complexCharacter (HaarModulus.closedNormalizerCharacter U hU)
        ⟨m.val, d.levi_le_normalizer (hML m.property)⟩ /
      Jacquet.complexCharacter (HaarModulus.closedNormalizerCharacter (U ⊓ F) (hU.inter hF))
        ⟨m.val, splitStagesAmbient_normalizes d F ⟨hML m.property, hMF m.property⟩⟩ := by
  have hf : ∀ r : R, r.val ∈ F → (d.projection r).val ∈ F :=
    fun r _ => hLF (d.projection r).property
  have de : ∃ e : IsSemidirectDecomposition (R ⊓ F) L (U ⊓ F), Continuous e.projection := by
    have hh : ∃ e : IsSemidirectDecomposition (R ⊓ F) (L ⊓ F) (U ⊓ F), Continuous e.projection :=
      ⟨d.interOfProjection F hf, d.continuous_interOfProjection_projection F hf hp⟩
    rwa [inf_eq_left.mpr hLF] at hh
  obtain ⟨e, he⟩ := de
  have hl := Subgroup.le_normalizer (hML m.property)
  have a := complex_product hR hL hU m.val (Subgroup.le_normalizer (hMR m.property)) hl
    (d.levi_le_normalizer (hML m.property)) d hp
  have b := complex_product (hR.inter hF) hL (hU.inter hF) m.val
    (Subgroup.le_normalizer ((le_inf hMR hMF) m.property)) hl
    (e.levi_le_normalizer (hML m.property)) e he
  exact (congrArg₂ (· / ·) a b).trans (mul_div_mul_left_eq_div _ _ _)
end Relative

namespace CellData
open StableCell
variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [LocallyCompactSpace H] [NonarchimedeanGroup H] [T2Space H] [SecondCountableTopology H]
    {ι : Type i} [LinearOrder ι] {D : IndexTwo H} {C : IndexTwo.TerminalData D ι}
    {s : Finset ι} {Q : Subgroup H} {L : Type l} [Group L] {X : CellData H L}
    (h : Refines C s Q X) (c : StableCell C s Q X.w) {M : Subgroup H}

/-- Replacing the target radical by the whole refinement leaves the
relative Haar factor unchanged on the common Levi. -/
theorem Refines.ratio_eq_relative (hR : IsClosed (X.R : Set H))
    (hMR : M ≤ X.R) (hMF : M ≤ conjugateSource Q X.w) (hM : M ≤ C.M s) (m : M) :
    c.ratio h.le h.mem (Subgroup.inclusion hMR m) =
      relativeCharacter hR c.closed_conjugateSource hMR hMF m := by
  have hL : C.M s ⊓ X.R ≤ conjugateSource Q X.w := by
    intro x hx
    have hh : (⟨x, hx.1⟩ : C.M s) ∈ X.R.subgroupOf (C.M s) := hx.2
    rw [h.levi] at hh
    exact hh
  have hc := (C.dec s).isClosed_levi_of_continuous_projection c.hcP c.hc
  exact (c.ratio_eq_ambient h.le h.mem (Subgroup.inclusion hMR m)
    (hM m.property) (hMF m.property)).trans
      (relativeCharacter_radical hR c.closed_conjugateSource hMR hMF
        ((C.dec s).restrict h.le h.radical)
        ((C.dec s).continuous_restrict_projection h.le h.radical c.hc)
        (hc.inter hR) (C.closed s) hL (le_inf hM hMR) m).symm
end CellData
end Langlands.Endoscopy.CoTempered.ComponentEuler.Support
