import Langlands.Ngo.Endoscopy.Components
import Langlands.GroupScheme.Absolute.BruhatCoveringSteps
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # The outer action on the dual endoscopic group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.GroupScheme SemidirectProduct

variable (D : BasedDatum.{0,0,0})

/-- Conjugation by an element of the extension acts on the complex dual group scheme. -/
def dualConjugation : ExtendedDual D →* Aut (complexDual D) :=
  lift (complexDual D).innerAut (dualPinnedAction D) (by
    intro a
    apply MonoidHom.ext
    intro x
    change (complexDual D).innerAut (dualPointAction D a x) =
      dualPinnedAction D a * (complexDual D).innerAut x * (dualPinnedAction D a)⁻¹
    rw [eq_mul_inv_iff_mul_eq]
    apply Aut.ext
    apply Iso.ext
    exact BruhatCovering.comp_innerIso_comp (dualPinnedAction D a).asIso.hom x)

theorem dualConjugation_hom (z : ExtendedDual D) :
    (dualConjugation D z).asIso.hom =
      (dualPinnedAction D z.right).asIso.hom ≫ ((complexDual D).innerIso z.left).hom := rfl

/-- For the normalizer lifts preserving the positive system, the discrepancy
from the pinned action can be taken in the common torus. -/
def DualConjugationStatement : Prop :=
  ∀ (D : BasedDatum.{0,0,0}) (κ : DualTorus D) (b : (kappaRootDatum D κ).Base),
    IsKappaBase D κ b →
    ∀ (i : complexDual (kappaDatum D κ b) ⟶ complexDual D), IsDualNeutralEmbedding D κ b i →
    ∀ (q : extendedNormalizer D →* ExtendedWeyl D), IsDualWeylQuotient D q →
    ∀ (n : extendedNormalizer D) (p : KappaPi0 D κ b), q n = kappaTheta D κ b p →
      ∃ t : DualTorus (kappaDatum D κ b),
        i ≫ (dualConjugation D n.val).asIso.hom =
          (dualPinnedAction (kappaDatum D κ b) (kappaOH D κ b p)).asIso.hom ≫
          ((complexDual (kappaDatum D κ b)).innerIso (dualSection (kappaDatum D κ b) t)).hom ≫ i

variable {D} {κ : DualTorus D} {b : (kappaRootDatum D κ).Base}
  {i : complexDual (kappaDatum D κ b) ⟶ complexDual D}
  {q : extendedNormalizer D →* ExtendedWeyl D} {π : extendedCentralizer D κ →* KappaPi0 D κ b}

theorem dualConjugation_neutral (x : DualPoints (kappaDatum D κ b)) :
    i ≫ (dualConjugation D (dualNeutralPoints D κ b i x)).asIso.hom =
      ((complexDual (kappaDatum D κ b)).innerIso x).hom ≫ i := by
  change i ≫ (dualConjugation D (inl (x ≫ i.hom.hom))).asIso.hom = _
  rw [dualConjugation, lift_inl]
  exact BruhatCovering.comp_innerIso_comp i x

/-- Conjugation by every element of the extended centralizer induces `oH`
modulo inner automorphisms of the connected centralizer. -/
theorem DualConjugationStatement.outer (h : DualConjugationStatement)
    (hb : IsKappaBase D κ b) (hi : IsDualNeutralEmbedding D κ b i)
    (hq : IsDualWeylQuotient D q) (hπ : IsDualComponentQuotient D κ b i q π)
    (z : extendedCentralizer D κ) :
    ∃ y : DualPoints (kappaDatum D κ b),
      i ≫ (dualConjugation D z.val).asIso.hom =
        (dualPinnedAction (kappaDatum D κ b) (kappaOH D κ b (π z))).asIso.hom ≫
        ((complexDual (kappaDatum D κ b)).innerIso y).hom ≫ i := by
  obtain ⟨n, hn, he⟩ := hq.lift_positive (π z)
  obtain ⟨t, ht⟩ := h D κ b hb i hi q hq n (π z) he
  let u : extendedCentralizer D κ := ⟨n.val, hn⟩
  have hk : z * u⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, show π u = π z from hπ.2 n hn _ he, mul_inv_cancel]
  rw [hπ.1] at hk
  obtain ⟨x, hx⟩ := hk
  change dualNeutralPoints D κ b i x = z.val * n.val⁻¹ at hx
  refine ⟨x * dualSection (kappaDatum D κ b) t, ?_⟩
  have hz := (eq_mul_inv_iff_mul_eq.mp hx).symm
  rw [hz, map_mul, innerIso_mul_hom]
  change i ≫ (dualConjugation D n.val).asIso.hom ≫
    (dualConjugation D (dualNeutralPoints D κ b i x)).asIso.hom = _
  rw [← Category.assoc i, ht]
  simp only [Category.assoc, dualConjugation_neutral]

end Langlands.Ngo
