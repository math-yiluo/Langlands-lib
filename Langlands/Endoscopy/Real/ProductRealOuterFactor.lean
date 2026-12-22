import Langlands.Endoscopy.Real.ProductRealOrthogonalTrace
import Langlands.Endoscopy.Real.OrthogonalParityProof

/-! # The discriminant and the two orientations of elliptic factorization -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Parameter Weil.Archimedean _root_.Matrix CM Cartan
open EvenOrthogonal (dual)

universe u
variable {m n : ℕ} {χ : RealWeil →* ℤˣ} {φ ψ : OrthogonalSection m χ}
  {γ : LRep .archimedean RealWeil n} {s : Shape} {k : s.I → ℕ} {x : RealSum} {D : RealData.{u} s}

theorem IsOrthogonalImage.determinant (h : IsOrthogonalImage φ.toFull γ) :
    GeneralLinearGroup.det.comp γ.val = complexSign χ := by
  have hn := h.degree
  subst n
  obtain ⟨g,hg⟩ := Quotient.exact ((IsOrthogonalImage.toGL φ h.admissible).class_eq h)
  exact (((orthogonalParity m χ).1 γ.val).mpr ⟨φ,g,hg⟩).2

namespace MatchesOrthogonal

open TorusCocycle

theorem sign (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    complexSign χ = realMark (pairSign s) := by
  obtain ⟨_,_,ha⟩ := hx.angularFactors
  obtain ⟨c,hc⟩ := exists_lift hx ha
  have hi := (ha.matches_iff.mp h).congr hc.symm
  have hn := hi.degree
  exact hi.determinant.symm.trans (c.lift_det_even (Nat.even_iff.mpr (by omega)))

theorem sign_j (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    χ RealWeil.j = (-1 : ℤˣ) ^ (m + 1) := by
  have he := congrArg Units.val (DFunLike.congr_fun (h.sign hx) RealWeil.j)
  change ((χ RealWeil.j : ℤ) : ℂ) = ((pairSign s : ℤ) : ℂ) at he
  have hn := h.degree hx
  rw [pairSign, show s.NO / 2 = m + 1 by omega] at he
  exact Units.ext (Int.cast_injective (α := ℂ) he)

theorem exists_iff (hx : Discrete D x k) :
    (∃ φ : OrthogonalSection m χ, MatchesOrthogonal x φ) ↔
      s.NO = 2 * (m + 1) ∧ χ RealWeil.j = (-1 : ℤˣ) ^ (m + 1) := by
  exact ⟨fun ⟨_,h⟩ => ⟨h.degree hx,h.sign_j hx⟩,fun ⟨hn,hj⟩ => hx.exists_matching_section hn hj⟩

set_option maxHeartbeats 500000 in
/-- Above the same trace, either component of the full orthogonal group
is allowed to carry one section to the other. -/
theorem iff_intertwines (h : MatchesOrthogonal x φ) : MatchesOrthogonal x ψ ↔
    ∃ (g : dual m) (a : ℤˣ), φ.Intertwines ψ g a := by
  rw [← (orthogonalParity m χ).2 φ ψ]
  constructor
  · intro hψ
    have ht : weilTrace (n := 2 * (m + 1)) ⟨φ.toGL,h.1⟩ = weilTrace ⟨ψ.toGL,hψ.1⟩ :=
      funext fun w => (h.2 w).trans (hψ.2 w).symm
    exact Quotient.exact (weilTrace_iff.mp ht)
  · rintro ⟨g,hg⟩
    have hψ := ((parameterConjugation .archimedean RealWeil _).1 φ.toGL ψ.toGL g hg).2.2.2.2.mp h.1
    let β : LRep .archimedean RealWeil (2 * (m + 1)) := ⟨φ.toGL,h.1⟩
    let γ : LRep .archimedean RealWeil (2 * (m + 1)) := ⟨ψ.toGL,hψ⟩
    have he : lClassOf β = lClassOf γ := Quotient.sound ⟨g,hg⟩
    exact ⟨hψ,fun w => (congrFun (weilTrace_congr he) w).symm.trans (h.2 w)⟩

end MatchesOrthogonal

namespace Cartan.TorusCocycle

variable {f : EllipticLift m χ} (c : TorusCocycle s) (hn : s.NO = 2 * (m + 1)) (hf : IsEllipticLift f)

/-- An elliptic factorization with both orthogonal components allowed. -/
def OuterFactors (c : TorusCocycle s) (hn : s.NO = 2 * (m + 1)) (hf : IsEllipticLift f)
    (φ : OrthogonalSection m χ) : Prop :=
  ∃ (g : dual m) (a : ℤˣ), φ.Intertwines (c.composed hn hf) g a

theorem outerFactors_iff (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    c.OuterFactors hn hf φ ↔ ∃ e : Index s → ℤ, c.Cohomologous (ofWeights e) ∧ SignedSpectrum x e :=
  h.iff_intertwines.symm.trans (c.composed_matches_iff hn hf hx)

theorem outerFactors_weights_iff (e : Index s → ℤ) (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    (ofWeights e).OuterFactors hn hf φ ↔ SignedSpectrum x e := by
  rw [outerFactors_iff _ hn hf h hx]
  refine ⟨?_,fun he => ⟨_,(cohomologous_iff _ _).mpr rfl,he⟩⟩
  rintro ⟨j,hj,hj'⟩
  rw [cohomologous_ofWeights, character_ofWeights] at hj
  rw [torusBase_injective hj]
  exact hj'

theorem outerFactors_iff_factors (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
    (hfin : Finite φ.dualCentralizer) (hs : φ.Stable) :
    c.OuterFactors hn hf φ ↔ c.Factors hn f φ := by
  obtain ⟨_,_,ha⟩ := hx.angularFactors
  rw [outerFactors_iff _ hn hf h hx]
  exact (c.factors_iff_spectrum hf (ha.matches_iff.mp h) h.1 hfin hs hx ha).symm

end Cartan.TorusCocycle

open Cartan.TorusCocycle

theorem MatchesOrthogonal.uniform (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    ∃ f : EllipticLift m χ, ∃ hf : IsEllipticLift f, Function.Injective f ∧
      (∀ y, (f (ellipticOuter m y)).left = EvenOrthogonal.dualAction m (-1) (f y).left) ∧
      ∀ e : Index s → ℤ, (ofWeights e).OuterFactors (h.degree hx) hf φ ↔ SignedSpectrum x e := by
  obtain ⟨f,hf,hi,ho⟩ := realTorusLift m χ (h.sign_j hx)
  exact ⟨f,hf,hi,ho,fun e => outerFactors_weights_iff _ hf e h hx⟩

end Langlands.Endoscopy.Real.ProductGlobalization
