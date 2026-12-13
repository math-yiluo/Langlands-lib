import Langlands.Representation.RealReductive.Bridge.ClozelComplexTestReductionStatement
import Langlands.Representation.RealReductive.Bridge.ClozelComplexGroupProof
import Langlands.Representation.RealReductive.Bridge.ClozelComplexCoefficientProof
import Langlands.Representation.RealReductive.Bridge.ClozelHarishChandraProof
import Langlands.Representation.RealReductive.Bridge.ClozelTraceScalingProof
import Langlands.Representation.RealReductive.UnitaryEulerPoincareAssociationProof
import Langlands.Representation.RealReductive.TwistedIntertwinerScalarProof

namespace Langlands.RealReductive.Bridge
open Langlands.Shimura Langlands.Shimura.ClozelRealPlace MeasureTheory
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ClozelRealPlace.complexGroup_borelSpace
  ClozelRealPlace.quotientMeasurableSpace ClozelRealPlace.quotient_borelSpace

private theorem scale_test {n : ℕ} {φ : ComplexGroup n → ℂ}
    (h : ClozelRealPlace.IsTestFunction (fun g : ComplexGroup n => (g : MatrixAlgebra n)) φ)
    (a : ℂ) : Continuous φ ∧
      ClozelRealPlace.IsTestFunction (fun g : ComplexGroup n => (g : MatrixAlgebra n)) (fun g => a * φ g) := by
  obtain ⟨hc, F, hF, he⟩ := h
  refine ⟨?_, hc.mul_left (f := fun _ => a), fun X => a * F X, contDiff_const.mul hF, ?_⟩
  · refine Continuous.congr (hF.continuous.comp ?_) (fun x => (he x).symm)
    exact continuous_pi fun i => continuous_pi fun j =>
      ((continuous_apply ()).comp Units.continuous_val).matrix_elem i j
  · intro x
    exact congrArg (a * ·) (he x)

private theorem scale_bifinite {G : Type} [Group G] {K : Subgroup G} {φ : G → ℂ}
    (h : ClozelRealPlace.IsBiFinite K φ) (a : ℂ) :
    ClozelRealPlace.IsBiFinite K (fun g => a * φ g) := by
  unfold ClozelRealPlace.IsBiFinite at h ⊢
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range fun k : K × K =>
    fun x => φ ((k.1 : G) * x * (k.2 : G)))) (Submodule.span_le.mpr ?_)
  rintro _ ⟨k, rfl⟩
  exact Submodule.smul_mem _ a (Submodule.subset_span ⟨k, rfl⟩)

set_option maxHeartbeats 1500000 in
theorem clozelComplexTestReduction : ClozelComplexTestReductionStatement := by
  intro n hfun hval hn p hp _ σ hσ κ hκ W _ _ ξK ξ hW hi hw hd μG hG
  obtain ⟨R, hR, hdag, _, hK, dθ, hdθ⟩ := clozelComplexGroup n p σ hσ
  obtain ⟨F, hF, ξF, hiF, hwF, hdF, θF, hθF, hsqF⟩ :=
    clozelComplexCoefficient n hn p σ hσ κ hκ.antitone
  obtain ⟨_, ⟨ρF, dF, hmodF, _⟩, hresF⟩ := clozelHarishChandra n R σ hK F (.inl hF)
  obtain ⟨θFK, hθFK⟩ := hresF θF hθF
  obtain ⟨φ, hφ, hbi, _, htrace, hne, hel⟩ := hfun σ _ (signatureMatrix_star n p) hσ
    R hR hdag dθ hdθ F hF ρF dF hmodF θF hθF hsqF θFK hθFK μG hG Set.univ Filter.univ_mem
  obtain ⟨ε, hε, _, hassoc⟩ := unitaryEulerPoincareAssociation n p hp σ hσ κ W ξK ξ hW hi hw hd
    F hF ξF hiF hwF hdF θF hθF hsqF
  let a := ε * (-1 : ℂ) ^ (p * (n - p)) * ((2 : ℂ) ^ n)⁻¹
  obtain ⟨hc, htest⟩ := scale_test hφ a
  refine ⟨fun g => a * φ g, htest, scale_bifinite hbi a, ?_, ?_⟩
  · intro P A hA htw
    obtain ⟨I, hI, hsq, hmult⟩ := twistedIntertwinerScalar n σ P ⟨A, hA, htw⟩
    obtain ⟨b, hb⟩ := hmult A htw
    have hb0 : b ≠ 0 := by
      intro h
      exact hA (by rw [hb, h, zero_smul])
    let V : HilbertRepresentation.{0,0} (ComplexGroup n) :=
      { Space := P.Space, action := P.action, continuous_action := P.continuous_action }
    obtain ⟨hadm, ⟨ρ, d, hmod, hlen⟩, hres⟩ := clozelHarishChandra n R σ hK V
      (.inr ⟨P.irreducible, P.unitary⟩)
    obtain ⟨IK, hIK⟩ := hres I hI
    obtain ⟨e, he, ht⟩ := htrace V hadm ρ d hmod (hlen P.irreducible) I hI hsq IK hIK
    obtain ⟨hpos, hzero⟩ := hval σ _ (signatureMatrix_star n p) hσ R hR hdag dθ hdθ κ hκ
      F hF ξF hiF hwF hdF ρF dF hmodF θF hθF hsqF θFK hθFK P V
      (ContinuousLinearEquiv.refl ℂ P.Space) (fun _ _ => rfl) ρ d hmod I hI hsq IK hIK e he
    have hs := clozelTraceScaling P.action μG φ I e a b ht
    rw [← hb] at hs
    constructor
    · intro hwP
      have ha : a ≠ 0 := by
        unfold a
        rcases hε with rfl | rfl <;> norm_num
      refine ⟨_, mul_ne_zero (mul_ne_zero ha hb0) ?_, hs⟩
      rcases hpos hwP with rfl | rfl <;> norm_num
    · intro hwP
      rw [hzero hwP, mul_zero] at hs
      exact hs
  · intro μU hU f hf hs hneU helU
    have h := hassoc μG μU hG hU φ f hc hφ.1 hf hs hne hel hneU helU
    exact ⟨h.1, h.2.1⟩

end Langlands.RealReductive.Bridge
