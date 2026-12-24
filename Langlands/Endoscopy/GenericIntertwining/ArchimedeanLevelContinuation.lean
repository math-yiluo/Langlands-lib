import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLevelAction

/-! # Continuation of the action on Levi sections -/

noncomputable section
set_option autoImplicit false

open Set _root_.MeasureTheory
open scoped Manifold

namespace Langlands.Analysis.Meromorphic

/-- Adjoin a free outer parameter to a scalar meromorphic function. -/
theorem IsMeromorphicOn.pullback_fst {E : Type*} (B : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup B] [NormedSpace ℂ B]
    {f : E → ℂ} {D : Set E} (hf : IsMeromorphicOn 𝓘(ℂ, E) f D) :
    IsMeromorphicOn 𝓘(ℂ, E × B) (f ∘ (Prod.fst : E × B → E)) (Prod.fst ⁻¹' D) := by
  have hd : Differentiable ℂ (Prod.fst : E × B → E) := differentiable_fst
  have pull {g : E → ℂ} {W : Set E} (hg : IsHolomorphicOn 𝓘(ℂ, E) g W) :
      IsHolomorphicOn 𝓘(ℂ, E × B) (g ∘ (Prod.fst : E × B → E)) (Prod.fst ⁻¹' W) :=
    isHolomorphicOn_iff_differentiableOn_scalar.mpr
      ((isHolomorphicOn_iff_differentiableOn_scalar.mp hg).comp hd.differentiableOn
        (mapsTo_preimage _ _))
  refine ⟨hf.1.preimage continuous_fst, hf.2.1.preimage isOpenMap_fst, pull hf.2.2.1, fun t => ?_⟩
  obtain ⟨W, ho, hc, ht, g, a, hg, ⟨y, hy, hn⟩, ha, he⟩ := hf.2.2.2 t.1
  refine ⟨Prod.fst ⁻¹' W, ho.preimage continuous_fst, ?_, ht, g ∘ Prod.fst, a ∘ Prod.fst,
    (hg.differentiableOn.comp hd.differentiableOn (mapsTo_preimage _ _)).mdifferentiableOn,
    ⟨(y, 0), hy, hn⟩, pull ha, fun z hz => he z.1 hz⟩
  rw [show (Prod.fst : E × B → E) ⁻¹' W = W ×ˢ univ by ext; simp]
  exact hc.prod isConnected_univ

end Langlands.Analysis.Meromorphic

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.RealReductive Langlands.Archimedean Langlands.Analysis.Meromorphic

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

/-- Admissibility allows an algebraic linear test on a compact-finite orbit. -/
theorem MeromorphicFamily.mero_linear {P Q : ParabolicPair R} {w : WeylLift P Q}
    {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {x : P.ComplexDual}
    (A : w.MeromorphicFamily σ x)
    (ha : Langlands.Archimedean.IsAdmissible (w.act σ).action Q.zeroLevi.maximalCompact)
    {F : P.normalizedInductionSmooth σ x} (hF : F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact)
    (L : Module.Dual ℂ (Q.normalizedInductionSmooth (w.act σ) (w.parameter x))) :
    IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) (fun t => L (inPicture x (w.parameter x) (A.op t) F))
      A.regular := by
  refine inPicture_pairing x (w.parameter x) A.op ha hF (fun _ => L)
    (fun f => IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) f A.regular)
    (fun _ _ h => IsMeromorphicOn.sum Finset.univ A.isOpen A.dense (fun j _ => h j))
    (fun _ _ hf hg => ?_) (A.mero F hF) ?_
  · simpa only [inter_self] using hf.mul hg
  · intro B _
    exact (isMeromorphicOn_const (L B)).restrict_domain A.isOpen A.dense (subset_univ _)

variable {P : ParabolicPair R} {Q S : ParabolicPair P.zeroLevi} {w : WeylLift Q S}
  {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup} {x : Q.ComplexDual} {y : P.ComplexDual}

def refinementExponents (P : ParabolicPair R) (Q : ParabolicPair P.zeroLevi) :
    (Q.ComplexDual × P.ComplexDual) ≃L[ℂ] (P.refinement Q).ComplexDual := by
  let : FiniteDimensional ℂ (P.refinement Q).ComplexDual :=
    (ParabolicPair.ComplexDual.coordinates (P.refinement Q)).symm.finiteDimensional
  let : FiniteDimensional ℂ (Q.ComplexDual × P.ComplexDual) :=
    (P.refinementParameterEquiv Q).symm.finiteDimensional
  exact (P.refinementParameterEquiv Q).toContinuousLinearEquiv

/-- The compact-picture compatibility of the inner and ambient families on the
common regular set, in the two independent split parameters. -/
def OnLevels (A : w.MeromorphicFamily σ x)
    (N : w.ambient.MeromorphicFamily (P.refinementCoefficient Q σ)
      (P.parabolicRefinementParameter Q x y)) : Prop :=
  ∀ (t : Q.ComplexDual × P.ComplexDual), t.1 ∈ A.regular →
    P.parabolicRefinementParameter Q t.1 t.2 ∈ N.regular →
    ∀ F ∈ kFiniteVectors (Ind (P.refinement Q) (P.refinementCoefficient Q σ)
      (P.parabolicRefinementParameter Q x y)) R.maximalCompact, ∀ k : R.maximalCompact,
    ParabolicPair.levelSection (w.act σ) (w.parameter x) y k (w.targetSection σ x y
      (inPicture (P.parabolicRefinementParameter Q x y)
        (w.ambient.parameter (P.parabolicRefinementParameter Q x y))
        (N.op (P.parabolicRefinementParameter Q t.1 t.2)) F)) =
    inPicture x (w.parameter x) (A.op t.1) (ParabolicPair.levelSection σ x y k F)

namespace OnLevels

variable {A J : w.MeromorphicFamily σ x}
  {N T : w.ambient.MeromorphicFamily (P.refinementCoefficient Q σ)
    (P.parabolicRefinementParameter Q x y)}
  (ha : Langlands.Archimedean.IsAdmissible (w.ambient.act (P.refinementCoefficient Q σ)).action
    (P.refinement S).zeroLevi.maximalCompact)
  {W : Set (Q.ComplexDual × P.ComplexDual)}

include ha in
theorem of_open (ho : IsOpen W) (hne : W.Nonempty)
    (h : ∀ t ∈ W, t.1 ∈ A.regular → P.parabolicRefinementParameter Q t.1 t.2 ∈ N.regular →
      ∀ F ∈ kFiniteVectors (Ind (P.refinement Q) (P.refinementCoefficient Q σ)
        (P.parabolicRefinementParameter Q x y)) R.maximalCompact, ∀ k : R.maximalCompact,
      ParabolicPair.levelSection (w.act σ) (w.parameter x) y k (w.targetSection σ x y
        (inPicture (P.parabolicRefinementParameter Q x y)
          (w.ambient.parameter (P.parabolicRefinementParameter Q x y))
          (N.op (P.parabolicRefinementParameter Q t.1 t.2)) F)) =
      inPicture x (w.parameter x) (A.op t.1) (ParabolicPair.levelSection σ x y k F)) :
    OnLevels A N := by
  intro t ht hu F hF k
  apply embed_injective (w.act σ) (w.parameter x)
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  let e := refinementExponents P Q
  let M := (S.normalizedInductionEmbed (w.act σ) (w.parameter x)).comp
    ((ParabolicPair.levelSection (w.act σ) (w.parameter x) y (k : G)).comp
      (w.targetSection σ x y))
  have h₁ := (N.mero_linear ha hF (L.toLinearMap.comp M)).pullback_equiv e
  have h₂ := (A.mero _ (level_kFinite hF k) L).pullback_fst P.ComplexDual
  refine h₁.eqOn_of_eqOn_open h₂ ho hne ?_ (x := t) ⟨hu, ht⟩
  rintro s ⟨hs, hsN, hsA⟩
  exact congrArg (fun H => L (S.normalizedInductionEmbed (w.act σ) (w.parameter x) H))
    (h s hs hsA hsN F hF k)

include ha in
theorem of_integrals [MeasurableSpace w.domain] [MeasurableSpace w.ambient.domain]
    {μ : Measure w.domain} {ξ : Measure w.ambient.domain}
    (hm : MeasurePreserving w.quotientEquiv μ ξ) (hJ : J.FromIntegral μ) (hT : T.FromIntegral ξ)
    (ho : IsOpen W) (hne : W.Nonempty)
    (hw : ∀ t ∈ W, t.1 ∈ interior {z | Integrable (w.weight z) μ} ∧
      P.parabolicRefinementParameter Q t.1 t.2 ∈ interior {z | Integrable (w.ambient.weight z) ξ}) :
    OnLevels J T := by
  refine of_open ha ho hne ?_
  intro t ht hu hv F _ k
  exact level_inPicture hm (hJ _ hu (hw t ht).1) (hT _ hv (hw t ht).2) k F

include ha in
theorem normalize (h : OnLevels J T) {c : Q.ComplexDual → ℂ}
    {d : (P.refinement Q).ComplexDual → ℂ} {D : Set Q.ComplexDual}
    {E : Set (P.refinement Q).ComplexDual}
    {hc : IsMeromorphicOn 𝓘(ℂ, Q.ComplexDual) c D}
    {hd : IsMeromorphicOn 𝓘(ℂ, (P.refinement Q).ComplexDual) d E}
    (hA : A.Agrees (J.scale hc)) (hN : N.Agrees (T.scale hd))
    (ho : IsOpen W) (hne : W.Nonempty)
    (he : ∀ t ∈ W, d (P.parabolicRefinementParameter Q t.1 t.2) = c t.1) :
    OnLevels A N := by
  let e := refinementExponents P Q
  have h₁ := (J.scale hc).isOpen.preimage (continuous_fst (Y := P.ComplexDual))
  have h₂ := (T.scale hd).isOpen.preimage e.continuous
  have h₃ := ((J.scale hc).dense.preimage (isOpenMap_fst (Y := P.ComplexDual))).inter_of_isOpen_right
    ((T.scale hd).dense.preimage e.toHomeomorph.isOpenMap) h₂
  apply of_open ha (ho.inter (h₁.inter h₂)) (h₃.inter_open_nonempty W ho hne)
  rintro t ⟨ht, htJ, htT⟩ hta htn F hF k
  rw [hN _ ⟨htn, htT⟩ F hF, hA _ ⟨hta, htJ⟩ _ (level_kFinite hF k)]
  simp only [MeromorphicFamily.scale, inPicture_smul, map_smul, he t ht]
  exact congrArg (c t.1 • ·) (h t htJ.2 htT.2 F hF k)

/-- At the base exponents the continued relation holds on all translates. -/
theorem specialize (h : OnLevels A N) (hx : x ∈ A.regular)
    (hy : P.parabolicRefinementParameter Q x y ∈ N.regular)
    {F : refinedSource σ x y} (hF : F ∈ kFiniteVectors (Ind (P.refinement Q)
      (P.refinementCoefficient Q σ) (P.parabolicRefinementParameter Q x y)) R.maximalCompact) :
    LevelAction (A.op x) F (w.targetSection σ x y
      (N.op (P.parabolicRefinementParameter Q x y) F)) := by
  apply LevelAction.of_compact
  intro k
  have he := h (x, y) hx hy F hF k
  simpa only [inPicture_base] using he

end OnLevels
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
