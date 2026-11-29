import Langlands.Global.AdelicEisensteinUnitaryGrowthReduction
import Langlands.Analysis.Meromorphic.PointwiseValues
import Langlands.Analysis.Meromorphic.ScalarIdentity
import Langlands.Automorphic.GroupSchemeUniformGrowthOperators

/-! # Continuing differential identities of Eisenstein families -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Analysis.Meromorphic

/-- For an Eisenstein continuation, a finite differential identity with entire
coefficients on a nonempty open patch persists on the pointwise holomorphy domain.
The conclusion is an identity in the actual space of smooth rational functions. -/
def EisensteinDifferentialContinuationStatement : Prop :=
  EisensteinMeromorphicContinuationStatement.{0} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G P M U : GroupScheme (Spec (CommRingCat.of F))}
    {A : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
    {iU : U ⟶ P} {l : M ⟶ P} {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left],
    ∀ (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
      {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K),
      IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
      ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N)), 0 < N → IsClosedSubgroup rho →
      ∀ (hsmooth : SmoothOfRelativeDimension d G.X.hom)
        (hcalc : AdelicDifferentialCommutator F G hsmooth),
        IsMaximalCompactSubgroup F G K →
        ∀ {φ : AdelicGroupPoints F G → ℂ},
        IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F p iU l)
          (K.comap (ofInfinite F G).toMonoidHom) rho φ →
        ∀ {E : ComplexCharacterParameter F P → AdelicGroupPoints F G → ℂ}
          {D : Set (ComplexCharacterParameter F P)},
          (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
          (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hK.eisensteinSeries φ lam) →
          ∀ {m : ℕ} (e : (Fin m → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P)
            (k : ℕ) (a : ℕ → AdelicEnvelopingAlgebra F G hsmooth) (c : ℕ → (Fin m → ℂ) → ℂ),
            (∀ i, Differentiable ℂ (c i)) →
            ∀ {W : Set (Fin m → ℂ)}, IsOpen W → W.Nonempty →
            (∀ s ∈ W, ∀ f : FinitePlotSmoothRationalFunctions F G,
              evaluate F G f.val = E (e s) →
              ∑ i ∈ Finset.range k, c i s • adelicEnvelopingAction F G hsmooth hcalc (a i) f = 0) →
            ∀ s, e s ∈ D →
              ∃ f : FinitePlotSmoothRationalFunctions F G, evaluate F G f.val = E (e s) ∧
                ∑ i ∈ Finset.range k, c i s • adelicEnvelopingAction F G hsmooth hcalc (a i) f = 0

set_option maxHeartbeats 900000 in
theorem eisensteinDifferentialContinuation : EisensteinDifferentialContinuationStatement := by
  classical
  intro hMero F _ _ G P M U A _ _ _ _ p _ iU l a r _ _ _ hA hT K hK hG hUR N d rho hN hrho
    hsmooth hcalc hKmax φ hφ E D hE hreg m e k op c hc W hW hWne hrel
  let S := FinitePlotSmoothRationalFunctions F G
  let ev : S →ₗ[ℂ] (AdelicGroupPoints F G → ℂ) :=
    { toFun := fun f => evaluate F G f.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hevinj : Function.Injective ev := fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h))
  let f (s : Fin m → ℂ) : S := if h : ∃ v : S, ev v = E (e s) then h.choose else 0
  have hf (s : Fin m → ℂ) (v : S) (hv : ev v = E (e s)) : f s = v := by
    have h : ∃ w : S, ev w = E (e s) := ⟨v, hv⟩
    simp only [f, dite_eq_left h]
    exact hevinj (h.choose_spec.trans hv.symm)
  let action := adelicEnvelopingAction F G hsmooth hcalc
  let term (i : ℕ × AdelicGroupPoints F G) (s : Fin m → ℂ) :=
    ev (action (op i.1) (f s)) i.2
  let total (g : AdelicGroupPoints F G) (s : Fin m → ℂ) :=
    ∑ i ∈ Finset.range k, c i s * term (i, g) s
  have htotal s g :
      total g s = ev (∑ i ∈ Finset.range k, c i s • action (op i) (f s)) g := by
    simp only [total, term, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hloc (s₀ : Fin m → ℂ) : HasLocalMeromorphicData term s₀ := by
    obtain ⟨V, hsV, R, L, v, Dv, hv, hvE⟩ :=
      exists_local_frechet_of_eisensteinContinuation r hA hT hK hMero hG hUR rho hN hrho
        hsmooth hcalc hKmax hφ hE hreg e s₀
    refine hasLocalMeromorphicData_of_isMeromorphicOn hv
      (fun i => UniformGrowthFrechetSpace.differentialEvaluation F G rho hsmooth hcalc hN hrho
        R L (op i.1) i.2) (fun t ht i => ?_) hsV
    rw [UniformGrowthFrechetSpace.differentialEvaluation_apply]
    change _ = ev (action (op i.1) (f t)) i.2
    rw [hf t _ (hvE t ht)]
    rfl
  have hlocTotal (s₀ : Fin m → ℂ) : HasLocalMeromorphicData total s₀ :=
    (hloc s₀).combination (den := fun _ => 1) (differentiable_const _)
      (s₁ := 0) one_ne_zero k (fun _ => c) (fun _ => hc) (fun g i => (i, g))
      (fun g s => by simp only [total, inv_one, one_mul])
  obtain ⟨D', hD'⟩ := exists_isMeromorphicOn_of_local hlocTotal
  have hzero (g : AdelicGroupPoints F G) : EqOn (total g) (fun _ => 0) D' := by
    have h := (hD' g).eqOn_of_eqOn_open (isMeromorphicOn_const 0) hW hWne ?_
    · simpa only [inter_univ] using h
    · intro s hs
      by_cases h : ∃ v : S, ev v = E (e s)
      · rw [htotal, hf s h.choose h.choose_spec, hrel s hs.1 _ h.choose_spec, map_zero]
        rfl
      · simp only [htotal, f, dite_eq_right h, map_zero, smul_zero,
          Finset.sum_const_zero, Pi.zero_apply]
  intro s hs
  obtain ⟨V, hV, hsV, R, L, -, v, hv, hvE⟩ :=
    exists_local_weaklyHolomorphic_eisensteinContinuation r hA hT hK hMero hG hUR rho hN hrho
      hsmooth hcalc hKmax hφ hE hreg e hs
  have hcont (g : AdelicGroupPoints F G) : ContinuousOn (total g) V := by
    refine continuousOn_finsetSum _ fun i _ => (hc i).continuous.continuousOn.mul ?_
    refine (hv (UniformGrowthFrechetSpace.differentialEvaluation F G rho hsmooth hcalc hN hrho
      R L (op i) g)).continuousOn.congr fun t ht => ?_
    change term (i, g) t = UniformGrowthFrechetSpace.differentialEvaluation F G rho hsmooth
      hcalc hN hrho R L (op i) g (v t)
    rw [UniformGrowthFrechetSpace.differentialEvaluation_apply]
    change ev (action (op i) (f t)) g = _
    rw [hf t _ (hvE t ht)]
    rfl
  refine ⟨f s, ?_, hevinj ?_⟩
  · rw [hf s _ (hvE s hsV)]
    exact hvE s hsV
  · funext g
    have hD'd := (hD' 1).2.1
    rw [← htotal, map_zero]
    exact EqOn.of_subset_closure (s := V ∩ D') (t := V)
      (fun t ht => hzero g ht.2) (hcont g) continuousOn_const inter_subset_left
      (hD'd.open_subset_closure_inter hV) hsV

end Langlands.Global
