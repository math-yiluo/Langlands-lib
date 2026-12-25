import Langlands.Endoscopy.Tempered.IncidentWeightStatement
import Langlands.Endoscopy.Tempered.IncidentDiscriminantProof
import Langlands.Endoscopy.Tempered.QuotientLatticeVolumeProof

/-! # Self-dual volume of the centralizer fiber at a limiting point -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory Module Weighted HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open LinearMap (BilinForm)

namespace IncidentWeight

variable {F Y B I J : Type*} [Field F] [AddCommGroup Y] [Module F Y]
  [AddCommGroup B] [Module F B]

private theorem retraction (b : Basis I F B) (C : B →ₗ[F] Y) (p : J → Y)
    (M : Basis (I ⊕ J) F Y) (hM : ⇑M = Sum.elim (C ∘ b) p) :
    ∃ R : Y →ₗ[F] B, Function.LeftInverse R C ∧ ∀ j, R (p j) = 0 := by
  let R := M.constr F (Sum.elim b (fun _ : J => (0 : B)))
  have heq : R.comp C = LinearMap.id := by
    apply b.ext
    intro i
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, hM, Sum.elim_inl,
      Function.comp_apply] using M.constr_basis F (Sum.elim b (fun _ : J => (0 : B))) (.inl i)
  refine ⟨R, fun t => LinearMap.congr_fun heq t, fun j => ?_⟩
  simpa only [hM, Sum.elim_inr] using M.constr_basis F (Sum.elim b (fun _ : J => (0 : B))) (.inr j)

private theorem block_det [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (β : BilinForm F Y) (γ : BilinForm F B) (d : Y →ₗ[F] Y)
    (C : B →ₗ[F] Y) (R : Y →ₗ[F] B) (b : Basis I F B) (p : J → Y)
    (M : Basis (I ⊕ J) F Y) (hM : ⇑M = Sum.elim (C ∘ b) p) (hRC : Function.LeftInverse R C)
    (hp : ∀ j, R (p j) = 0) (hC : ∀ t, d (C t) = 0) (hsk : ∀ y z, β y (d z) = -β (d y) z) :
    ((γ.comp R R + β.compRight d).toMatrix M).det =
      (γ.toMatrix b).det * framePairing β p (d ∘ p) := by
  have hm : (γ.comp R R + β.compRight d).toMatrix M =
      Matrix.fromBlocks (γ.toMatrix b) 0 0 (Matrix.of fun i j => β (p i) (d (p j))) := by
    ext (i | i) (j | j) <;> rw [BilinForm.toMatrix_apply, hM]
    · change γ (R (C (b i))) (R (C (b j))) + β (C (b i)) (d (C (b j))) = γ.toMatrix b i j
      rw [BilinForm.toMatrix_apply, hRC _, hRC _, hC, map_zero, add_zero]
    · change γ (R (C (b i))) (R (p j)) + β (C (b i)) (d (p j)) = 0
      rw [hp, map_zero, hsk, hC, map_zero, LinearMap.zero_apply, neg_zero, zero_add]
    · change γ (R (p i)) (R (C (b j))) + β (p i) (d (C (b j))) = 0
      rw [hp, map_zero, LinearMap.zero_apply, hC, map_zero, zero_add]
    · change γ (R (p i)) (R (p j)) + β (p i) (d (p j)) = β (p i) (d (p j))
      rw [hp, map_zero, LinearMap.zero_apply, zero_add]
  rw [hm, Matrix.det_fromBlocks_zero₁₂]
  rfl

end IncidentWeight

open IncidentWeight

theorem incidentWeight : IncidentWeightStatement := by
  classical
  intro F _ _ _ _ Y _ _ _ _ _ B _ _ _ _ _ I _ _ ψ β d C b k X x L c γ
    hs hn hsk hd hc hk hi hr hcl hD hLo hLc hL
  have hi' : LinearIndependent F (c x) :=
    b.linearIndependent.map' (C x) (LinearMap.ker_eq_bot.mpr hi)
  let J := ↥(Basis.sumExtendIndex hi')
  let M : Basis (I ⊕ J) F Y := Basis.sumExtend hi'
  have : Finite (I ⊕ J) := Module.Finite.finite_basis M
  have : Finite J := Finite.of_injective (Sum.inr : J → I ⊕ J) Sum.inr_injective
  let := Fintype.ofFinite J
  let p := fun j : J => M (.inr j)
  have hM : ⇑M = Sum.elim (c x) p := by
    funext i
    cases i with
    | inl i =>
      unfold M Basis.sumExtend
      rw [Basis.reindex_apply, Basis.extend_apply_self]
      rfl
    | inr j => rfl
  have hspan : ∀ᶠ w in 𝓝 x, Submodule.span F (Set.range (c w)) = LinearMap.ker (d w) := by
    filter_upwards [hk] with w hw
    change Submodule.span F (Set.range (C w ∘ b)) = _
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, hw]
  obtain ⟨hP,hQ,hdisc⟩ := incidentDiscriminant β d c k p X x hn hsk hd hc hspan
    ⟨M,hM⟩ hr hcl
  have hγ : (γ.toMatrix b).det = framePairing β (c X) (c X) := by
    unfold framePairing
    congr 1
    ext i j
    rw [BilinForm.toMatrix_apply]
    rfl
  have nγ : γ.Nondegenerate := by
    apply (BilinForm.nondegenerate_iff_det_ne_zero b).mpr
    rw [hγ, hdisc]
    exact mul_ne_zero hD (div_ne_zero hP hQ)
  refine ⟨nγ, ?_⟩
  have sγ : γ.IsSymm := ⟨fun t u => hs.eq (C X t) (C X u)⟩
  obtain ⟨R,hRC,hp⟩ := retraction b (C x) p M hM
  have hC (t : B) : d x (C x t) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [← hk.self_of_nhds]
    exact ⟨t,rfl⟩
  have hdet : ((γ.comp R R + β.compRight (d x)).toMatrix M).det =
      detModuloKernel (d X) * (β.toMatrix M).det := by
    have hβ : (β.toMatrix M).det = framePairing β (Sum.elim (c x) p) (Sum.elim (c x) p) := by
      unfold framePairing
      congr 1
      ext i j
      rw [BilinForm.toMatrix_apply, hM]
      rfl
    rw [block_det β γ (d x) (C x) R b p M hM hRC hp hC (hsk x), hγ, hdisc, hβ,
      mul_assoc, div_mul_cancel₀ _ hQ]
  have hω (t : B) (y : Y) : β (C x t) (d x y) = 0 := by
    rw [hsk, hC, map_zero, LinearMap.zero_apply, neg_zero]
  let : IsModuleTopology F Y := isModuleTopologyOfFiniteDimensional
  let : IsModuleTopology F B := isModuleTopologyOfFiniteDimensional
  let : IsFiniteDimensionalOverLocalField F Y := ⟨inferInstance, inferInstance⟩
  let : IsFiniteDimensionalOverLocalField F B := ⟨inferInstance, inferInstance⟩
  have he := isSelfDualBicharacter_pairingCharacter ψ hs hn
  have hf := isSelfDualBicharacter_pairingCharacter ψ sγ nγ
  let : (pairingSelfDualMeasure ψ β).IsAddHaarMeasure := isAddHaarMeasure_selfDualMeasure he
  let : (pairingSelfDualMeasure ψ γ).IsAddHaarMeasure := isAddHaarMeasure_selfDualMeasure hf
  have hv := quotientLatticeVolume ψ (pairingSelfDualMeasure ψ β) (pairingSelfDualMeasure ψ γ)
    β γ (β.compRight (d x)) (C x) R M (detModuloKernel (d X)) L hs hn sγ nγ
    hRC hω hD hdet hLo hLc hL
  unfold pairingSelfDualMeasure at hv ⊢
  rw [bicharacterFourierConstant_selfDualMeasure he, bicharacterFourierConstant_selfDualMeasure hf,
    one_mul, mul_one] at hv
  have heq := congrArg Real.sqrt hv
  rw [Real.sqrt_sq measureReal_nonneg, Real.sqrt_mul
    ((LocalField.residueNormalizedAbsoluteValue F).nonneg _), Real.sqrt_sq measureReal_nonneg] at heq
  exact heq

end Langlands.Endoscopy.Tempered
