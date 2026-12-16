import Langlands.Endoscopy.Classical.EvenOrthogonalParabolicStatement
import Langlands.Endoscopy.Classical.EvenOrthogonalPairNormalizer
import Langlands.Endoscopy.Classical.EvenOrthogonalStandardFlagProof
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! # Extending standard even orthogonal parabolics and their Levi subgroups -/

namespace Langlands.Endoscopy.EvenOrthogonal

variable {F : Type*} [Field F] {m : ℕ} {d : Fˣ} {H : Subgroup (full m d)}

private theorem pair_normalizes_iff (hT : TwoComponents (pairNormalizer m d) (standardTorus m d))
    (hTH : standardTorus m d ≤ H) :
    pairNormalizer m d ≤ Subgroup.normalizer (H : Set (full m d)) ↔
      epsilon m d ∈ Subgroup.normalizer (H : Set (full m d)) := by
  refine ⟨fun hn => hn hT.2.1, fun he t ht => ?_⟩
  rcases (hT.2.2 t).mp ht with ht' | ⟨u, hu, rfl⟩
  · exact Subgroup.le_normalizer (hTH ht')
  · exact Subgroup.mul_mem _ (Subgroup.le_normalizer (hTH hu)) he

/-- Extending a subgroup between the standard torus and SO by the pair normalizer. -/
private theorem join_components (hT : TwoComponents (pairNormalizer m d) (standardTorus m d))
    (hTH : standardTorus m d ≤ H) (hSO : H ≤ special m d)
    (hn : pairNormalizer m d ≤ Subgroup.normalizer (H : Set (full m d))) :
    TwoComponents (H ⊔ pairNormalizer m d) H ∧
      ∀ g : full m d, g ∈ H ⊔ pairNormalizer m d ↔
        ∃ h ∈ H, ∃ t ∈ pairNormalizer m d, g = h * t := by
  have prod (g : full m d) : g ∈ H ⊔ pairNormalizer m d ↔
      ∃ h ∈ H, ∃ t ∈ pairNormalizer m d, g = h * t := by
    constructor
    · intro hg
      rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left _ _ hn] at hg
      obtain ⟨h, hh, t, ht, he⟩ := hg
      exact ⟨h, hh, t, ht, he.symm⟩
    · rintro ⟨h, hh, t, ht, rfl⟩
      exact Subgroup.mul_mem_sup hh ht
  refine ⟨⟨le_antisymm ?_ (le_inf le_sup_left hSO), Subgroup.mem_sup_right hT.2.1,
    fun g => ?_⟩, prod⟩
  · rintro g ⟨hg, hs⟩
    obtain ⟨h, hh, t, ht, rfl⟩ := (prod g).mp hg
    have ht' : t ∈ standardTorus m d := by
      rw [← hT.1]
      exact ⟨ht, ((special m d).mul_mem_cancel_left (hSO hh)).mp hs⟩
    exact H.mul_mem hh (hTH ht')
  · constructor
    · intro hg
      obtain ⟨h, hh, t, ht, rfl⟩ := (prod g).mp hg
      rcases (hT.2.2 t).mp ht with ht' | ⟨u, hu, rfl⟩
      · exact .inl (H.mul_mem hh (hTH ht'))
      · exact .inr ⟨h * u, H.mul_mem hh (hTH hu), (mul_assoc _ _ _).symm⟩
    · rintro (hg | ⟨h, hh, rfl⟩)
      · exact Subgroup.mem_sup_left hg
      · exact Subgroup.mul_mem_sup hh hT.2.1

/-- The same test on the connected parabolic governs both extensions. -/
theorem parabolicComponentStatement : ParabolicComponentStatement := by
  intro F _ _ m d s
  have hT := (pairNormalizerStatement.{_,0} F m d).1
  obtain ⟨_, _, _, hTM, hP, hM, hcrit, herase⟩ := standardFlagStatement F m d s
  have hMP : s.connectedM ≤ s.connectedP := inf_le_left
  have hPS : s.connectedP ≤ special m d := inf_le_left
  have hTP := hTM.trans hMP
  have hstable : s.Stable ↔ epsilon m d ∈ Subgroup.normalizer (s.connectedP : Set (full m d)) :=
    pair_normalizes_iff hT hTP
  have hflag : s.Stable ↔ s.wing = none ∨ s.cuts.last = m := by
    rw [hstable, Subgroup.mem_normalizer_iff_map_conj_eq, ← hcrit]
    exact ⟨fun h => h.symm.trans hP, fun h => hP.trans h.symm⟩
  refine ⟨hstable, hflag, ?_, ?_, ?_⟩
  · unfold StandardFlag.levi StandardFlag.parabolic StandardFlag.extend
    split
    · exact sup_le_sup hMP le_rfl
    · exact hMP
  · intro hs
    have hnM : pairNormalizer m d ≤ Subgroup.normalizer (s.connectedM : Set (full m d)) := by
      rw [pair_normalizes_iff hT hTM, Subgroup.mem_normalizer_iff_map_conj_eq]
      refine hM.trans ?_
      rcases hflag.mp hs with hw | hl
      · have he : s.flip = s := by
          unfold StandardFlag.flip
          rw [hw, Option.map_none, ← hw]
        rw [he]
      · obtain ⟨_, _, _, _, _, _, _, herase'⟩ := standardFlagStatement F m d s.flip
        rw [(herase hl).2, (herase' hl).2]
        rfl
    obtain ⟨cp, pp⟩ := join_components hT hTP hPS hs
    obtain ⟨cm, pm⟩ := join_components hT hTM (hMP.trans hPS) hnM
    simp only [StandardFlag.levi, StandardFlag.parabolic, StandardFlag.extend, ite_eq_left hs]
    exact ⟨hnM, cp, cm, pp, pm⟩
  · intro hs
    have he : epsilon m d ∉ special m d := by
      rw [notMem_special_iff, matrix_det, det_epsilon]
      rfl
    simp only [StandardFlag.levi, StandardFlag.parabolic, StandardFlag.extend, ite_eq_right hs, true_and]
    exact ⟨fun h => he (hPS h), fun h => he (hPS (hMP h))⟩

end Langlands.Endoscopy.EvenOrthogonal
