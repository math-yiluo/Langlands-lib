import Langlands.Endoscopy.GenericIntertwining.UnramifiedTwist
import Langlands.Endoscopy.Classical.TitsProduct

/-! # Unramified twists and the split central character in the Tits product formula -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits Aubert.General

/-- The unramified character `m ↦ q^{-⟨s, H(m)⟩}` is trivial on elements of order dividing two,
since `H` takes values in the torsion-free group `ι → ℤ`. -/
theorem unramifiedCharacter_eq_one_of_sq_eq_one {M : Type*} [Group M] {ι : Type*} [Fintype ι]
    (H : M →* Multiplicative (ι → ℤ)) (q : ℝ) (s : ι → ℂ) {m : M} (hm : m ^ 2 = 1) :
    unramifiedCharacter H q s m = 1 := by
  have h2 : (2 : ℕ) • Multiplicative.toAdd (H m) = 0 := by
    rw [← toAdd_pow, ← map_pow, hm, map_one, toAdd_one]
  have hH : Multiplicative.toAdd (H m) = 0 := by
    funext i
    have := congrFun h2 i
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_zero] at this
    simpa using this
  ext
  simp [unramifiedCharacter, hH]

/-- The unramified twists of `π` act on the elements `y(-1)` of the split centre as `π`
does. -/
theorem unramifiedTwist_eval_neg_one {k : Kind} {n : ℕ} {L : Levi k n} {K₀ : Type*} [Field K₀]
    {K : Type*} [Field K] [Algebra K₀ K] {G : Type*} [Group G] [TopologicalSpace G]
    {U : Frame k n K G} {D : Parabolic G} (h : U.Realizes L D K₀)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ D.M V) {ι : Type*}
    [Fintype ι] (H : D.M →* Multiplicative (ι → ℤ)) (q : ℝ) (s : ι → ℂ)
    (y : L.splitCenter) (v : V) :
    unramifiedTwist π H q s (Frame.eval h y (-1)) v = π (Frame.eval h y (-1)) v := by
  have hsq : Frame.eval h y (-1) ^ 2 = 1 := by
    rw [← map_pow, neg_one_sq, map_one]
  change ((unramifiedCharacter H q s (Frame.eval h y (-1)) : ℂ) • π (Frame.eval h y (-1))) v = _
  rw [unramifiedCharacter_eq_one_of_sq_eq_one H q s hsq, Units.val_one, one_smul]

end Langlands.Endoscopy.GenericIntertwining
