import Langlands.Endoscopy.Parameter.ArthurTwist
import Langlands.LocalFactor.CommonClosureIntermediateWeil
import Langlands.Weil.Local.ContinuityProof

/-! # Finite image of conjugate self-dual Weil characters -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Weil.Local
universe u
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (χ : weilSubgroup F E →ₜ* ℂˣ)

theorem finite_inertia_character : (χ '' (inertia F E : Set (weilSubgroup F E))).Finite := by
  let K := E.asPadicField (p := p)
  let e := standaloneWeilEquiv F E
  let ψ : localWeilGroup K →ₜ* ℂˣ := ⟨χ.toMonoidHom.comp e.toMonoidHom, χ.continuous.comp e.continuous⟩
  apply (localCharacterInertia K ψ).2.subset
  rintro _ ⟨w,hw,rfl⟩
  refine ⟨⟨e.symm w, (standaloneWeilEquiv_symm_mem_inertia F E w).mpr hw⟩, ?_⟩
  change χ (e (e.symm w)) = χ w
  rw [e.apply_symm_apply]

private theorem finite_square_fiber (z : ℂˣ) : {y : ℂˣ | y ^ 2 = z}.Finite := by
  by_cases h : ∃ a : ℂˣ, a ^ 2 = z
  · obtain ⟨a, rfl⟩ := h
    apply (Set.toFinite ({a,-a} : Set ℂˣ)).subset
    intro b hb
    simpa using (Units.sq_eq_sq_iff_eq_or_eq_neg.mp hb)
  · have he : {y : ℂˣ | y ^ 2 = z} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy => h ⟨y,hy⟩
    rw [he]
    exact Set.finite_empty

variable (c : weilSubgroup F E ≃* weilSubgroup F E)
    (hc : ∀ w, normCharacter F E (c w) = normCharacter F E w)
    (hχ : ∀ w, χ (c w⁻¹) = χ w)

include hc hχ in
theorem finite_selfDual_character : (Set.range χ).Finite := by
  apply ((finite_inertia_character χ).biUnion (t := fun z => {y : ℂˣ | y ^ 2 = z})
    (fun z _ => finite_square_fiber z)).subset
  rintro _ ⟨w,rfl⟩
  have hw : w * c w⁻¹ ∈ inertia F E := by
    change CommonClosureSpectral.baseDegree F E (w * c w⁻¹) = 1
    rw [map_mul, degree_eq_of_normCharacter_eq F E (hc w⁻¹), map_inv, mul_inv_cancel]
  exact Set.mem_biUnion ⟨w * c w⁻¹, hw, rfl⟩ (by
    change χ w ^ 2 = χ (w * c w⁻¹)
    rw [map_mul, hχ w, sq])

include hc hχ in
theorem norm_selfDual_character (w : weilSubgroup F E) : ‖(χ w : ℂ)‖ = 1 := by
  let H := χ.toMonoidHom.range
  let : Finite H := (finite_selfDual_character χ c hc hχ).to_subtype
  have h : χ w ^ Nat.card H = 1 := congrArg Subtype.val (pow_card_eq_one' (x := (⟨χ w,w,rfl⟩ : H)))
  have he := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) h
  simp only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at he
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Nat.card_pos.ne').mp he

/-- Twist on Arthur classes by a conjugate self-dual character. -/
def selfDualTwist {n : ℕ} : AClass nonarchimedean (weilSubgroup F E) n →
    AClass nonarchimedean (weilSubgroup F E) n :=
  twistAClass χ (finite_selfDual_character χ c hc hχ).isCompact.closure

theorem QuadraticWeilLift.character_action (s r : QuadraticWeilLift F E)
    (h : ∀ w, χ (s.action w⁻¹) = χ w) (w : weilSubgroup F E) : χ (r.action w⁻¹) = χ w := by
  obtain ⟨a,rfl⟩ := s.exists_translate r
  rw [s.translate_action, map_mul, map_mul, map_inv, h w, mul_comm _ (χ w),
    mul_assoc, inv_mul_cancel, mul_one]

theorem QuadraticWeilLift.character_square (s : QuadraticWeilLift F E)
    (h : ∀ w, χ (s.action w⁻¹) = χ w) (r : QuadraticWeilLift F E) :
    χ r.square = χ s.square ∧ (χ s.square = 1 ∨ χ s.square = -1) := by
  have hi (a : weilSubgroup F E) : χ (s.action a) = (χ a)⁻¹ := by
    simpa using h a⁻¹
  constructor
  · obtain ⟨a,rfl⟩ := s.exists_translate r
    rw [s.translate_square, map_mul, map_mul, hi, mul_assoc, inv_mul_cancel, mul_one]
  · have he := hi s.square
    rw [s.action_square] at he
    apply Units.sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [sq, one_pow]
    exact (congrArg (· * χ s.square) he).trans (inv_mul_cancel _)

theorem QuadraticWeilLift.infinitesimalPairs_selfDualTwist (s : QuadraticWeilLift F E)
    (h : ∀ w, χ (s.action w⁻¹) = χ w) {t : ℕ} {d : Fin t → ℕ}
    (Y : ∀ i, AClass nonarchimedean (weilSubgroup F E) (d i)) :
    s.infinitesimalPairs (fun i => selfDualTwist χ s.action s.norm_action h (Y i)) =
      s.infinitesimalPairs Y :=
  s.infinitesimalPairs_twistAClass χ _ h Y

end Langlands.Endoscopy.Parameter
