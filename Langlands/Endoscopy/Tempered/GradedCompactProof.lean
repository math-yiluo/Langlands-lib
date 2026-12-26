import Langlands.Endoscopy.Tempered.GradedCompactStatement
import Langlands.Endoscopy.Tempered.GradedAxesProof
import Langlands.Group.LeftQuotientInversion
import Mathlib.Topology.Algebra.Group.Pointwise

/-! # Compact representatives for the quotient by a filtration stabilizer -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix QuotientIntegration
open scoped Pointwise
namespace GradedCompact

variable {G : Type} [Group G] {F : Type} [Field F] {N r : ℕ} {τ : _root_.RingInvo F} {ε : ℤˣ}
  (C : IsotropicFlagCoordinates G F N r τ ε) (W : ℤ → Submodule F (Fin N → F))

private def act (g : G) : (Fin N → F) →ₗ[F] (Fin N → F) := (C.ρ g).val.mulVecLin

private theorem act_mul (g h : G) (v : Fin N → F) :
    act C (g * h) v = act C g (act C h v) := by
  simp only [act, map_mul, Units.val_mul, mulVecLin_apply, mulVec_mulVec]

private theorem cancel (g : G) (v : Fin N → F) : act C g⁻¹ (act C g v) = v := by
  rw [← act_mul, inv_mul_cancel]
  simp [act]

private theorem bij (g : G) : Function.Bijective (act C g) :=
  ⟨(show Function.LeftInverse (act C g⁻¹) (act C g) from cancel C g).injective,
    fun v => ⟨act C g⁻¹ v, by simpa using cancel C g⁻¹ v⟩⟩

private def parabolic : Subgroup G where
  carrier := {g | ∀ a, ∀ v ∈ gradeAtLeast W a, act C g v ∈ gradeAtLeast W a}
  one_mem' := by simp [act]
  mul_mem' {g h} hg hh := by
    intro a v hv
    rw [act_mul]
    exact hg a _ (hh a _ hv)
  inv_mem' {g} hg := by
    intro a v hv
    let U := gradeAtLeast W a
    let f : U →ₗ[F] U := (act C g).restrict (hg a)
    have hi : Function.Injective f := fun x y e =>
      Subtype.ext ((bij C g).injective (congrArg Subtype.val e))
    obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.mp hi ⟨v, hv⟩
    have he : act C g u.val = v := congrArg Subtype.val hu
    rw [← he, cancel]
    exact u.property

private theorem support (g : G) (d : Fin N → ℤ)
    (hd : ∀ a v, v ∈ gradeAtLeast W a ↔ ∀ j, d j < a → act C g v j = 0)
    (j : Fin N) : W (d j) ≠ ⊥ := by
  intro h
  have hle : gradeAtLeast W (d j) ≤ gradeAtLeast W (d j + 1) := by
    refine iSup_le fun i => ?_
    rcases i.property.eq_or_lt with e | e
    · rw [← e, h]
      exact bot_le
    · exact le_iSup (fun k : {i : ℤ // d j + 1 ≤ i} => W k.val) ⟨i, by omega⟩
  obtain ⟨x, hx⟩ := (bij C g).surjective (Pi.single j 1)
  have hm : x ∈ gradeAtLeast W (d j) := by
    refine (hd _ _).mpr fun i hi => ?_
    rw [hx, Pi.single_eq_of_ne (show i ≠ j from fun e => ne_of_lt hi (congrArg d e))]
  have hz := (hd _ _).mp (hle hm) j (by omega)
  simp [hx] at hz

private theorem straighten {K : Subgroup G} (hk : C.ReducesLines K) (hb : C.B.Nondegenerate)
    (hm : ∀ z : Fin N → F, C.B z z = 0 → (∀ j : Fin N, j.val < r → z j = 0 ∧ z j.rev = 0) →
      z = 0) (ht : (⨆ i, W i) = ⊤) (hi : iSupIndep W)
    (ho : ∀ i j, i + j ≠ 0 → ∀ x ∈ W i, ∀ y ∈ W j, C.B x y = 0) (g : G) :
    ∃ (k : K) (d : Fin N → {i // W i ≠ ⊥}), ∀ a v, v ∈ gradeAtLeast W a ↔
      ∀ j, (d j).val < a → act C (k.val * g⁻¹) v j = 0 := by
  let f := act C g⁻¹
  let U := fun i => (W i).map f
  have hut : (⨆ i, U i) = ⊤ := by
    unfold U
    rw [← Submodule.map_iSup, ht, Submodule.map_top, LinearMap.range_eq_top]
    exact (bij C g⁻¹).surjective
  have hui : iSupIndep U := LinearMap.iSupIndep_map f (bij C g⁻¹).injective hi
  have huo : ∀ i j, i + j ≠ 0 → ∀ x ∈ U i, ∀ y ∈ U j, C.B x y = 0 := by
    rintro i j hij _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (C.invariant g⁻¹ x y).trans (ho i j hij _ hx _ hy)
  obtain ⟨k, d, -, -, hd⟩ := gradedAxes C K hk hb hm U hut hui huo
  have hc (a : ℤ) (v : Fin N → F) : v ∈ gradeAtLeast W a ↔
      ∀ j, d j < a → act C (k.val * g⁻¹) v j = 0 := by
    simp only [act_mul]
    refine Iff.trans ?_ (hd a (f v))
    have he : gradeAtLeast U a = (gradeAtLeast W a).map f := by
      unfold gradeAtLeast U
      rw [Submodule.map_iSup]
    rw [he]
    exact ⟨fun hv => ⟨v, hv, rfl⟩, fun ⟨w, hw, e⟩ => (bij C g⁻¹).injective e ▸ hw⟩
  exact ⟨k, fun j => ⟨d j, support C W _ d hc j⟩, hc⟩

end GradedCompact
open GradedCompact

/-- Each possible assignment of degrees to the axes gives at most one double coset. -/
theorem gradedCompact : GradedCompactStatement := by
  classical
  intro G _ _ _ F _ N r τ ε C K hK hk hb hm W ht hi ho
  let P := parabolic C W
  refine ⟨P, ?_, ?_⟩
  · intro g
    change (∀ a, ∀ v ∈ gradeAtLeast W a, act C g v ∈ gradeAtLeast W a) ↔
      (∀ a, ∀ v ∈ gradeAtLeast W a, (C.ρ g).val *ᵥ v ∈ gradeAtLeast W (a + 0))
    simp only [add_zero, act, mulVecLin_apply]
  choose k d hd using straighten C W hk hb hm ht hi ho
  let b (g : G) := (k g).val * g⁻¹
  have hp (g h : G) (e : d g = d h) : (b g)⁻¹ * b h ∈ P := by
    intro a v hv
    rw [act_mul]
    apply (hd g a _).mpr
    intro j hj
    change act C (b g) (act C (b g)⁻¹ _) j = 0
    rw [← act_mul, mul_inv_cancel]
    rw [e] at hj
    simpa [act, b] using (hd h a v).mp hv j hj
  let := hi.fintypeNeBotOfFiniteDimensional
  let c (w : Fin N → {i // W i ≠ ⊥}) := (b (Function.invFun d w))⁻¹
  have hc : IsCompact (Set.range c * (K : Set G)) := (Set.finite_range c).isCompact.mul hK
  refine Induction.compactSpace_leftQuotient_of_compact_representatives P hc fun g => ?_
  let h := Function.invFun d (d g)
  have he : d h = d g := Function.invFun_eq ⟨g, rfl⟩
  refine ⟨_, hp g h he.symm, c (d g) * (k g).val,
    ⟨c (d g), Set.mem_range_self _, (k g).val, (k g).property, rfl⟩, ?_⟩
  change g = (b g)⁻¹ * b h * ((b h)⁻¹ * (k g).val)
  unfold b
  group

end Langlands.Endoscopy.Tempered
