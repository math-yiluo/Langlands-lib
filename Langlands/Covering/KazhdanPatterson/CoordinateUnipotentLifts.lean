import Langlands.Covering.KazhdanPatterson.DeterminantInsertion
import Langlands.Covering.KazhdanPatterson.UnipotentLifts
import Langlands.Covering.KazhdanPatterson.CorootConcatenation

/-! # Canonical root and upper-unipotent lifts under coordinate insertion -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL transvection)

variable {m n : ℕ} {F : Type*} [Field F] (f : Fin m ↪ Fin n)

/-- An increasing coordinate injection sends upper-unipotent matrices to upper-unipotent matrices. -/
theorem slCoordinateEmbedding_mem_upperUnipotent (hf : StrictMono f)
    (g : slUpperUnipotent m F) : slCoordinateEmbedding f g.val ∈ slUpperUnipotent n F := by
  change toGL (slCoordinateEmbedding f g.val) ∈ GeneralLinear.upperUnipotent n F
  have hg := (GeneralLinear.mem_upperUnipotent_iff m F (toGL g.val)).mp g.property
  refine (GeneralLinear.mem_upperUnipotent_iff n F _).mpr ⟨?_, ?_⟩
  · intro i j hij
    change coordinateMatrixEmbedding f g.val.val i j = 0
    by_cases h : i ∈ Set.range f ∧ j ∈ Set.range f
    · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := h
      rw [coordinateMatrixEmbedding_apply_inside]
      exact hg.1 i j (hf.lt_iff_lt.mp hij)
    · rw [not_and_or] at h
      rw [coordinateMatrixEmbedding_apply_outside f _ _ _ h, Matrix.one_apply, ite_eq_right hij.ne.symm]
  · intro i
    change coordinateMatrixEmbedding f g.val.val i i = 1
    by_cases h : i ∈ Set.range f
    · obtain ⟨i, rfl⟩ := h
      rw [coordinateMatrixEmbedding_apply_inside]
      exact hg.2 i
    · rw [coordinateMatrixEmbedding_apply_outside f _ _ _ (Or.inl h), Matrix.one_apply_eq]

/-- The coordinate insertion restricted to upper-unipotent subgroups. -/
noncomputable def slCoordinateUpperUnipotent (hf : StrictMono f) :
    slUpperUnipotent m F →* slUpperUnipotent n F :=
  ((slCoordinateEmbedding f).comp (slUpperUnipotent m F).subtype).codRestrict _
    (slCoordinateEmbedding_mem_upperUnipotent f hf)

@[simp]
theorem slCoordinateUpperUnipotent_val (hf : StrictMono f) (g : slUpperUnipotent m F) :
    (slCoordinateUpperUnipotent f hf g).val = slCoordinateEmbedding f g.val := rfl

variable {W V : Type*} [Group W] [Group V]
  {p : W →* SpecialLinearGroup (Fin m) F} {q : V →* SpecialLinearGroup (Fin n) F}
  (lift : W →* V) (hlift : q.comp lift = (slCoordinateEmbedding f).comp p)
  (e : ℕ) (he : (e : F) ≠ 0) (hq : Function.Surjective q)
  (hc : q.ker ≤ Subgroup.center V) (hk : ∀ z ∈ q.ker, z ^ e = 1)

include hlift he hc hk in
/-- The upper-unipotent splittings agree after lifting an increasing coordinate embedding. -/
theorem map_slCoordinateUpperUnipotent_split (hf : StrictMono f)
    (s : slUpperUnipotent m F →* W) (hs : ∀ a, p (s a) = a.val)
    (t : slUpperUnipotent n F →* V) (ht : ∀ b, q (t b) = b.val)
    (u : slUpperUnipotent m F) :
    lift (s u) = t (slCoordinateUpperUnipotent f hf u) := by
  let j : slUpperUnipotent m F ≃* GeneralLinear.upperUnipotent m F := slUpperUnipotentEquiv
  have hpow : Function.Surjective (fun a : slUpperUnipotent m F => a ^ e) := by
    have h := j.symm.surjective.comp ((GeneralLinear.upperUnipotentPowerEquiv e he).surjective.comp j.surjective)
    convert h using 1
    funext a
    change a ^ e = j.symm (j a ^ e)
    rw [← map_pow, MulEquiv.symm_apply_apply]
  obtain ⟨a, rfl⟩ := hpow u
  rw [map_pow s, map_pow lift, map_pow (slCoordinateUpperUnipotent f hf), map_pow t]
  apply pow_eq_of_map_eq_of_central_kernel e q hc hk
  change (q.comp lift) (s a) = _
  rw [hlift, MonoidHom.comp_apply, hs, ht, slCoordinateUpperUnipotent_val]

include hlift hc hk in
/-- The canonical root lift also commutes with coordinate insertion. -/
theorem map_slCoordinateTransvectionPowerLift (hp : Function.Surjective p) {i j : Fin m}
    (hij : i ≠ j) (a : F) :
    lift (transvectionPowerLift e hp hij a) = transvectionPowerLift e hq (f.injective.ne hij) a := by
  let z := (hp (transvection hij ((e : F)⁻¹ * a))).choose
  have hz : q (lift z) = transvection (f.injective.ne hij) ((e : F)⁻¹ * a) := by
    change (q.comp lift) z = _
    rw [hlift, MonoidHom.comp_apply, (hp _).choose_spec, slCoordinateEmbedding_transvection]
  change lift (z ^ e) = _
  rw [map_pow, transvectionPowerLift_eq_pow e hq hc hk _ a _ hz]

include hlift hc hk in
/-- Multiplying the root factors gives naturality of the Weyl word. -/
theorem map_slCoordinateRootWeylPowerLift (hp : Function.Surjective p) {i j : Fin m}
    (hij : i ≠ j) (a : Fˣ) :
    lift (rootWeylPowerLift e hp i j hij a) = rootWeylPowerLift e hq (f i) (f j) (f.injective.ne hij) a := by
  simp only [rootWeylPowerLift, map_mul,
    map_slCoordinateTransvectionPowerLift f lift hlift e hq hc hk hp]

end Langlands.KazhdanPatterson
