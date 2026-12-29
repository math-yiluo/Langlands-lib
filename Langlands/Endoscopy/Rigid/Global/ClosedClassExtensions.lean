import Langlands.Endoscopy.Rigid.Global.NormImageQuotient

/-! # Closedness of the image of restriction of equivariant class maps -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.GeometricAdeles

open LevelFirst Langlands.Global Langlands.Global.NormOneIdeleClass
open scoped NNReal

universe u v w

section General

variable {G : Type u} [Group G] {X Y : Type v} [AddCommGroup X] [AddCommGroup Y]
  {D : Type w} [CommGroup D] (i : X →ₗ[ℤ] Y) (B : G →* Module.End ℤ Y) (C : G → D →* D)

/-- The subgroup of functions which extend to equivariant homomorphisms on `Y`. -/
def extensions : Subgroup (X → D) :=
  (equivMaps B C).map (MonoidHom.mk' (fun f x => f (i x)) (fun _ _ => rfl))

theorem mem_extensions_iff (p : X → D) : p ∈ extensions i B C ↔
    ∃ f : equivMaps B C, ∀ x, f.val (i x) = p x := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, fun _ => rfl⟩
  · rintro ⟨f, hf⟩
    exact ⟨f.val, f.property, funext hf⟩

theorem pow_mem_extensions (A : G →* Module.End ℤ X) (hi : Function.Injective i)
    (hai : ∀ g x, i (A g x) = B g (i x)) {n : ℕ} (hn : ∀ y, ∃ x, i x = n • y)
    (p : equivMaps A C) : p.val ^ n ∈ extensions i B C := by
  choose r hr using hn
  have h0 : r 0 = 0 := hi (by rw [hr, smul_zero, map_zero])
  have ha (y z : Y) : r (y + z) = r y + r z := hi (by rw [hr, map_add, hr, hr, smul_add])
  have hg (g : G) (y : Y) : r (B g y) = A g (r y) := hi (by rw [hr, hai, hr, map_nsmul])
  have hx (x : X) : r (i x) = n • x := hi (by rw [hr, map_nsmul])
  rw [mem_extensions_iff]
  refine ⟨⟨fun y => p.val (r y), ?_, fun y z => ?_, fun g y => ?_⟩, fun x => ?_⟩
  · dsimp only
    rw [h0, equivMaps.zero]
  · dsimp only
    rw [ha, equivMaps.add]
  · dsimp only
    rw [hg, equivMaps.act]
  · exact (congrArg p.val (hx x)).trans (equivMaps.nsmul p n x)

variable [TopologicalSpace D] [T2Space D] [IsTopologicalGroup D]

theorem isClosed_extensions (hc : ∀ g, Continuous (C g)) {n : ℕ}
    (hn : ∀ y, ∃ x, i x = n • y) (N : Subgroup D) (hN : IsCompact (N : Set D))
    (s : D → D) (hs : Continuous s) (h : ∀ d, d / s (d ^ n) ∈ N) :
    IsClosed (extensions i B C : Set (X → D)) := by
  choose r hr using hn
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN
  let f (w : (X → D) × (Y → N)) (y : Y) := (w.2 y).val * s (w.1 (r y))
  have hf : Continuous f := continuous_pi fun y =>
    (continuous_subtype_val.comp ((continuous_apply y).comp continuous_snd)).mul
      (hs.comp ((continuous_apply (r y)).comp continuous_fst))
  let S := {w : (X → D) × (Y → N) | f w ∈ equivMaps B C ∧ (fun x => f w (i x)) = w.1}
  have hS : IsClosed S := ((isClosed_equivMaps B C hc).preimage hf).inter
    (isClosed_eq (continuous_pi fun x => (continuous_apply (i x)).comp hf) continuous_fst)
  have he : (extensions i B C : Set (X → D)) = Prod.fst '' S := by
    ext p
    rw [SetLike.mem_coe, mem_extensions_iff]
    constructor
    · rintro ⟨q, hq⟩
      let b (y : Y) : N := ⟨q.val y / s (p (r y)), by
        rw [← hq, hr, equivMaps.nsmul]
        exact h _⟩
      have eq : f (p,b) = q.val := funext fun y => div_mul_cancel _ _
      refine ⟨(p,b), ⟨?_, ?_⟩, rfl⟩
      · rw [eq]; exact q.property
      · rw [eq]; exact funext hq
    · rintro ⟨w, ⟨hw, he⟩, rfl⟩
      exact ⟨⟨_, hw⟩, congrFun he⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hS

end General

private theorem continuous_root (n : ℕ) : Continuous (rootHom n) :=
  Units.continuous_map (f := NNReal.rpowMonoidHom (n⁻¹ : ℝ))
    (NNReal.continuous_rpow_const (by positivity))

/-- Normalize an idèle class from its `n`th power using the positive real idèles. -/
theorem exists_normalizer (K : Type u) [Field K] [NumberField K] {n : ℕ} (hn : 0 < n) :
    ∃ s : IdeleClasses K → IdeleClasses K, Continuous s ∧
      ∀ d, d / s (d ^ n) ∈ (IdeleAbsoluteValue.ideleClass K).toMonoidHom.ker := by
  let m := Module.finrank ℚ K
  let a := IdeleAbsoluteValue.ideleClass K
  refine ⟨fun d => ideleClassMap K (PositiveRealIdeles.full K (rootHom m (rootHom n (a d)))),
    (ideleClassMap K).continuous.comp ((PositiveRealIdeles.full K).continuous.comp
      ((continuous_root m).comp ((continuous_root n).comp a.continuous))), fun d => ?_⟩
  change a (d / _) = 1
  dsimp only
  rw [map_div, map_pow, rootHom_pow (Nat.ne_of_gt hn)]
  apply div_eq_one.mpr
  rw [show a = IdeleAbsoluteValue.ideleClass K from rfl, IdeleAbsoluteValue.ideleClass_class,
    PositiveRealIdeles.absoluteValue_full, pow_rootHom (Nat.ne_of_gt Module.finrank_pos)]

set_option maxHeartbeats 600000 in
theorem isClosed_class_extensions {F : Type u} [Field F] [NumberField F]
    (E : IntermediateField F (AlgebraicClosure F)) [NumberField E] [IsGalois F E]
    {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    (i : X →ₗ[ℤ] Y) (B : Gal(AlgebraicClosure F/F) →* Module.End ℤ Y)
    {n : ℕ} (hn : 0 < n) (hr : ∀ y, ∃ x, i x = n • y) :
    IsClosed (extensions (D := IdeleClasses E) i B (classAction E) : Set (X → IdeleClasses E)) := by
  have := t2_ideleClasses E
  obtain ⟨s, hs, h⟩ := exists_normalizer E hn
  have hc : ∀ g, Continuous (classAction E g) :=
    fun g => (Langlands.Global.AdelicFunctoriality.ideleClassEquiv
      (g.restrictNormal E).toRingEquiv).continuous
  exact isClosed_extensions (D := IdeleClasses E) i B (classAction E) hc hr
    (IdeleAbsoluteValue.ideleClass E).toMonoidHom.ker (isCompact_ker_ideleClass E) s hs h

end Langlands.Endoscopy.Rigid.Global.GeometricAdeles
