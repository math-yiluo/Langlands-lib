import Langlands.Representation.Smooth.Definitions
import Mathlib.FieldTheory.Finiteness
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.Finiteness.Descent

/-! # Reflection of smoothness, admissibility and irreducibility along field extensions -/

noncomputable section

open scoped TensorProduct

namespace Langlands

variable {k L : Type*} [Field k] [Field L] [Algebra k L]
  {G V : Type*} [Group G] [AddCommGroup V] [Module k V]
  (π : Representation k G V)

set_option quotPrecheck false in
local notation "πL" => (Module.End.baseChangeHom k L V).toMonoidHom.comp π

/-- Smoothness descends because `v ↦ 1 ⊗ v` is equivariant and injective. -/
theorem isSmooth_of_fieldExtension [TopologicalSpace G] (hL : IsSmooth πL) : IsSmooth π := by
  intro v
  obtain ⟨J, hJ⟩ := hL ((1 : L) ⊗ₜ[k] v)
  refine ⟨J, (Representation.mem_invariants _ _).mpr fun g => ?_⟩
  exact (Module.Flat.tensorProduct_mk_injective (R := k) (S := L) (M := V))
    ((Representation.mem_invariants _ _).mp hJ g)

/-- An admissible scalar extension has an admissible model over the original field. -/
theorem isAdmissible_of_fieldExtension [TopologicalSpace G] (hL : IsAdmissible πL) :
    IsAdmissible π := by
  refine ⟨isSmooth_of_fieldExtension π hL.1, fun J => ?_⟩
  let W := fixedVectors π J.toSubgroup
  let WL := fixedVectors πL J.toSubgroup
  have hle : W.baseChange L ≤ WL := by
    rw [Submodule.baseChange_eq_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (Representation.mem_invariants _ _).mpr fun g => by
      change (1 : L) ⊗ₜ[k] π g v = 1 ⊗ₜ[k] v
      exact congrArg ((1 : L) ⊗ₜ[k] ·) ((Representation.mem_invariants _ _).mp hv g)
  let f := (W.subtype.baseChange L).codRestrict WL fun x =>
    hle (LinearMap.mem_range_self _ x)
  have hf : Function.Injective f := by
    intro x y h
    apply Module.Flat.lTensor_preserves_injective_linearMap
      (M := L) W.subtype W.injective_subtype
    exact congrArg Subtype.val h
  let : Module.Finite L WL := hL.2 J
  let : IsNoetherian L WL := isNoetherian_of_isNoetherianRing_of_finite L WL
  let : Module.Finite L (L ⊗[k] W) := Module.Finite.of_injective f hf
  exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat L

/-- Irreducibility descends along a field extension. -/
theorem isIrreducible_of_fieldExtension (hL : Representation.IsIrreducible πL) : π.IsIrreducible := by
  let lift : Subrepresentation π → Subrepresentation πL := fun U =>
    ⟨U.toSubmodule.baseChange L, fun g => by
      change U.toSubmodule.baseChange L ≤ (U.toSubmodule.baseChange L).comap (πL g)
      conv_lhs => rw [Submodule.baseChange_eq_span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨v, hv, rfl⟩
      exact Submodule.tmul_mem_baseChange_of_mem 1 (U.apply_mem_toSubmodule g hv)⟩
  have hbot : lift ⊥ = ⊥ := Subrepresentation.ext (Submodule.baseChange_bot L)
  have htop : lift ⊤ = ⊤ := Subrepresentation.ext (Submodule.baseChange_top L)
  let : Representation.IsIrreducible πL := hL
  let : Nontrivial (Subrepresentation π) := ⟨⊥, ⊤, fun he => by
    apply (bot_ne_top : (⊥ : Subrepresentation πL) ≠ ⊤)
    rw [← hbot, ← htop, he]⟩
  refine ⟨fun U => ?_⟩
  rcases hL.eq_bot_or_eq_top (lift U) with hU | hU
  · left
    rw [← hbot] at hU
    exact Subrepresentation.ext (Submodule.baseChange_injective
      (congrArg Subrepresentation.toSubmodule hU))
  · right
    rw [← htop] at hU
    exact Subrepresentation.ext (Submodule.baseChange_injective
      (congrArg Subrepresentation.toSubmodule hU))

/-- In a tower of fields, irreducibility over the top field implies irreducibility
of the model over the intermediate field. -/
theorem isIrreducible_baseChange_of_tower {Ω : Type*} [Field Ω] [Algebra k Ω]
    [Algebra L Ω] [IsScalarTower k L Ω]
    (hΩ : Representation.IsIrreducible ((Module.End.baseChangeHom k Ω V).toMonoidHom.comp π)) :
    Representation.IsIrreducible πL := by
  let πΩ : Representation Ω G (Ω ⊗[k] V) :=
    (Module.End.baseChangeHom k Ω V).toMonoidHom.comp π
  let πLΩ : Representation Ω G (Ω ⊗[L] (L ⊗[k] V)) :=
    (Module.End.baseChangeHom L Ω (L ⊗[k] V)).toMonoidHom.comp πL
  let e : πLΩ.Equiv πΩ := Representation.Equiv.mk
    (TensorProduct.AlgebraTensorModule.cancelBaseChange k L Ω Ω V) (fun g => by
      apply TensorProduct.AlgebraTensorModule.ext
      intro a x
      induction x using TensorProduct.inductionOn with
      | tmul b v => rfl
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy])
  have hLΩ : πLΩ.IsIrreducible := by
    rw [Representation.irreducible_iff_isSimpleModule_asModule] at hΩ ⊢
    exact (LinearMap.isSimpleModule_iff_of_bijective
      (Representation.IntertwiningMap.equivLinearMapAsModule _ _ e.toIntertwiningMap)
      e.bijective).mpr hΩ
  exact isIrreducible_of_fieldExtension πL hLΩ

end Langlands
