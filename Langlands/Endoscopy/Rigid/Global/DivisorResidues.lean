import Langlands.Endoscopy.Rigid.Global.CocharacterSum

/-! # Reduction of rigid cocharacter divisors modulo the inner lattice -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open CocharacterData

universe u v w t

variable {Γ : Type u} [Group Γ] {Y : Type t} [AddCommGroup Y]
  {V : Type v} {X : Type w} [MulAction Γ X]
  (P : PlaceSystem Γ V X) (C : CocharacterData Γ Y)

namespace CocharacterData

theorem fullAugmentation_le_inner : C.fullAugmentation ≤ C.inner := by
  apply Submodule.span_le.mpr
  rintro _ ⟨σ, y, hy, rfl⟩
  exact C.inner.sub_mem (C.stable σ y hy) hy

/-- Reduction modulo the inner lattice after global augmentation. -/
def reduceFull : (Y ⧸ C.fullAugmentation) →ₗ[ℤ] (Y ⧸ C.inner) :=
  C.fullAugmentation.mapQ C.inner LinearMap.id (fun _ h => C.fullAugmentation_le_inner h)

/-- Reduction modulo the inner lattice after stabilizer augmentation. -/
def reduceLocal (a : X) : C.LocalPlus a →ₗ[ℤ] (Y ⧸ C.inner) :=
  C.reduceFull.comp (C.toFull a)

@[simp] theorem reduceLocal_mk (a : X) (y : Y) :
    C.reduceLocal a ((C.augmentationAt a).mkQ y) = C.inner.mkQ y := rfl

theorem reduceLocal_class {D : Set X} {a : X} (ha : IsSeparated Γ D a)
    (r : Transporters Γ a) (f : X →₀ Y) (hf : f ∈ C.numerator D) :
    C.reduceLocal a (C.localize D r (C.divisorClass D f hf)) = C.inner.mkQ (f a) := by
  classical
  rw [C.localize_class, map_sum, Finset.sum_eq_single a]
  · rw [C.term_self, C.reduceLocal_mk]
  · intro x _ hx
    by_cases h : ∃ σ : Γ, σ • x = a
    · obtain ⟨σ, hσ⟩ := h
      have hy := hf.2 x (fun hd => hx (ha x hd σ hσ))
      rw [C.term_of_hit r hσ hy, C.reduceLocal_mk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact C.stable σ _ hy
    · rw [C.term_of_miss r h, map_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.mp h, map_zero, map_zero]

end CocharacterData

namespace PlaceSystem

/-- The finitely supported family of residues of the orbit sums. -/
def residues : C.PlusTor P.chosen →ₗ[ℤ] (V →₀ (Y ⧸ C.inner)) where
  toFun x := Finsupp.ofSupportFinite (fun v =>
    C.reduceLocal (P.dot v) (P.localizations C x v).val) (by
      obtain ⟨S, hS⟩ := P.localizeTor_support C x
      refine S.finite_toSet.subset fun v hv => (hS v).resolve_right fun h => hv ?_
      change C.reduceLocal (P.dot v) (C.localizeTor P.chosen (P.dot v) x).val = 0
      rw [h, Submodule.coe_zero, map_zero])
  map_add' x y := by
    ext v
    change C.reduceLocal (P.dot v) (P.localizations C (x + y) v).val =
      C.reduceLocal (P.dot v) (P.localizations C x v).val +
      C.reduceLocal (P.dot v) (P.localizations C y v).val
    rw [map_add]
    exact map_add (C.reduceLocal (P.dot v)) (P.localizations C x v).val
      (P.localizations C y v).val
  map_smul' n x := by
    ext v
    change C.reduceLocal (P.dot v) (P.localizations C (n • x) v).val =
      n • C.reduceLocal (P.dot v) (P.localizations C x v).val
    rw [map_smul]
    exact map_smul (C.reduceLocal (P.dot v)) n (P.localizations C x v).val

theorem residues_apply (x : C.PlusTor P.chosen) (v : V) :
    P.residues C x v = C.reduceLocal (P.dot v) (C.localizeTor P.chosen (P.dot v) x).val := rfl

theorem residues_class (f : X →₀ Y) (hf : f ∈ C.numerator P.chosen)
    (ht : C.divisorClass P.chosen f hf ∈ Submodule.torsion ℤ (C.plus P.chosen)) (v : V) :
    P.residues C ⟨C.divisorClass P.chosen f hf, ht⟩ v = C.inner.mkQ (f (P.dot v)) :=
  C.reduceLocal_class (P.separated v) (Transporters.choose Γ _) f hf

theorem degree_residues (x : C.PlusTor P.chosen) : degree (P.residues C x) = 0 := by
  classical
  let S := (P.localizations C x).support
  have hs (v : V) (hv : v ∉ S) : P.localizations C x v = 0 := DFinsupp.notMem_support_iff.mp hv
  have hr (v : V) (hv : v ∉ S) : P.residues C x v = 0 := by
    change C.reduceLocal (P.dot v) (P.localizations C x v).val = 0
    rw [hs v hv, Submodule.coe_zero, map_zero]
  have hsub : (P.residues C x).support ⊆ S := by
    intro v hv
    exact Classical.byContradiction fun hn => Finsupp.mem_support_iff.mp hv (hr v hn)
  have h := P.sumMap_eq C (P.localizations C x) S hs
  rw [P.sumMap_localizations, Submodule.coe_zero] at h
  have he := congrArg C.reduceFull h.symm
  rw [map_sum, map_zero] at he
  change ∑ v ∈ (P.residues C x).support, P.residues C x v = 0
  rw [Finset.sum_subset hsub (fun v _ hv => Finsupp.notMem_support_iff.mp hv)]
  exact he

end PlaceSystem
end Langlands.Endoscopy.Rigid.Global
