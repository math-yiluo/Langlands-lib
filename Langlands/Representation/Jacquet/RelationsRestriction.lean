import Langlands.Representation.Jacquet.LocalizationExactnessProof

/-! # Restricting coinvariant relations to invariant subspaces

Let `U` be a limit of compact subgroups of a topological group `H` and `ρ` a smooth complex
representation of `H` on `W`. For invariant subspaces `A` and `C` of `W`, a vector of `A` that is a
`U`-relation of `W` modulo `C` is already a `U`-relation of `A` modulo `A ∩ C`. This is the left
exactness of `U`-coinvariants applied to the injection `A / (A ∩ C) → W / C`. -/

namespace Langlands.Jacquet.Localization

universe uH uW

variable {H : Type uH} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]

omit [IsTopologicalGroup H] in
/-- A quotient of a smooth representation is smooth. -/
theorem isSmooth_quotient (ρ : Representation ℂ H W) (hρ : IsSmooth ρ) (C : Submodule ℂ W)
    (hC : ∀ h, C ≤ C.comap (ρ h)) : IsSmooth (ρ.quotient C hC) := by
  intro x
  obtain ⟨v, rfl⟩ := C.mkQ_surjective x
  obtain ⟨K, hK⟩ := hρ v
  refine ⟨K, fun k => ?_⟩
  change C.mkQ (ρ k v) = C.mkQ v
  rw [show ρ k v = v from hK k]

/-- **Restriction of relations.** If `y ∈ A` lies in `C + R_U(W)`, then `y` lies in
`(A ∩ C) + R_U(A)`. -/
theorem mem_inf_sup_relations (U : Subgroup H) (hU : IsLimitOfCompactSubgroups U)
    (ρ : Representation ℂ H W) (hρ : IsSmooth ρ) (A C : Submodule ℂ W)
    (hA : ∀ h, A ≤ A.comap (ρ h)) (hC : ∀ h, C ≤ C.comap (ρ h)) {y : W} (hyA : y ∈ A)
    (hy : y ∈ C ⊔ relations ρ U 1) :
    y ∈ (A ⊓ C) ⊔ (relations (ρ.subrepresentation A hA) U 1).map A.subtype := by
  let ρA := ρ.subrepresentation A hA
  let C' : Submodule ℂ A := C.comap A.subtype
  have hC' : ∀ h, C' ≤ C'.comap (ρA h) := fun h x hx => hC h hx
  let Z := ρA.quotient C' hC'
  let Y := ρ.quotient C hC
  let i : Z.IntertwiningMap Y :=
    { toLinearMap := C'.mapQ C A.subtype (fun x hx => hx)
      isIntertwining' := by
        intro h
        ext x
        rfl }
  have hi : Function.Injective i := by
    intro x x' hxx
    obtain ⟨a, rfl⟩ := C'.mkQ_surjective x
    obtain ⟨a', rfl⟩ := C'.mkQ_surjective x'
    change C.mkQ (a : W) = C.mkQ (a' : W) at hxx
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hxx ⊢
    exact hxx
  let pY : ρ.IntertwiningMap Y :=
    { toLinearMap := C.mkQ
      isIntertwining' := fun _ => rfl }
  let pZ : ρA.IntertwiningMap Z :=
    { toLinearMap := C'.mkQ
      isIntertwining' := fun _ => rfl }
  have hinj := map_injective_of_smooth U hU 1 (IsLocallyConstant.const 1) ⊥ bot_le
    (isInvariant_one U ⊥ bot_le) i hi (isSmooth_quotient ρ hρ C hC)
  -- the class of `y` in `W / C` is a relation
  have hyY : C.mkQ y ∈ relations Y U 1 := by
    obtain ⟨c, hc, r, hr, rfl⟩ := Submodule.mem_sup.mp hy
    have hc0 : C.mkQ c = 0 := (Submodule.Quotient.mk_eq_zero C).mpr hc
    rw [map_add, hc0, zero_add, ← relations_map_of_surjective U 1 pY C.mkQ_surjective]
    exact ⟨r, hr, rfl⟩
  have hyZ : C'.mkQ ⟨y, hyA⟩ ∈ relations Z U 1 := by
    rw [← mk_eq_zero]
    apply hinj
    rw [map_zero, map_mk]
    exact (mk_eq_zero Y U 1 _).mpr hyY
  rw [← relations_map_of_surjective U 1 pZ C'.mkQ_surjective] at hyZ
  obtain ⟨r', hr', hr'y⟩ := hyZ
  have hdiff : (⟨y, hyA⟩ : A) - r' ∈ C' := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    change C'.mkQ ⟨y, hyA⟩ - C'.mkQ r' = 0
    rw [← hr'y]
    exact sub_self _
  have hy' : y = ((⟨y, hyA⟩ : A) - r' : A) + (r' : W) := by simp
  rw [hy']
  refine Submodule.add_mem_sup ⟨Submodule.coe_mem _, hdiff⟩ ⟨r', hr', rfl⟩

omit [TopologicalSpace H] [IsTopologicalGroup H] in
/-- A scalar action modulo `K`-relations transfers along an isomorphism of representations. -/
theorem exists_sub_mem_relations_of_iso {X Y : Rep.{uW} ℂ H} (e : X ≅ Y) (K : Subgroup H) (z : H)
    (h : ∃ κ : ℂ, ∀ x : X, X.ρ z x - κ • x ∈ relations X.ρ K 1) :
    ∃ κ : ℂ, ∀ y : Y, Y.ρ z y - κ • y ∈ relations Y.ρ K 1 := by
  obtain ⟨κ, hκ⟩ := h
  refine ⟨κ, fun y => ?_⟩
  have hsurj : Function.Surjective e.hom.hom := by
    intro y
    refine ⟨e.inv.hom y, ?_⟩
    simp
  obtain ⟨x, rfl⟩ := hsurj y
  rw [← relations_map_of_surjective K 1 e.hom.hom hsurj]
  refine ⟨_, hκ x, ?_⟩
  change e.hom.hom (X.ρ z x - κ • x) = _
  rw [map_sub, map_smul, Rep.hom_comm_apply]

omit [TopologicalSpace H] [IsTopologicalGroup H] in
/-- Relations for a subgroup pull back along a homomorphism hitting the subgroup from a
subgroup of the source. -/
theorem relations_le_relations_comp {H' : Type*} [Group H'] (e : H' →* H)
    (ρ : Representation ℂ H W) (K : Subgroup H) (K' : Subgroup H')
    (hK : ∀ k ∈ K, ∃ k' ∈ K', e k' = k) :
    relations ρ K 1 ≤ relations (ρ.comp e) K' 1 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨k, v⟩, rfl⟩
  obtain ⟨k', hk', hek⟩ := hK k k.2
  have h := sub_mem_relations (ρ.comp e) K' 1 ⟨k', hk'⟩ v
  simp only [MonoidHom.one_apply, Units.val_one, one_smul, MonoidHom.comp_apply] at h ⊢
  rw [hek] at h
  exact h

end Langlands.Jacquet.Localization
