import Langlands.Representation.Jacquet.GroupHomTransport

/-! # Normalized Jacquet maps on a restricted tensor action -/

noncomputable section

namespace Langlands.Jacquet

open Representation

universe uR uG uH uV uW uX

variable {R : Type uR} [CommRing R] {G : Type uG} [Group G] {H : Type uH} [Group H]
  {V : Type uV} {W : Type uW} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {ρ : Representation R G V} {σ : Representation R H W}
  (p : H →* G) (f : IntertwiningMap σ (ρ.comp p))
  {U M : Subgroup G} {U' M' : Subgroup H}
  (hU : U'.map p = U) (hM : M' ≤ M.comap p)
  (hMU : M ≤ Subgroup.normalizer U) (hMU' : M' ≤ Subgroup.normalizer U')
  (χ : M →* Rˣ)

/-- Take coinvariants of a restricted intertwiner, normalizing by the same
character on the two acting subgroups. -/
def relativeCharacterTwistedMap :
    IntertwiningMap
      (characterTwistedAction σ U' M' hMU' (χ.comp (subgroupActionHom p M' M hM)))
      ((characterTwistedAction ρ U M hMU χ).comp (subgroupActionHom p M' M hM)) :=
  (characterTwistedActionCompEquiv p ρ U' U M' M hM hU hMU' hMU χ).toIntertwiningMap.comp
    (characterTwistedMap U' M' hMU' (χ.comp (subgroupActionHom p M' M hM)) f)

@[simp]
theorem relativeCharacterTwistedMap_mk (w : W) :
    relativeCharacterTwistedMap p f hU hM hMU hMU' χ (mk σ U' w) = mk ρ U (f w) := rfl

omit p f hU hM hMU' in
/-- If the translates of an image span the ambient representation, their
normalized images span its Jacquet quotient. The nonzero normalizing
scalars do not change the span. -/
theorem span_normalizedJacquet_translate_range_eq_top
    (L : W →ₗ[R] V)
    {X : Type uX} [AddCommGroup X] [Module R X]
    (E : X →ₗ[R] Coinvariants ρ U)
    (q : W →ₗ[R] X) (hEq : ∀ w, E (q w) = mk ρ U (L w))
    (hSpan : Submodule.span R (Set.range fun t : M × W => ρ t.1 (L t.2)) = ⊤) :
    Submodule.span R
      (Set.range fun t : M × X => characterTwistedAction ρ U M hMU χ t.1 (E t.2)) = ⊤ := by
  let S := Submodule.span R
    (Set.range fun t : M × X => characterTwistedAction ρ U M hMU χ t.1 (E t.2))
  have hpre : Submodule.span R (Set.range fun t : M × W => ρ t.1 (L t.2)) ≤
      S.comap (mk ρ U) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨m, w⟩, rfl⟩
    have h : characterTwistedAction ρ U M hMU χ m (E (q w)) ∈ S :=
      Submodule.subset_span ⟨(m, q w), rfl⟩
    rw [hEq, characterTwistedAction_mk] at h
    change mk ρ U (ρ m (L w)) ∈ S
    have hm := S.smul_mem (↑((χ m)⁻¹) : R) h
    rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at hm
  rw [hSpan] at hpre
  apply top_unique
  intro y _
  obtain ⟨v, rfl⟩ := mk_surjective ρ U y
  exact hpre Submodule.mem_top

end Langlands.Jacquet
