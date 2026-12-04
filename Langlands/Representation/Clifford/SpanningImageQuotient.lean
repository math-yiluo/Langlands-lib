import Langlands.Representation.Clifford.CoatomQuotient

/-! # Quotients and scalar actions from translates of a restricted image -/

noncomputable section

namespace Langlands.Clifford

open Representation

universe uG uV uW

variable {G : Type uG} [Group G] {V : Type uV} {W : Type uW}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V}
  (f : W →ₗ[ℂ] V)

/-- If the ambient translates of the image span a nonzero finitely
generated representation, an irreducible quotient of that representation
receives a nonzero composite from the source. -/
theorem exists_irreducible_quotient_of_spanning_image [Nontrivial V]
    [Module.Finite (MonoidAlgebra ℂ G) ρ.asModule]
    (hspan : Submodule.span ℂ (Set.range fun p : G × W => ρ p.1 (f p.2)) = ⊤) :
    ∃ M : Subrepresentation ρ, M.quotient.IsIrreducible ∧
      ∃ w, quotientIntertwining M (f w) ≠ 0 := by
  have hco : IsCoatomic (Subrepresentation ρ) :=
    (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).isCoatomic_iff.mpr inferInstance
  have hbt : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hmem : v ∈ (⊥ : Subrepresentation ρ) := h.symm ▸ Submodule.mem_top
    exact hv hmem
  obtain ⟨M, hM, -⟩ := (hco.eq_top_or_exists_le_coatom (⊥ : Subrepresentation ρ)).resolve_left hbt
  refine ⟨M, isIrreducible_quotient_of_isCoatom M hM, ?_⟩
  by_contra! h
  have hMspan : Submodule.span ℂ (Set.range fun p : G × W => ρ p.1 (f p.2)) ≤ M.toSubmodule := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨g, w⟩, rfl⟩
    apply M.apply_mem_toSubmodule g
    exact (Submodule.Quotient.mk_eq_zero M.toSubmodule).mp (h w)
  rw [hspan] at hMspan
  exact hM.1 (top_unique hMspan)

/-- A nonzero ambient intertwiner has nonzero composite with a map whose
image generates the ambient representation. -/
theorem comp_ne_zero_of_spanning_image
    {X : Type*} [AddCommGroup X] [Module ℂ X]
    {ξ : Representation ℂ G X} (q : IntertwiningMap ρ ξ) (hq : q ≠ 0)
    (hspan : Submodule.span ℂ (Set.range fun p : G × W => ρ p.1 (f p.2)) = ⊤) :
    q.toLinearMap.comp f ≠ 0 := by
  intro h
  have hle : Submodule.span ℂ (Set.range fun p : G × W => ρ p.1 (f p.2)) ≤
      q.toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, w⟩, rfl⟩
    have hw : q (f w) = 0 := LinearMap.congr_fun h w
    change q (ρ g (f w)) = 0
    rw [q.isIntertwining, hw, map_zero]
  rw [hspan, top_le_iff] at hle
  apply hq
  apply Representation.IntertwiningMap.ext
  exact LinearMap.ker_eq_top.mp hle

/-- The scalar of a central operator is determined on any family whose
translates span the representation. -/
theorem smul_of_central_of_spanning_image (z : Subgroup.center G) (a : ℂ)
    (hspan : Submodule.span ℂ (Set.range fun p : G × W => ρ p.1 (f p.2)) = ⊤)
    (ha : ∀ w, ρ z (f w) = a • f w) (v : V) :
    ρ z v = a • v := by
  have hle : Submodule.span ℂ (Set.range fun p : G × W => ρ p.1 (f p.2)) ≤
      (ρ z - a • LinearMap.id).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, w⟩, rfl⟩
    change ρ z (ρ g (f w)) - a • ρ g (f w) = 0
    rw [← Module.End.mul_apply, ← map_mul, (Subgroup.mem_center_iff.mp z.property g).symm,
      map_mul, Module.End.mul_apply, ha, map_smul, sub_self]
  rw [hspan] at hle
  exact sub_eq_zero.mp (hle (Submodule.mem_top (x := v)))

end Langlands.Clifford
