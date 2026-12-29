import Langlands.Representation.Classification.HeadDetectingCount
import Langlands.Representation.Filtration.IrreducibleMultiplicityProof
import Langlands.Representation.Filtration.MultiplicityAdditivityProof

/-! # A Hom bound for the Jacquet modules of the rectangle products -/

noncomputable section

namespace Langlands.Endoscopy.CoTempered.MixedOperators.RectangleHom

universe u v w t r s

variable {H : Type u} [Group H] {D : Rep.{v} ℂ H} {J : Rep.{w} ℂ H}

/-- When an irreducible with scalar endomorphisms occurs at most once, any
nonzero map from it into the ambient representation spans the Hom space. -/
theorem scalar_multiple (hD : Representation.IsIrreducible D.ρ)
    (hscalar : ∀ T : D.ρ.IntertwiningMap D.ρ, ∃ c : ℂ, ∀ x, T x = c • x)
    {m : ℕ} (hm : HasJordanHolderMultiplicity J D m) (hm₁ : m ≤ 1)
    (q : D.ρ.IntertwiningMap J.ρ) (hq : q ≠ 0) (f : D.ρ.IntertwiningMap J.ρ) :
    ∃ c : ℂ, f = c • q := by
  let : Representation.IsIrreducible D.ρ := hD
  have hi := (Representation.IsIrreducible.injective_or_eq_zero q).resolve_right hq
  let W := LinearMap.range q.toLinearMap
  have hW : ∀ g, W ≤ W.comap (J.ρ g) := by
    rintro g _ ⟨x, rfl⟩
    exact ⟨D.ρ g x, q.isIntertwining _ _ g x⟩
  let Q : Rep.{w} ℂ H := Rep.of (J.ρ.quotient W hW)
  let p : J.ρ.IntertwiningMap Q.ρ :=
    { toLinearMap := W.mkQ, isIntertwining' := fun _ => rfl }
  obtain ⟨a, b, ha, hb, hab⟩ :=
    jordanHolderShortExactDecomposition ℂ H D J Q D q p hi W.mkQ_surjective
      (Submodule.ker_mkQ W).symm m hm
  have one : HasJordanHolderMultiplicity D D 1 :=
    (irreducibleMultiplicity.2 ℂ H D D hD 1).2
      (.inl ⟨⟨Representation.Equiv.refl _⟩, rfl⟩)
  have ha₁ : 1 ≤ a := jordanHolderInjectiveMonotonicity ℂ H D D D
    (Representation.IntertwiningMap.id _) Function.injective_id 1 a one ha
  have hzero : p.comp f = 0 := by
    rcases Representation.IsIrreducible.injective_or_eq_zero (p.comp f) with hinj | hz
    · have hb₁ := jordanHolderInjectiveMonotonicity ℂ H D Q D
        (p.comp f) hinj 1 b one hb
      omega
    · exact hz
  have hr (x : D) : ∃ y : D, q y = f x := by
    change f x ∈ W
    rw [← Submodule.ker_mkQ W]
    change (p.comp f) x = 0
    rw [hzero]
    rfl
  choose g hg using hr
  let T : D.ρ.IntertwiningMap D.ρ :=
    { toFun := g
      map_add' := fun x y => hi (by simp only [map_add, hg])
      map_smul' := fun c x => hi (by simp only [map_smul, hg, RingHom.id_apply])
      isIntertwining' := fun h => LinearMap.ext fun x => hi (by
        change q (g (D.ρ h x)) = q (D.ρ h (g x))
        rw [hg, q.isIntertwining, hg, f.isIntertwining]) }
  obtain ⟨c, hc⟩ := hscalar T
  refine ⟨c, Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_)⟩
  change f x = c • q x
  have he : g x = c • x := hc x
  rw [← hg, he, map_smul]

/-- The same bound in any linearly identified Hom space, including that of
second adjointness. -/
theorem of_adjoint {G : Type t} [Group G] {A : Rep.{r} ℂ G} {B : Rep.{s} ℂ G}
    (E : (A.ρ.IntertwiningMap B.ρ) ≃ₗ[ℂ] (D.ρ.IntertwiningMap J.ρ))
    (hD : Representation.IsIrreducible D.ρ)
    (hscalar : ∀ T : D.ρ.IntertwiningMap D.ρ, ∃ c : ℂ, ∀ x, T x = c • x)
    {m : ℕ} (hm : HasJordanHolderMultiplicity J D m) (hm₁ : m ≤ 1)
    (q : A.ρ.IntertwiningMap B.ρ) (hq : q ≠ 0) (f : A.ρ.IntertwiningMap B.ρ) :
    ∃ c : ℂ, f = c • q := by
  obtain ⟨c, hc⟩ := scalar_multiple hD hscalar hm hm₁ (E q)
    ((LinearEquiv.map_ne_zero_iff E).2 hq) (E f)
  exact ⟨c, E.injective (by rw [map_smul, hc])⟩

end Langlands.Endoscopy.CoTempered.MixedOperators.RectangleHom
