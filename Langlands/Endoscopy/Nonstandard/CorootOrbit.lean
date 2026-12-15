import Langlands.Endoscopy.Nonstandard.LatticeCoefficientAOne
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Simple coroot orbits and the corrected coefficient in Waldspurger §6.3 -/

noncomputable section

namespace Langlands.Endoscopy.Nonstandard

/-- Integral generation by the ambient simple coroots lying in the subset. -/
def SimpleCorootsSpan (D : BasedDatum) (S : Set D.I) : Prop :=
  Submodule.span ℤ (D.datum.coroot '' (D.simple ∩ S)) =
    Submodule.span ℤ (D.datum.coroot '' S)

variable {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ] [Finite Γ]
  {ρ : CommonAction ψ Γ}

/-- A based matching for a standard Levi pair, with a label for each simple orbit. -/
structure SimpleCorootMatching (M : LeviPair ρ) (Ω : Type*) where
  e : A.simple ≃ B.simple
  equivariant : ∀ (γ : Γ) (i j : A.simple), (ρ.first γ).indexEquiv i = j.val →
    (ρ.second γ).indexEquiv (e i) = (e j).val
  orbit : A.simple → Ω
  onto : Function.Surjective orbit
  sameOrbit : ∀ i j, orbit i = orbit j ↔ ∃ γ : Γ, (ρ.first γ).indexEquiv i = j.val
  L : Set Ω
  levi₁ : ∀ i : A.simple, i.val ∈ M.first ↔ orbit i ∈ L
  levi₂ : ∀ i : A.simple, (e i).val ∈ M.second ↔ orbit i ∈ L
  b : Ω → ℚ
  positive : ∀ u, 0 < b u
  scale : ∀ i : A.simple, ψ.push (ratMap A.Y (A.datum.coroot i)) =
    b (orbit i) • ratMap B.Y (B.datum.coroot (e i))
  fullSpan₁ : SimpleCorootsSpan A Set.univ
  fullSpan₂ : SimpleCorootsSpan B Set.univ
  leviSpan₁ : SimpleCorootsSpan A M.first
  leviSpan₂ : SimpleCorootsSpan B M.second

namespace LeviPair

variable (M : LeviPair ρ)

/-- Rational action differences in the second space, together with the Levi directions. -/
def relations : Submodule ℚ B.YQ :=
  Submodule.span ℚ {z | ∃ (γ : Γ) (y : B.YQ),
    z = y - (ρ.second γ).coweightEquiv.symm.baseChange ℤ ℚ _ _ y} ⊔
  Submodule.span ℚ (B.coroots M.second)

/-- Image of the first integral coroot lattice after transport to the second space. -/
def S₁ : AddSubgroup (B.YQ ⧸ M.relations) :=
  (Submodule.span ℤ (A.datum.coroot '' Set.univ)).toAddSubgroup.map
    (M.relations.mkQ.toAddMonoidHom.comp
      (ψ.push.toLinearMap.toAddMonoidHom.comp (ratMap A.Y).toAddMonoidHom))

/-- Image of the second integral coroot lattice in the same quotient. -/
def S₂ : AddSubgroup (B.YQ ⧸ M.relations) :=
  (Submodule.span ℤ (B.datum.coroot '' Set.univ)).toAddSubgroup.map
    (M.relations.mkQ.toAddMonoidHom.comp (ratMap B.Y).toAddMonoidHom)

end LeviPair

open scoped Classical

/-- The two orbit products for the integral fixed lattices in the corrected order. -/
def FixedOrbitIndexStatement {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} {M : LeviPair ρ}
    {Ω : Type*} [Fintype Ω] (m : SimpleCorootMatching M Ω) : Prop :=
  ρ.index Set.univ Set.univ = (∏ u : Ω, m.b u) ∧
  ρ.index M.first M.second = (∏ u : m.L, m.b u)

/-- The inverse index of the images in rational coinvariants modulo the Levi. -/
def QuotientOrbitIndexStatement {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} {M : LeviPair ρ}
    {Ω : Type*} [Fintype Ω] (m : SimpleCorootMatching M Ω) : Prop :=
  M.S₁.Commensurable M.S₂ ∧
  (relativeIndex M.S₁ M.S₂)⁻¹ = ∏ u : ↥(m.Lᶜ), m.b u

/-- The lattice calculation for (21), including the identification with the fixed-lattice ratio. -/
def CorootOrbitStatement {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} {M : LeviPair ρ}
    {Ω : Type*} [Fintype Ω] (m : SimpleCorootMatching M Ω) : Prop :=
  FixedOrbitIndexStatement m ∧ QuotientOrbitIndexStatement m ∧
  (relativeIndex M.S₁ M.S₂)⁻¹ = ρ.coefficient M

namespace AOne

/-- Positive scalar with non-nested integral lattices. -/
def twoThirds : Isogeny based based := Isogeny.homothety based (Units.mk0 (2 / 3) (by norm_num))

private theorem fullSpan : SimpleCorootsSpan based Set.univ := by
  have top : Submodule.span ℤ (based.datum.coroot '' (based.simple ∩ Set.univ)) = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro x
    have h : (1 : ℤ) ∈ Submodule.span ℤ (datum.coroot '' (based.simple ∩ Set.univ)) :=
      Submodule.subset_span ⟨true, ⟨Finset.mem_singleton_self true, Set.mem_univ _⟩, rfl⟩
    change (x : ℤ) ∈ Submodule.span ℤ (datum.coroot '' (based.simple ∩ Set.univ))
    have hall (n : ℤ) : n ∈ Submodule.span ℤ (datum.coroot '' (based.simple ∩ Set.univ)) := by
      simpa only [zsmul_eq_mul, Int.cast_id, mul_one] using Submodule.smul_mem _ n h
    exact hall x
  apply le_antisymm (Submodule.span_mono (Set.image_mono Set.inter_subset_right))
  rw [top]
  exact le_top

/-- A single orbit, omitted by the torus Levi. -/
def orbitMatching : SimpleCorootMatching (torus twoThirds) Unit where
  e := Equiv.refl _
  equivariant _ _ _ h := h
  orbit _ := ()
  onto _ := ⟨⟨true, Finset.mem_singleton_self true⟩, rfl⟩
  sameOrbit i j := by
    have hi : i.val = true := Finset.mem_singleton.mp i.property
    have hj : j.val = true := Finset.mem_singleton.mp j.property
    exact ⟨fun _ => ⟨(), hi.trans hj.symm⟩, fun _ => rfl⟩
  L := ∅
  levi₁ _ := Iff.rfl
  levi₂ _ := Iff.rfl
  b _ := 2 / 3
  positive _ := by norm_num
  scale _ := rfl
  fullSpan₁ := fullSpan
  fullSpan₂ := fullSpan
  leviSpan₁ := by simp [SimpleCorootsSpan, torus]
  leviSpan₂ := by simp [SimpleCorootsSpan, torus]

/-- Numerical form of the specialization, conditional on the orbit calculation. -/
example (h : CorootOrbitStatement orbitMatching) :
    (action twoThirds).index Set.univ Set.univ = 2 / 3 ∧
    (action twoThirds).index (torus twoThirds).first (torus twoThirds).second = 1 ∧
    (relativeIndex (torus twoThirds).S₁ (torus twoThirds).S₂)⁻¹ = 2 / 3 ∧
    value twoThirds = 2 / 3 := by
  let : Unique ↥(orbitMatching.Lᶜ) :=
    ⟨⟨⟨(), fun h => h⟩⟩, fun _ => Subsingleton.elim _ _⟩
  let : IsEmpty orbitMatching.L := ⟨fun i => i.property⟩
  have hq : (relativeIndex (torus twoThirds).S₁ (torus twoThirds).S₂)⁻¹ = 2 / 3 :=
    h.2.1.2.trans (Fintype.prod_unique _)
  exact ⟨h.1.1.trans (Fintype.prod_unique _), h.1.2.trans (Fintype.prod_empty _),
    hq, h.2.2.symm.trans hq⟩

end AOne
end Langlands.Endoscopy.Nonstandard
