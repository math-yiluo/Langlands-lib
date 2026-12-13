import Langlands.BaseChange.Unitary.PrincipalSeriesElementaryReflections
import Langlands.BaseChange.Unitary.PrincipalSeriesSphericalInduction

/-! # Matrix support at an elementary left factor

See `PrincipalSeriesRadicalSupport.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

namespace PrincipalSeries.BorelData

variable {G : Type*} [Group G] [TopologicalSpace G] {B : BorelData G}

/-- The product formula on radicals, including its compact level condition. -/
def HasRadicalProduct (n n' s : B.WeylRepresentative) : Prop :=
  ∃ e : B.intertwiningRadical n' × B.intertwiningRadical s ≃ₜ B.intertwiningRadical n,
    (∀ p, (e p : G) = (s.element : G) * p.1 * (s.element : G)⁻¹ * p.2) ∧
    (∀ p, (e p : G) ∈ B.level.subgroup ↔
      ((p.1 : G) ∈ B.level.subgroup ∧ (p.2 : G) ∈ B.level.subgroup))

/-- A representative for which the two subgroup inclusions suffice for factorization. -/
def FactorsRadical (s : B.WeylRepresentative) : Prop :=
  ∀ n n' : B.WeylRepresentative, n.element = s.element * n'.element →
    (∀ c ∈ B.intertwiningRadical s, (n.element : G)⁻¹ * c * n.element ∈ B.opposite) →
    (∀ y ∈ B.intertwiningRadical n', (s.element : G) * y * (s.element : G)⁻¹ ∈ B.borel.U) →
    HasRadicalProduct n n' s

end PrincipalSeries.BorelData

namespace SimilitudeModel

open GeneralLinear PrincipalSeries PrincipalSeries.BorelData

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] {C : SimilitudeModel S n}
  {σ τ ρ : C.unitary.W → Equiv.Perm (Fin n)}

/-- A nonzero off-diagonal entry in the radical of a permutation is an inversion
of the inverse permutation. -/
theorem reverses_of_mem_intertwiningRadical (hσ : C.IsMirrorFamily σ) {u : C.G}
    (hu : u ∈ C.principalSeriesBorel.intertwiningRadical (C.permRepresentative hσ))
    {w : C.unitary.W} {i j : Fin n} (hne : i ≠ j) (h : (C.toPi u w).val i j ≠ 0) :
    i < j ∧ C.Reverses σ⁻¹ (w,i,j) := by
  obtain ⟨hu, hz⟩ := (C.mem_intertwiningRadical_perm hσ u).mp hu
  have hw := (mem_upperUnipotent_iff _ _ _).mp (C.toPi_mem_upperUnipotent hu w)
  refine ⟨lt_of_not_ge (fun hji => h (hw.1 _ _ (lt_of_le_of_ne hji hne.symm))), ?_⟩
  change (σ w)⁻¹ j < (σ w)⁻¹ i
  apply lt_of_not_ge
  intro hle
  have hv := hz w _ _ (lt_of_le_of_ne hle (((σ w)⁻¹).injective.ne hne))
  exact h (by simpa using hv)

variable [LinearOrder C.unitary.W] {e : C.MatrixEntry}

private theorem left_radical_le (he : C.IsElementaryEntry e) (hσ : C.IsMirrorFamily σ)
    (hτ : C.IsMirrorFamily τ) (hs : τ = C.entryReflectionFamily e) (hx : C.Reverses σ⁻¹ e) :
    C.principalSeriesBorel.intertwiningRadical (C.permRepresentative hτ) ≤
      C.principalSeriesBorel.intertwiningRadical (C.permRepresentative hσ) := by
  intro u hu
  rw [C.mem_intertwiningRadical_perm hσ]
  refine ⟨hu.1, fun w i j hij => ?_⟩
  by_contra h
  obtain ⟨hlt, hr⟩ := reverses_of_mem_intertwiningRadical hτ hu ((σ w).injective.ne hij.ne) h
  have hinv : τ⁻¹ = C.entryReflectionFamily e := by
    subst τ
    exact funext he.inv_reflection
  rw [hinv] at hr
  have hv := (he.reversed_pairs hlt hr).2 _ (IsMirrorFamily.inv C hσ) hx
  change (σ w)⁻¹ (σ w j) < (σ w)⁻¹ (σ w i) at hv
  exact hij.not_gt (by simpa using hv)

private theorem right_radical_conj (he : C.IsElementaryEntry e)
    (hτ : C.IsMirrorFamily τ) (hρ : C.IsMirrorFamily ρ) (hs : τ = C.entryReflectionFamily e)
    (hx : C.Reverses (τ * ρ)⁻¹ e) {u : C.G}
    (hu : u ∈ C.principalSeriesBorel.intertwiningRadical (C.permRepresentative hρ)) :
    C.permElement hτ * u * (C.permElement hτ)⁻¹ ∈ C.N := by
  rw [C.mem_N_iff_toPi_mem_piUpper]
  refine (Subgroup.mem_pi _).mpr fun w _ => ?_
  rw [mem_upperUnipotent_iff]
  have hw := (mem_upperUnipotent_iff _ _ _).mp (C.toPi_mem_upperUnipotent hu.1 w)
  constructor
  · intro i j hji
    rw [C.toPi_permElement_conj_entry' hτ]
    by_contra h
    obtain ⟨hlt, hr⟩ := reverses_of_mem_intertwiningRadical hρ hu
      (((τ w)⁻¹).injective.ne hji.ne') h
    have hinv : τ⁻¹ = C.entryReflectionFamily e := by rw [hs]; exact funext he.inv_reflection
    have hv : C.Reverses (C.entryReflectionFamily e) (w,j,i) := by rw [← hinv]; exact hlt
    have hg := (he.reversed_pairs hji hv).2 _ (IsMirrorFamily.inv C (IsMirrorFamily.mul C hτ hρ)) hx
    rw [mul_inv_rev] at hg
    exact (show (ρ w)⁻¹ ((τ w)⁻¹ j) < (ρ w)⁻¹ ((τ w)⁻¹ i) from hr).not_gt hg
  · intro i
    rw [C.toPi_permElement_conj_entry' hτ]
    exact hw.2 _

/-- The endpoint criterion for a left descent implies both support inclusions
needed for the product formula. -/
theorem IsElementaryEntry.radicalProduct (he : C.IsElementaryEntry e)
    (hτ : C.IsMirrorFamily τ) (hρ : C.IsMirrorFamily ρ) (hs : τ = C.entryReflectionFamily e)
    (hx : C.Reverses (τ * ρ)⁻¹ e) (hfac : FactorsRadical (C.permRepresentative hτ)) :
    HasRadicalProduct (C.permRepresentative (IsMirrorFamily.mul C hτ hρ))
      (C.permRepresentative hρ) (C.permRepresentative hτ) := by
  refine hfac _ _ (Subtype.ext (C.permElement_mul hτ hρ)) ?_ ?_
  · intro u hu
    exact ((mem_intertwiningRadical_iff' _ u).mp
      (left_radical_le he (IsMirrorFamily.mul C hτ hρ) hτ hs hx hu)).2
  · intro u hu
    exact right_radical_conj he hτ hρ hs hx hu

end SimilitudeModel
end Langlands.BaseChange.Unitary
