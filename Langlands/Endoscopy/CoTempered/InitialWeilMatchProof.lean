import Langlands.Endoscopy.CoTempered.InitialWeilMatch

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Langlands.VirtualRepresentation.Weil ExactCoefficients
open Langlands.FiniteRepresentation
open scoped Classical

universe u w
variable {G : Type u} [Group G] [TopologicalSpace G] {m n : ℕ}
  {ρ : G →* ComplexGL m} {τ : G →* ComplexGL n}

omit [TopologicalSpace G] in
private theorem matrix_equiv :
    (∃ (A : Matrix (Fin n) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ),
      A * B = 1 ∧ B * A = 1 ∧ ∀ g, A * (ρ g).val = (τ g).val * A) ↔
      Nonempty (FiniteRepresentation.Equiv (matrixObject ρ) (matrixObject τ)) := by
  constructor
  · rintro ⟨A,B,hA,hB,h⟩
    refine ⟨Representation.Equiv.mk (Matrix.toLin'OfInv hB hA) ?_⟩
    intro g
    change (Matrix.toLin' A).comp (Matrix.toLin' (ρ g).val) =
      (Matrix.toLin' (τ g).val).comp (Matrix.toLin' A)
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, h]
  rintro ⟨e⟩
  let f : (Fin m → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := e.toLinearEquiv
  refine ⟨LinearMap.toMatrix' f.toLinearMap, LinearMap.toMatrix' f.symm.toLinearMap, ?_,?_,?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix',Matrix.toLin'_one]
    ext x
    simp
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix',Matrix.toLin'_one]
    ext x
    simp
  intro g
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul,Matrix.toLin'_toMatrix']
  exact e.toIntertwiningMap.isIntertwining' g

private theorem singleton_basis {b : IrreducibleBasis.{u,0} G}
    (hs : (matrixObject ρ).IsIrreducible) (h : matrixConstituents ρ = {b}) :
    ∃ hc : (matrixObject ρ).IsContinuous, basisOf ⟨matrixObject ρ,hc⟩ hs = b := by
  unfold matrixConstituents at h
  split at h
  next hc =>
    have he := weilConstituents_irreducible ⟨matrixObject ρ,hc⟩ hs
    exact ⟨hc,by simpa only [Multiset.singleton_inj] using he.symm.trans h⟩
  next => simp at h

theorem initialWeilMatch : InitialWeilMatchStatement.{u,w} := by
  intro G _ _ m n ρ τ W basis b c hρ hτ hb hc
  obtain ⟨hr,er⟩ := singleton_basis hρ hb
  obtain ⟨ht,et⟩ := singleton_basis hτ hc
  rw [matrix_equiv]
  constructor
  · rintro ⟨e⟩
    apply basis.injective
    rw [← et, ← er]
    apply (basisOf_eq_iff _ _ _).mpr
    obtain ⟨f⟩ := (basisOf_eq_iff ⟨_,hr⟩ hρ _).mp rfl
    exact ⟨e.symm.trans f⟩
  rintro rfl
  obtain ⟨f⟩ := (basisOf_eq_iff _ _ _).mp er
  obtain ⟨g⟩ := (basisOf_eq_iff _ _ _).mp et
  exact ⟨f.trans g.symm⟩

end Langlands.Endoscopy.CoTempered
