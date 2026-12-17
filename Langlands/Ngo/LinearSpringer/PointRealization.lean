import Langlands.Ngo.LinearSpringer.BLattice

/-! # The linear affine Springer fibre of a monic polynomial -/

universe u

namespace Langlands.Ngo.LinearSpringer

/-- Every monic polynomial occurs on the integral regular locus. For such a
representative the fibre is the set of spectral lattices, its regular part
consists of free rank-one lattices, and the Picard action descends to the
quotient of generic units by integral units. -/
def PointRealizationStatement : Prop :=
  ∀ {k : Type u} [Field k] (P : Polynomial (PowerSeries k)), P.Monic →
    let S := {L : Submodule (PowerSeries k) (E P) // IsBLattice P L}
    let C := (E P)ˣ ⧸ orderUnits P
    ∃ (n : ℕ) (γ : Matrix (Fin n) (Fin n) (PowerSeries k)),
      n = P.natDegree ∧ γ.charpoly = P ∧ IsRegularMatrix (reduction γ) ∧
      ∃ (φ : (Fin n → LaurentSeries k) ≃ₗ[LaurentSeries k] E P)
        (A : ↥(springerPoints γ) ≃ S)
        (Ψ : (E P)ˣ ≃* centralizerGL (γ.map (algebraMap (PowerSeries k) (LaurentSeries k))))
        (Θ : localPicard γ ≃ C) (μ : C →* Equiv.Perm S),
        Intertwines P γ φ ∧
        (∀ (g : GL (Fin n) (LaurentSeries k)) (hg : (g : Grassmannian k n) ∈ springerPoints γ),
          (A ⟨g, hg⟩).val = transportLattice P φ g) ∧
        (∀ x : ↥(springerPoints γ), x.val ∈ regularSpringerPoints γ ↔
          ∃ f : B P ≃ₗ[PowerSeries k] ↥(A x).val,
            ∀ a b : B P, (f (a * b)).val = orderMap P a * (f b).val) ∧
        (∀ e : (E P)ˣ, Θ (QuotientGroup.mk (Ψ e)) = QuotientGroup.mk e) ∧
        (∀ (e : (E P)ˣ) (L : S),
          (μ (QuotientGroup.mk e) L).val = mulSubmodule P e L.val) ∧
        ∀ (e : (E P)ˣ) (g : GL (Fin n) (LaurentSeries k))
          (hg : (g : Grassmannian k n) ∈ springerPoints γ),
          (A.symm (μ (QuotientGroup.mk e) (A ⟨g, hg⟩))).val =
            QuotientGroup.mk ((Ψ e : GL (Fin n) (LaurentSeries k)) * g)

end Langlands.Ngo.LinearSpringer
