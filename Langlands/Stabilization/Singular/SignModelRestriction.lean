import Langlands.Stabilization.Singular.SignModel

/-! # Restriction and independence of choices for the sign of a group -/

namespace Langlands.Stabilization.Singular

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.GaloisPointComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Existence of a geometric presentation giving the specified sign. -/
def HasGroupSign (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
    (G : GroupScheme (Spec (CommRingCat.of F))) (ε : ℤˣ) : Prop :=
  ∃ m : SignModel F Ω G, m.presentation.HasSign ε

/-- Any independent choices for the extended group give a restriction of the
original presentation. Over a fixed field the sign exists uniquely for a
connected reductive group and is invariant under rational isomorphism. -/
def SignModelRestrictionStatement : Prop :=
  ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [CharZero F] [IsAlgClosure F Ω]
    (G : GroupScheme (Spec (CommRingCat.of F))),
    (∀ (K M : Type) [Field K] [Field M] [Algebra F K] [Algebra K M] [Algebra F M]
      [IsScalarTower F K M] [CharZero K] [IsAlgClosure K M]
      (j : Ω →ₐ[F] M) (φ : Gal(M/K) →ₜ* Gal(Ω/F)),
      (∀ (σ : Gal(M/K)) (x : Ω), σ (j x) = j (φ σ x)) →
      ∀ (H : GroupScheme (Spec (CommRingCat.of K))), (baseChanged F K G ≅ H) →
      ∀ (m : SignModel F Ω G) (n : SignModel K M H), m.presentation.IsRestriction n.presentation φ) ∧
    (IsConnectedReductive G → ∃! ε, HasGroupSign F Ω G ε) ∧
    (IsConnectedReductive G → ∀ (H : GroupScheme (Spec (CommRingCat.of F))), (G ≅ H) →
      ∀ ε, HasGroupSign F Ω G ε ↔ HasGroupSign F Ω H ε)

end Langlands.Stabilization.Singular
