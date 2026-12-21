import Langlands.Endoscopy.Weighted.DescentStableClass

/-! # Geometric connected centralizers of the pairs in the descent family -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

universe u v w l

/-- Divisibility on geometric points, as for a torus over an
algebraically closed field. -/
def HasAllRoots {G : Type u} [Group G] (A : Subgroup G) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ x ∈ A, ∃ y ∈ A, y ^ m = x

/-- Characterization of the geometric points of the connected centralizer
of a strongly regular member by divisibility and finite index. -/
def IsGeometricTorusPart {G : Type u} [Group G] {X : Type v} (B : TwistedSpace G X)
    (δ : X) (C : Subgroup G) : Prop :=
  C ≤ B.centralizer δ ∧ C.relIndex (B.centralizer δ) ≠ 0 ∧ HasAllRoots C

/-- The centralizer inside the transported neutral subgroup realizes the
torus part. This identification is compatible with any right conjugation
from a geometric representative to the given member. -/
def GeometricTwistCentralizerStatement : Prop :=
  ∀ {G : Type u} [Group G] {X : Type v} {𝔤 : Type l} [MulAction G 𝔤]
    {Γ : Type w} [Group Γ] [MulAction Γ 𝔤]
    (B : TwistedSpace G X) (η : X) (I N : Subgroup G)
    (exp : 𝔤 → G) (V : Set 𝔤) (Z₀ : 𝔤),
    N ≤ B.centralizer η → N ≤ I → N.relIndex I ≠ 0 →
    (∀ g : G, ∀ Z ∈ V, g • Z ∈ V) →
    (∀ g : G, ∀ Z ∈ V, exp (g • Z) = g * exp Z * g⁻¹) →
    Set.InjOn exp V → Z₀ ∈ V →
    B.centralizer (B.left (exp Z₀) η) ≤ I →
    HasAllRoots (MulAction.stabilizer G Z₀ ⊓ N) →
    ∀ y : G, ∀ Z ∈ transportedClass Γ (lieOrbit N Z₀) y,
      let δ := descentPoint B exp η y Z
      let D := N.map (MulAut.conj y).toMonoidHom
      IsGeometricTorusPart B δ (B.centralizer δ ⊓ D) ∧
      B.centralizer δ ⊓ D = MulAction.stabilizer G Z ⊓ D ∧
      ∀ δ' g, B.conj g δ' = δ → ∀ C, IsGeometricTorusPart B δ' C →
        C.map (MulAut.conj g⁻¹).toMonoidHom = B.centralizer δ ⊓ D


end Langlands.Endoscopy.Weighted
