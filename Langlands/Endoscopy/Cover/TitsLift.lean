import Langlands.Endoscopy.Cover.PseudoFundamental
import Langlands.Endoscopy.TransferFactor.EndoscopicGroup

/-! # Tits representatives in a maximal rank subgroup of an L-group

The section (3.1.1) and its torus cocycle in Kaletha, *Covers of reductive
groups and functoriality*, §3.1.
-/

noncomputable section

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme Parameter TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u v w x

section

variable {W I X Y : Type*} [Group W] [AddCommGroup X] [AddCommGroup Y] {n : ℕ}

/-- An inversion of the torus compatible with the ambient pinning.
Only the indicated properties of its matrix component are required. -/
def HasTitsInversion (A : Subgroup (ComplexGL n × W)) (P : RootPairing I ℤ X Y)
    (b : P.Base) (j : DualPoints Y →* ComplexGL n)
    (x : I → Multiplicative ℂ →* ComplexGL n) (s : W → ComplexGL n) : Prop :=
  ∃ C : A →* ComplexGL n,
    (∀ t h, C ⟨(j t, 1), h⟩ = j t⁻¹) ∧
    (∀ σ h, C ⟨(s σ, σ), h⟩ = s σ) ∧
    ∀ i ∈ b.support, ∀ a, IsDualSimpleTitsElement A P j x i a →
      ∀ h, C ⟨(a, 1), h⟩ = a

/-- Section, comparison of lifts, and the normalized factor set. -/
def TitsLiftLaw [TopologicalSpace W] (A B : Subgroup (ComplexGL n × W))
    (ρ : Representation ℤ W Y) (j : DualPoints Y →* ComplexGL n) (m : W → ComplexGL n)
    (inversion : Prop) : Prop :=
  (∀ σ, (m σ, σ) ∈ B) ∧
  (∀ σ g, (g, σ) ∈ A → (∀ t, g * j t * g⁻¹ = j (dualAct ρ σ t)) →
    ∃! t, m σ = j t * g) ∧
  ∃ z : TwoCocycle ρ,
    (∀ σ τ, m σ * m τ = j (TwoCocycle.eval ρ z (σ, τ)) * m (σ * τ)) ∧
    (∀ z', (∀ σ τ, m σ * m τ = j (TwoCocycle.eval ρ z' (σ, τ)) * m (σ * τ)) → z' = z) ∧
      (inversion → z ^ 2 = 1)

end

/-- A Tits lift of the relative Weyl action belongs to the given subgroup.
The factor set is a two-cocycle and is killed by two in the presence of a
compatible inversion. The dual torus of `H` is the common torus. -/
def TitsLiftStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (W : Type v) [Group W] [TopologicalSpace W] [ContinuousMul W]
    (n : ℕ) (A B : Subgroup (ComplexGL n × W))
    (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (d : GaloisPinningData F K H) (q : W →* (K ≃ₐ[F] K))
    (I : Type w) (X : Type x) [AddCommGroup X]
    (P : RootPairing I ℤ X (cocharacterLattice d.toSplitPinning.torus)) (b : P.Base)
    (j : PinnedDualTorus d →* ComplexGL n)
    (x : I → Multiplicative ℂ →* ComplexGL n)
    (y : d.rootIndex → Multiplicative ℂ →* ComplexGL n)
    (s a : W → ComplexGL n),
    let ρ := cocharacterLattice.galoisRepresentation F K d.torus
    let m := fun σ => a σ * s σ
    B ≤ A → IsDualSplitting A P b j x s → IsDualGroupData B d q j y →
    (∀ σ, ∃ ω, IsGaloisWeylTwist A P b ρ q j x s σ ω (a σ)) →
    m 1 = 1 → IsLocallyConstant m →
      TitsLiftLaw A B (ρ.comp q) j m (HasTitsInversion A P b j x s)

end Langlands.Endoscopy.Cover
