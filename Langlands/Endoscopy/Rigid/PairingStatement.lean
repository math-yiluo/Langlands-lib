import Langlands.Endoscopy.Rigid.Pairing
import Langlands.Endoscopy.Rigid.AbelianizedStatement
import Langlands.Endoscopy.Rigid.InnerTwist

/-! # Statements: Proposition 5.3 and Corollary 5.4 of Kaletha 2016 -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u

/-- Proposition 5.3: `Ȳ_{+,tor}(Z → G)` embeds into `π₀(Z(Ĝ̄)⁺)^* = (π₁(Ḡ)/I π₁(G))_tor`; the
embedding is onto when `F` is `p`-adic and when `G` is a torus, and for `F = ℝ` its image consists
of the classes killed by every `N(ṡ) = ṡ · σ(ṡ)`, `ṡ ∈ Z(Ĝ̄) = Hom(π₁(Ḡ), ℂˣ)`, `σ` complex
conjugation. -/
def YbarTorsionStatement : Prop :=
  (∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
      (X : ReductiveObject F) (hX : X.IsValid K),
      YbarPlusTorRed hX ≤ Submodule.torsion ℤ (YbarPlusRed hX) ∧
        (IsTorus X.G → YbarPlusTorRed hX = Submodule.torsion ℤ (YbarPlusRed hX))) ∧
  (∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
      (X : ReductiveObject F) (hX : X.IsValid K),
      YbarPlusTorRed hX = Submodule.torsion ℤ (YbarPlusRed hX)) ∧
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K],
    Nonempty (F ≃+* ℝ) → ∀ (X : ReductiveObject F) (hX : X.IsValid K) (σ : K ≃ₐ[F] K), σ ≠ 1 →
      ∀ m : YbarPlusRed hX, m ∈ YbarPlusTorRed hX ↔
        m ∈ Submodule.torsion ℤ (YbarPlusRed hX) ∧
          ∀ (s : Multiplicative (fundamentalGroup F X.Gbar K hX.reductive_bar) →* ℂˣ)
            (mt : fundamentalGroup F X.Gbar K hX.reductive_bar), Submodule.Quotient.mk mt = m →
            s (Multiplicative.ofAdd mt) *
              s (Multiplicative.ofAdd (fundamentalGroupGalois F X.Gbar K hX.reductive_bar σ mt)) = 1

/-- Corollary 5.4 (with `H¹_ab`, as corrected in the author's errata): the pairing
`H¹_ab(u → W, Z → G) × π₀(Z(Ĝ̄)⁺) → ℚ/ℤ` defined by the isomorphism of Theorem 4.11 has trivial left
kernel, and it is perfect (its right kernel is the identity component) when `F` is `p`-adic or `G`
is a torus. -/
def PairingKernelStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (inv : cohomology (unitsModule F K) 2 → RationalModIntegers), IsLocalInvariant F K inv →
    ∀ (W : UExtension F K), W.IsCanonical inv →
    ∀ iotaT : TorusFamily W, IsKalethaTorusFamily inv W iotaT →
    ∀ iota : ReductiveFamily W, IsKalethaReductiveFamily W iotaT iota →
    ∀ (X : ReductiveObject F) (hX : X.IsValid K),
      (∀ x : AbelianizedH1 W X.z (X.π ≫ X.d), (∀ s : ReductiveDualPlus hX,
          reductivePairing iota X hX x s = 1) →
        x = AbelianizedH1.mk W X.z (X.π ≫ X.d) (RigidH1.mk W (trivialRigidCocycle W _ _))) ∧
      ((IsTorus X.G ∨ ∃ (v : ValuativeRel F) (t : TopologicalSpace F),
          @IsNonarchimedeanLocalField F _ v t) →
        ∀ s : ReductiveDualPlus hX, (∀ x : AbelianizedH1 W X.z (X.π ≫ X.d),
          reductivePairing iota X hX x s = 1) → IsInIdentityComponent s)

end Langlands.Endoscopy.Rigid
