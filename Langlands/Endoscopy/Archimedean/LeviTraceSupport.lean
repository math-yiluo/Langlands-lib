import Langlands.Endoscopy.Archimedean.EllipticTraceSupport
import Langlands.Endoscopy.Archimedean.ImaginarySupport

/-! # Compact type control of the spectral support over all Levis -/

noncomputable section
open MeasureTheory Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

open CompactTransfer PW.Levi PW.Levi.Characters

universe u v w d k y l x i b c z r

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A parabolic pair, a twisted space on the full Levi with its Lie action,
and elliptic induction data in that Levi, indexed by `J`. -/
structure LeviSection (R : RealReductiveGroup 𝔸 G) (ω : G →* ℂ) (J : Type k) where
  P : ParabolicPair R
  P₀ : ParabolicPair P.leviGroup
  Y : Type y
  twist : TwistedSpace P.leviSubgroup Y
  point : Y
  θ : P.leviGroup.lieAlgebra ≃ₗ⁅ℝ⁆ P.leviGroup.lieAlgebra
  exp : ∀ Z, twist.ad point (P.leviGroup.exp Z) = P.leviGroup.exp (θ Z)
  split : ∀ Z ∈ P.leviGroup.lieSplitComponent, θ Z ∈ P.leviGroup.lieSplitComponent
  period : ∃ n : ℕ, 0 < n ∧ ∀ a ∈ Subgroup.center P.leviSubgroup, (twist.ad point)^[n] a = a
  sectionData : EllipticSection.{u,y,w,d,k} P₀ twist (ω.comp P.leviSubgroup.subtype) J

namespace LeviSection

variable [T2Space G] {R : RealReductiveGroup 𝔸 G} {ω : G →* ℂ}
  {J : Type k} (S : LeviSection.{u,w,d,k,y} R ω J)
  {X : Type v} [TopologicalSpace X] {B : TwistedSpace G X} (hB : B.IsTopological) (δ : X)

/-- Compact models of the normalized inductions to the ambient group of the
elliptic inducing representations in this Levi. Both exponents are arbitrary. -/
def models (j : J) : Set (CompactModel.{u,v,max u w} (Tests.smooth R B hB δ)) :=
  {C | ∃ (Q : ParabolicPair S.P.leviGroup)
      (h : Q.leviSubgroup = (S.sectionData.rep j).val.levi)
      (ν : Q.ComplexDual) (η : S.P.ComplexDual),
    let π := (S.sectionData.rep j).val.inducedRep Q h ν
    let ρ := S.P.normalizedInduction (π.restrictToZeroLevi S.P) η
    C = { space := ρ.Space, action := ρ.toFrechet.linearRepresentation.comp R.maximalCompact.subtype }}

end LeviSection

/-- The support bound of MW IV.3.4 (1) from elliptic trace expansions in
a second basis, with ambient spectral types read in the original basis. -/
def LeviTraceSupportStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ {X : Type v} [TopologicalSpace X] (B : TwistedSpace G X) (hB : B.IsTopological)
      (δ : X) (ω : G →* ℂ), (∀ g, ‖ω g‖ = 1) →
    ∀ {L : Type l} [Finite L] {U : Type x} (C : L → Characters.{x,i,b,c,z} U)
      {J : L → Type k} (D : ∀ a, (C a).blocks.Coordinates (J a))
      (S : ∀ a, LeviSection.{u,w,d,k,y} R ω (J a)),
    let A := Tests.smooth R B hB δ
    ∀ Ω : Finset A.Types, ∃ F : Finset U,
      ∀ [m : MeasurableSpace G] [bG : BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant]
        (Φ : A.test →ₗ[ℂ] Families (data C)),
        (∀ a j (t : PW.imaginary (C a).blocks.dim), traceAt C Φ a ((D a).basis j) t.val ∈
          Submodule.span ℂ {f | ∃ M ∈ (S a).models hB δ j,
            @IsTraceOf.{u,v,r,max u w} A m bG δ μ ω M f}) →
        ∀ f : A.test, f.val ∈ typeSum A.left ↑Ω → (spectrum (data C) (types C) Φ).Supported F f

end Langlands.Endoscopy.Archimedean
