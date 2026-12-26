import Langlands.Endoscopy.Generic.RowFourier
import Langlands.Endoscopy.LieTrace.ComparisonReduction

/-! # Ordinary endoscopic Fourier rows from Cartan integration -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace MeasureTheory Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances _root_.Topology

universe u o y z
namespace WeylRows
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- Rational classes in the reverse image and the full stable class of each. -/
structure Reverse (K : Type u) [Field K] [Algebra F K] (D : OrdinaryData G H) (x : Space G) where
  Z : Orbits H {w | D.image w x}
  classes : ∀ j, Orbits H (LieKernel.stable H K (Z.point j))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] {ψ : UnitaryAdditiveCharacter F}
  {D : OrdinaryData G H} {Ω : Type o} [MeasurableSpace Ω]

/-- Locally constant on the regular locus, stable there and bounded on compact sets. -/
def RegularWeight (K : Type u) [Field K] [Algebra F K] (H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] (b : Space H → ℂ) : Prop :=
  (∀ w, Regular H w → ∀ᶠ v in 𝓝 w, b v = b w) ∧
  (∀ w v, Regular H w → Regular H v → v ∈ LieKernel.stable H K w → b v = b w) ∧
  ∀ L : Set (Space H), IsCompact L → ∃ M : ℝ, ∀ v ∈ L, ‖b v‖ ≤ M

/-- Average over the rational classes in each stable class before summing the
reverse fibre. The summand vanishes outside the regular locus. -/
def reverseSum (P : Kernel G ψ) (V : ∀ x, Regular G x → Reverse K D x)
    (b : Space H → ℂ) (f : SchwartzBruhat (Space G)) (x : Space G) : ℂ := by
  classical
  exact if hx : Regular G x then
    let R := V x hx
    P.J x f * ∑ j, ((R.classes j).n : ℂ)⁻¹ * D.Δ (R.Z.point j) x * b (R.Z.point j)
  else 0

/-- Change of variables from rational Cartans to a common space of stable parameters.
These identities concern ordinary orbital integrals against arbitrary regular weights. -/
def Disintegration (P : Kernel G ψ) (Q : Kernel H ψ) (C : Cartans G) (E : Cartans H)
    (V : ∀ x, Regular G x → Reverse K D x) (m : Measure Ω) (p : Ω → OrdinaryRow K D) : Prop :=
  ∀ b : Space H → ℂ, RegularWeight K H b →
    (∀ (f : SchwartzBruhat (Space G)) t, P.WeylSum C (reverseSum P V b f) t →
      Integrable (fun w => b (p w).y * (ordinarySource K D).values P f (p w)) m ∧
      t = ∫ w, b (p w).y * (ordinarySource K D).values P f (p w) ∂m) ∧
    (∀ (g : SchwartzBruhat (Space H)) t, Q.WeylSum E (fun v => Q.J v g * b v) t →
      Integrable (fun w => b (p w).y * (ordinaryTarget K D).values Q g (p w)) m ∧
      t = ∫ w, b (p w).y * (ordinaryTarget K D).values Q g (p w) ∂m)

end WeylRows
open WeylRows

/-- The ordinary relative kernel identity yields a common Fourier kernel after
reindexing Cartan measures, with tests transported through Fourier intertwiners. -/
def WeylRowsStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel H ψ)
    (C : Cartans G) (E : Cartans H) (V : ∀ x, Regular G x → Reverse K D x)
    {Ω : Type o} [TopologicalSpace Ω] [MeasurableSpace Ω] (m : Measure Ω) (p : Ω → OrdinaryRow K D)
    {Y : Type y} [TopologicalSpace Y] {Z : Type z} [TopologicalSpace Z]
    (A : OrdinaryRow K D → Distribution Y) (B : OrdinaryRow K D → Distribution Z)
    (T : Module.End ℂ (SchwartzBruhat Y)) (U : Module.End ℂ (SchwartzBruhat Z))
    (a : SchwartzBruhat Y →ₗ[ℂ] SchwartzBruhat (Space G))
    (b : SchwartzBruhat Z →ₗ[ℂ] SchwartzBruhat (Space H)),
    P.IsKernel → Q.IsKernel → OrdinaryComparison K D P Q → Disintegration P Q C E V m p →
    (∀ r : OrdinaryRow K D, ∀ i, Regular G (r.X.point i)) →
    (∀ r : OrdinaryRow K D, ∀ j, Regular H (r.Y.point j)) →
    (∀ w, Regular H (p w).y) → Continuous (fun w => (p w).y) →
    (∀ r : OrdinaryRow K D, ∀ w v, Regular H w → Regular H v → v ∈ LieKernel.stable H K w →
      (ordinaryTarget K D).column Q v r = (ordinaryTarget K D).column Q w r) →
    (∀ x, Regular H x → ∀ L : Set (Space H), IsCompact L → ∃ M : ℝ, ∀ v ∈ L, ‖Q.iHat x v‖ ≤ M) →
    (∀ i f, A i f = (ordinarySource K D).values P (a f) i) →
    (∀ i g, B i g = (ordinaryTarget K D).values Q (b g) i) →
    (∀ f, a (T f) = P.hat (a f)) → (∀ g, b (U g) = Q.hat (b g)) →
    P.gamma / Q.gamma ≠ 0 ∧ RowKernel A B T U (P.gamma / Q.gamma) m p
      (fun i w => (ordinaryTarget K D).column Q (p w).y i)

end Langlands.Endoscopy.Generic
