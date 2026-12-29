import Langlands.Endoscopy.Tempered.KernelRowsStatement
import Langlands.Analysis.Local.QuotientCompatibleScaling

/-! # Compatibility of Lie kernel and orbital distribution rows -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open MeasureTheory MulAction QuotientIntegration HarmonicAnalysis LieKernel LieTrace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe r

namespace KernelRows

private theorem values {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F}
    (P : Kernel G ψ) (hp : LieTrace.Converges P)
    {I : Type r} (A : OrbitalRows G I) (h : ∀ i j, Regular G (A.point i j))
    (f : SchwartzBruhat (Space G)) (i : I) :
    (rows P hp A h i).value f = A.values P f i := by
  simp only [OrbitRow.value, rows, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, OrbitalRows.values]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Kernel.J, dite_eq_left (h i j), ← mul_assoc]
  rfl

section
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

private theorem equalQuotients {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] {dg : Measure G} {S T : Subgroup G}
    (m : SimultaneousTransfer.OrbitMeasure dg S) (n : SimultaneousTransfer.OrbitMeasure dg T)
    (he : S = T) (hd : m.dh.map Subtype.val = n.dh.map Subtype.val) :
    (⟨S, _, m.ν⟩ : Σ U : Subgroup G, Σ s : MeasurableSpace (LeftQuotient U), @Measure _ s) =
      ⟨T, _, n.ν⟩ := by
  subst T
  have hh : m.dh = n.dh :=
    (MeasurableEmbedding.subtype_coe m.closed.measurableSet).map_injective hd
  rcases n with ⟨_, dh, ν, hc⟩
  change m.dh = dh at hh
  subst dh
  rw [IsCompatible.unique m.closed m.compat hc]

end
end KernelRows

open KernelRows

/-- Equality of row values, coherence for equal stabilizers and the ordinary
matching criterion with all choices of rational transversals. -/
theorem kernelRows : KernelRowsStatement.{r} := by
  intro F _ _ _ _ G _ _ ψ P hp
  refine ⟨fun A h => KernelRows.values P hp A h, ?_, ?_⟩
  · intro hc x y hx hy a b he
    have : LocallyCompactSpace (rationalPoints G) :=
      Langlands.AlgebraicGeometry.PointTopology.rationalPoint_locallyCompactSpace F G
    apply KernelRows.equalQuotients (P.measures x hx) (P.measures y hy) he
    have h1 : SendsTorus G x y 1 := by
      intro t
      simp [torus, he]
    simpa only [one_mul, inv_one, mul_one] using hc x y hx hy 1 h1
  · intro H _ _ K _ _ D Q hq hX hY f g
    simp only [KernelRows.values]
    constructor
    · intro hm
      refine ⟨fun y hy => ⟨(hm y hy).1, (hm y hy).2.1⟩, ?_⟩
      rintro ⟨y, hy, X, Y⟩
      simpa only [OrbitalRows.values, ordinarySource, ordinaryTarget, one_mul] using!
        (hm y hy).2.2 X Y
    · rintro ⟨ht, hv⟩ y hy
      refine ⟨(ht y hy).1, (ht y hy).2, fun X Y => ?_⟩
      simpa only [OrbitalRows.values, ordinarySource, ordinaryTarget, one_mul] using!
        hv ⟨y, hy, X, Y⟩

end Langlands.Endoscopy.Tempered
