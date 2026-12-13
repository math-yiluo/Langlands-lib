import Langlands.Representation.RealReductive.Vogan.RealParabolicCompactExtension
import Langlands.Representation.RealReductive.CompactEnvelopingInductionUniversalProof

/-!
# Compact restriction of real parabolic coinduction

A witnessed right adjoint value for the inclusion of a real parabolic
pair represents compact zero Levi maps when tested on compact modules.
-/

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Algebra

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

open CompactEnvelopingInduction

variable (W : ModuleRep.{v, u, max u w} P.realParabolicPair)
  (V : ModuleRep.{v, u, max u w} R.harishChandraPair) (c : V.Space →ₗ[ℂ] W.Space)
  (E : ModuleRep.{v, u, max u w} R.compactPair)

/-- The counit of real parabolic coinduction gives a compact
Frobenius correspondence when tested against a compact pair module. -/
def RealParabolicCoinductionCompactStatement : Prop :=
  ModuleRep.IsRightAdjointValue P.realParabolicPairInclusion W V c →
  ∀ (t : E.Space →ₗ[ℂ] W.Space),
    (∀ k x, t (E.groupAction (P.zeroLeviCompactMap k) x) = W.groupAction k (t x)) →
    ∃! g : E.Space →ₗ[ℂ] V.Space, E.IntertwinesAlong V (MonoidHom.id _) R.kAlgebra.incl g ∧
      c.comp g = t

set_option maxHeartbeats 2400000 in
theorem realParabolicCoinductionCompact : P.RealParabolicCoinductionCompactStatement W V c E := by
  intro hAdj t ht
  let T : ModuleRep.{v, u, max u w} R.harishChandraPair :=
    { Space := Space E
      groupAction := groupAction E
      lieAction := CompactEnvelopingInduction.lieAction E
      isGKModule := compactEnvelopingInductionCompatible R E }
  let gen := InducedAlgebraModule.generator (compactInclusion R) (coefficientAction E)
  have hGenK (k : R.maximalCompact) (x : E.Space) :
      T.groupAction k (gen x) = gen (E.groupAction k x) := by
    change groupAction E k (tensor E 1 x) = tensor E 1 (E.groupAction k x)
    rw [groupAction_tensor, map_one]
  have hGenL (Z : R.kAlgebra) (x : E.Space) :
      T.lieAction (Z : R.complexLieAlgebra) (gen x) = gen (E.lieAction Z x) := by
    change CompactEnvelopingInduction.lieAction E (Z : R.complexLieAlgebra) (tensor E 1 x) =
      tensor E 1 (E.lieAction Z x)
    rw [lieAction_tensor, mul_one, ← one_mul (UniversalEnvelopingAlgebra.ι ℂ (Z : R.complexLieAlgebra)),
      CompactEnvelopingInduction.balance]
  obtain ⟨f, hf, hfUnique⟩ := P.realParabolicCompactExtension E W t ht
  obtain ⟨g, hg, hgUnique⟩ := hAdj.2.2.2 T f hf.1 hf.2.1
  let m := g.comp gen
  have hm : E.IntertwinesAlong V (MonoidHom.id _) R.kAlgebra.incl m := by
    constructor
    · intro k x
      change g (gen (E.groupAction k x)) = V.groupAction k (g (gen x))
      rw [← hGenK]
      exact hg.1.1 k (gen x)
    · intro Z x
      change g (gen (E.lieAction Z x)) = V.lieAction (Z : R.complexLieAlgebra) (g (gen x))
      rw [← hGenL]
      exact hg.1.2 Z (gen x)
  have hCm : c.comp m = t := by
    rw [← LinearMap.comp_assoc, hg.2]
    exact hf.2.2
  refine ⟨m, ⟨hm, hCm⟩, ?_⟩
  rintro m' ⟨hm', hCm'⟩
  let Y : GKModule.{u, v, max u w} R :=
    { Space := V.Space
      compactAction := V.groupAction
      lieAction := V.lieAction
      compatible := V.isGKModule }
  obtain ⟨g', ⟨hg'K, hg'L, hg'Gen⟩, _⟩ :=
    compactEnvelopingInductionUniversal R E Y m' hm'.1 hm'.2
  have hg' : T.Intertwines V g' := ⟨hg'K, hg'L⟩
  have hCg' : c.comp g' = f := by
    apply hfUnique
    refine ⟨?_, ?_, ?_⟩
    · intro k x
      change c (g' (T.groupAction (P.zeroLeviCompactMap k) x)) = W.groupAction k (c (g' x))
      rw [hg'K]
      exact hAdj.2.1 k (g' x)
    · intro Z x
      change c (g' (T.lieAction (Z : R.complexLieAlgebra) x)) = W.lieAction Z (c (g' x))
      rw [hg'L]
      exact hAdj.2.2.1 Z (g' x)
    · apply LinearMap.ext
      intro x
      change c (g' (tensor E 1 x)) = t x
      rw [hg'Gen]
      exact LinearMap.congr_fun hCm' x
  have he : g' = g := hgUnique g' ⟨hg', hCg'⟩
  apply LinearMap.ext
  intro x
  exact (hg'Gen x).symm.trans (LinearMap.congr_fun he (gen x))

#check RealParabolicCoinductionCompactStatement

end Langlands.RealReductive.ParabolicPair
