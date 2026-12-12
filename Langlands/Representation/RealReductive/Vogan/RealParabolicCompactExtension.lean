import Langlands.Algebra.PBWBalancedExtension
import Langlands.Representation.RealReductive.CompactEnvelopingInductionCompatibleProof
import Langlands.Representation.RealReductive.Vogan.RealParabolicCompactCovariance

/-!
# Maps from compact enveloping induction to a real parabolic module

Restriction of an intertwiner to the compact generators is bijective
onto maps equivariant for the compact group of the zero Levi.
-/

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Algebra Langlands.Algebra.UniversalEnveloping
open UniversalEnvelopingAlgebra

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w z

private theorem lift_eq_of_generators {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ E) (A : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] Module.End ℂ E)
    (h : ∀ X, A (ι ℂ X) = d X) : lift ℂ d = A := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro X
  change lift ℂ d (ι ℂ X) = A (ι ℂ X)
  rw [lift_ι_apply, h X]

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (E : ModuleRep.{v, u, w} R.compactPair) (W : ModuleRep.{v, u, z} P.realParabolicPair)

open CompactEnvelopingInduction

local notation "gen" => InducedAlgebraModule.generator (compactInclusion R) (coefficientAction E)

private theorem envelopingCovariance_iff (f : Space E →ₗ[ℂ] W.Space) :
    (∀ (q : UniversalEnvelopingAlgebra ℂ P.complexParabolicLie) (x : Space E),
      f (CompactEnvelopingInduction.envelopingAction E
        (LieEnvelopingEquiv.map P.complexParabolicLie.incl q) x) = lift ℂ W.lieAction q (f x)) ↔
    ∀ (X : P.complexParabolicLie) (x : Space E),
      f (CompactEnvelopingInduction.lieAction E (X : R.complexLieAlgebra) x) = W.lieAction X (f x) := by
  constructor
  · intro h X x
    have hX := h (ι ℂ X) x
    rwa [LieEnvelopingEquiv.map_generator, lift_ι_apply] at hX
  · intro h q x
    let d := (CompactEnvelopingInduction.lieAction E).comp P.complexParabolicLie.incl
    have hD : lift ℂ d = (CompactEnvelopingInduction.envelopingAction E).comp
        (LieEnvelopingEquiv.map P.complexParabolicLie.incl) := by
      apply lift_eq_of_generators
      intro X
      change CompactEnvelopingInduction.envelopingAction E
        (LieEnvelopingEquiv.map P.complexParabolicLie.incl (ι ℂ X)) = d X
      rw [LieEnvelopingEquiv.map_generator]
      rfl
    have hq := Langlands.Archimedean.envelopingAction_intertwine d W.lieAction f h q x
    change f (lift ℂ d q x) = lift ℂ W.lieAction q (f x) at hq
    rwa [hD] at hq

/-- Every map from the compact coefficient space to a real parabolic
module commuting with the compact zero Levi has a unique pair-equivariant
extension to the compact enveloping induced module. -/
def RealParabolicCompactExtensionStatement (t : E.Space →ₗ[ℂ] W.Space) : Prop :=
  (∀ k x, t (E.groupAction (P.zeroLeviCompactMap k) x) = W.groupAction k (t x)) →
  ∃! f : Space E →ₗ[ℂ] W.Space,
    (∀ (k : P.zeroLevi.maximalCompact) (x : Space E),
      f (groupAction E (P.zeroLeviCompactMap k) x) = W.groupAction k (f x)) ∧
    (∀ (q : P.complexParabolicLie) (x : Space E),
      f (CompactEnvelopingInduction.lieAction E (q : R.complexLieAlgebra) x) = W.lieAction q (f x)) ∧
    f.comp gen = t

set_option maxHeartbeats 1600000 in
theorem realParabolicCompactExtension (t : E.Space →ₗ[ℂ] W.Space) :
    P.RealParabolicCompactExtensionStatement E W t := by
  intro ht
  let Q := P.complexParabolicLie
  let K := R.kAlgebra
  let lq := LieSubalgebra.inclusion (inf_le_left : Q ⊓ K ≤ Q)
  let lk := LieSubalgebra.inclusion (inf_le_right : Q ⊓ K ≤ K)
  let ρQ := lift ℂ W.lieAction
  let ρK := coefficientAction E
  have hK : lift ℂ (E.lieAction.comp lk) = ρK.comp (LieEnvelopingEquiv.map lk) := by
    apply lift_eq_of_generators
    intro X
    simp only [ρK, coefficientAction, AlgHom.comp_apply, LieEnvelopingEquiv.map_generator,
      lift_ι_apply, LieHom.comp_apply]
  have hQ : lift ℂ (W.lieAction.comp lq) = ρQ.comp (LieEnvelopingEquiv.map lq) := by
    apply lift_eq_of_generators
    intro X
    simp only [ρQ, AlgHom.comp_apply, LieEnvelopingEquiv.map_generator,
      lift_ι_apply, LieHom.comp_apply]
  have hT (z : UniversalEnvelopingAlgebra ℂ ↥(Q ⊓ K)) (x : E.Space) :
      t (ρK (LieEnvelopingEquiv.map lk z) x) = ρQ (LieEnvelopingEquiv.map lq z) (t x) := by
    have hz := Langlands.Archimedean.envelopingAction_intertwine (E.lieAction.comp lk)
      (W.lieAction.comp lq) t (P.realParabolicCompactCovariance E W t ht) z x
    change t (lift ℂ (E.lieAction.comp lk) z x) = lift ℂ (W.lieAction.comp lq) z (t x) at hz
    rwa [hK, hQ, AlgHom.comp_apply, AlgHom.comp_apply] at hz
  have hExists : ∃! f : Space E →ₗ[ℂ] W.Space,
      (∀ (q : UniversalEnvelopingAlgebra ℂ P.complexParabolicLie) (x : Space E),
        f (CompactEnvelopingInduction.envelopingAction E
          (LieEnvelopingEquiv.map P.complexParabolicLie.incl q) x) = lift ℂ W.lieAction q (f x)) ∧
      f.comp gen = t :=
    pbwBalancedExtension ℂ R.complexLieAlgebra E.Space W.Space Q K ρQ ρK t
      P.complexParabolicLie_sup_compact hT
  obtain ⟨f, hf, hUnique⟩ := hExists
  have hfL := (P.envelopingCovariance_iff E W f).mp hf.1
  refine ⟨f, ⟨?_, hfL, hf.2⟩, fun g hg => hUnique g
    ⟨(P.envelopingCovariance_iff E W g).mpr hg.2.1, hg.2.2⟩⟩
  intro k x
  let A := groupAction E (P.zeroLeviCompactMap k)
  let f' := (W.groupAction k⁻¹).comp (f.comp A)
  have hLie (Y : P.complexParabolicLie) (y : Space E) :
      f' (CompactEnvelopingInduction.lieAction E (Y : R.complexLieAlgebra) y) = W.lieAction Y (f' y) := by
    have hAd := (compactEnvelopingInductionCompatible R E).2.2.2
      (P.zeroLeviCompactMap k) (Y : R.complexLieAlgebra) y
    change A (CompactEnvelopingInduction.lieAction E (Y : R.complexLieAlgebra) y) =
      CompactEnvelopingInduction.lieAction E
        (P.realParabolicAdjoint k Y : R.complexLieAlgebra) (A y) at hAd
    change W.groupAction k⁻¹ (f (A (CompactEnvelopingInduction.lieAction E Y.val y))) =
      W.lieAction Y (W.groupAction k⁻¹ (f (A y)))
    rw [hAd, hfL, W.isGKModule.2.2.2]
    change W.lieAction (P.realParabolicAdjoint k⁻¹ (P.realParabolicAdjoint k Y))
      (W.groupAction k⁻¹ (f (A y))) = _
    rw [P.realParabolicAdjoint.inv_self_apply]
  have hGen (x : E.Space) : f (tensor E 1 x) = t x :=
    LinearMap.congr_fun hf.2 x
  have hGen' : f'.comp gen = t := by
    apply LinearMap.ext
    intro y
    change W.groupAction k⁻¹ (f (groupAction E (P.zeroLeviCompactMap k) (tensor E 1 y))) = t y
    rw [groupAction_tensor, map_one, hGen, ht, W.groupAction.inv_self_apply]
  have he := hUnique f' ⟨(P.envelopingCovariance_iff E W f').mpr hLie, hGen'⟩
  have he' : W.groupAction k⁻¹ (f (A x)) = f x := LinearMap.congr_fun he x
  change f (A x) = W.groupAction k (f x)
  simpa only [W.groupAction.self_inv_apply] using congrArg (W.groupAction k) he'

#check RealParabolicCompactExtensionStatement

end Langlands.RealReductive.ParabolicPair
