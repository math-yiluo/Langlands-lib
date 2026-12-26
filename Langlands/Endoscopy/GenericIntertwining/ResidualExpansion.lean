import Langlands.Endoscopy.GenericIntertwining.LeviExpansion
import Langlands.Endoscopy.GenericIntertwining.ResidualFamily

/-! # Transport of meromorphic entries from a residual representative -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

namespace Conjugator

open RationalWeyl

variable {H : Type*} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {P Q R : Parabolic H} (ε : Conjugator P Q) (w : Lift P R)
    {K : Subgroup H} {π : ℂ → Representation ℂ P.M V}

/-- Pass between the two pulled targets via the common Weyl target. -/
def betweenTargets (σ : Representation ℂ P.M V) :
    (ε.residual w).pullback.toParabolic.sections (ε.toLift.act σ) →ₗ[ℂ]
      w.pullback.toParabolic.sections σ :=
  (w.transports_pullback.conjugator.left σ).symm.toLinearEquiv.toLinearMap.comp
    ((R.map ((ε.factor w).align σ)).toLinearMap.comp
      ((ε.residual w).transports_pullback.conjugator.left (ε.toLift.act σ)).toLinearEquiv.toLinearMap)

theorem betweenTargets_eval (σ : Representation ℂ P.M V)
    (f : (ε.residual w).pullback.toParabolic.sections (ε.toLift.act σ)) (g : H) :
    w.pullback.toParabolic.eval σ (ε.betweenTargets w σ f) g =
      (ε.residual w).pullback.toParabolic.eval (ε.toLift.act σ) f (ε.rep * g) := by
  let y := (ε.residual w).transports_pullback.conjugator.left (ε.toLift.act σ) f
  refine (w.transports_pullback.conjugator_left_symm_eval σ
    (R.map ((ε.factor w).align σ) y) g).trans ?_
  refine ((ε.factor w).map_align_eval σ rfl y (w.rep * g)).trans ?_
  refine ((ε.residual w).transports_pullback.conjugator_left_eval (ε.toLift.act σ) f
    (w.rep * g)).trans ?_
  congr 1
  change (w.rep * ε.rep⁻¹)⁻¹ * (w.rep * g) = _
  group

theorem betweenTargets_apply (σ : Representation ℂ P.M V)
    (J : (Q.ind (ε.toLift.act σ)).IntertwiningMap (R.ind ((ε.residual w).act (ε.toLift.act σ))))
    (f : P.sections σ) :
    w.toLeviIntegral (ε.translate w σ J) f =
      ε.betweenTargets w σ ((ε.residual w).toLeviIntegral J (ε.left σ f)) := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  refine (w.toLeviIntegral_eval (ε.translate w σ J) f g).trans ?_
  refine Eq.trans ?_ (ε.betweenTargets_eval w σ
    ((ε.residual w).toLeviIntegral J (ε.left σ f)) g).symm
  rw [translate_eval, Lift.toLeviIntegral_eval]
  change _ = R.eval _ _ (w.rep * ε.rep⁻¹ * (ε.rep * g))
  rw [mul_assoc, inv_mul_cancel_left]

/-- A single denominator continues to work after translation. On both
pulled targets the evaluation point is multiplied by the conjugator. -/
theorem meromorphic_translate (hK : ε.rep ∈ K)
    (J : ∀ z, (Q.ind (ε.toLift.act (π z))).IntertwiningMap
      (R.ind ((ε.residual w).act (ε.toLift.act (π z)))))
    (h : Q.toLevi.MeromorphicEntry (ε.residual w).pullback K (fun z => ε.toLift.act (π z))
      (fun z => (ε.residual w).toLeviIntegral (J z))) :
    P.toLevi.MeromorphicEntry w.pullback K π
      (fun z => w.toLeviIntegral (ε.translate w (π z) (J z))) := by
  obtain ⟨D, hd, hn, h⟩ := h
  refine ⟨D, hd, hn, ?_⟩
  intro f hf
  have hflat : Flat Q K (fun z => ε.toLift.act (π z)) (fun z => ε.left (π z) (f z)) :=
    ε.flat (π := π) (f := f) hK (fun z k hk => hf z 0 k hk)
  obtain ⟨n, a, g, ha, hg, he⟩ := h (fun z => ε.left (π z) (f z))
    (fun z t k hk => (hflat z k hk).trans (hflat t k hk).symm)
  refine ⟨n, a, fun i z => ε.betweenTargets w (π z) (g i z), ha, ?_, ?_⟩
  · intro i z t k hk
    rw [betweenTargets_eval, betweenTargets_eval]
    exact hg i z t _ (K.mul_mem hK hk)
  · intro z hz
    rw [betweenTargets_apply, ← map_smul, he z hz, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

end Conjugator

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme
open MeasureTheory

universe u v

namespace RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

open Plancherel.StandardIntertwining.CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}

open HarmonicAnalysis MeasureTheory.Measure

attribute [local instance] pointCountable pointMeasurable pointBorel
attribute [local instance] quotientFieldCountable

variable [MeasurableSpace k] [BorelSpace k] {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ε : Conjugator (datum χ) (datum ψ)) (w : Lift (datum χ) (datum ξ))

namespace CompactModel.IntegralFamily

variable {C : CompactModel i} {T : C.IntegralLift} {μ₀ : AdditiveHaarMeasure k}
    {π : ℂ → Representation ℂ (datum χ).M V} {τ : ℂ → Representation ℂ (datum ψ).M V}

/-- Meromorphic continuation of the original same-Levi entry from the
residual one, allowing equality of the inducing actions along the line. -/
theorem fromResidual_entry (Y : IntegralFamily T μ₀ (ε.residual w) τ)
    (hε : moved χ ε.rep = ψ) (hK : ε.rep ∈ C.K) (hπ : ∀ z, τ z = ε.toLift.act (π z))
    (J : ∀ z, ((datum ψ).ind (τ z)).IntertwiningMap ((datum ξ).ind ((ε.residual w).act (τ z))))
    (hJ : ∀ z (hz : Y.domain z), J z = Y.J z hz)
    (h : (datum ψ).toLevi.MeromorphicEntry (ε.residual w).pullback C.K.toSubgroup τ
      (fun z => (ε.residual w).toLeviIntegral (J z))) :
    let X := fromResidual ε w Y hε hK hπ
    ∃ B : ∀ z, ((datum χ).ind (π z)).IntertwiningMap (w.pullback.toParabolic.ind (π z)),
      (datum χ).toLevi.MeromorphicEntry w.pullback C.K.toSubgroup π B ∧
      ∀ z (hz : X.domain z), B z = w.toLeviIntegral (X.J z hz) := by
  have e : τ = fun z => ε.toLift.act (π z) := funext hπ
  subst τ
  refine ⟨_, ε.meromorphic_translate w (π := π) hK J h, ?_⟩
  intro z hz
  rw [hJ z hz]
  rfl

end CompactModel.IntegralFamily
end RationalWeyl
end Langlands.Endoscopy.GenericIntertwining
