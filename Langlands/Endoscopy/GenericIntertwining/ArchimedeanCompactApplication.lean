import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCompactGrades
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanInverseTwist
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentConstituents

/-! # Stability from a Levi intertwiner and the compact coordinates of the split charts -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Langlands.Shimura Langlands.LinearLieGroup Module
open scoped NNReal

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S T : ParabolicPair R} {τ : G ≃* G} {s : AlgebraInvolution ℝ 𝔸}

namespace Langlands.RealReductive.ParabolicPair.InverseTwist

variable {θ : S.splitPart ≃ₗ[ℝ] T.splitPart} (h : InverseTwist τ s θ)

include h

theorem continuous : Continuous τ := by
  have := IsModuleTopology.toContinuousAdd ℝ 𝔸
  have hs : Continuous fun x : 𝔸 => s x := IsModuleTopology.continuous_of_linearMap s.linear
  rw [R.isEmbedding.continuous_iff]
  have he : R.toUnits ∘ τ = (fun u => (s.units u)⁻¹) ∘ R.toUnits := funext h.units
  rw [he]
  refine Continuous.comp ?_ R.isEmbedding.continuous
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact hs.comp Units.continuous_coe_inv
  · simp only [inv_inv]
    exact hs.comp Units.continuous_val

theorem ad (g : G) (X : 𝔸) : R.ad (τ g) (s X) = s (R.ad g X) := by
  rw [R.ad_apply, R.ad_apply, h.units, inv_inv, ← s.units_inv, s.units_val, s.units_val,
    s.apply_mul, s.apply_mul, mul_assoc]

theorem levi {m : G} (hm : m ∈ S.leviSubgroup) : τ m ∈ T.leviSubgroup := by
  intro Y hY
  obtain ⟨X,hX⟩ := θ.surjective ⟨Y,hY⟩
  have he : Y = -s (X : 𝔸) := (congrArg Subtype.val hX.symm).trans (h.split X)
  rw [he, map_neg, h.ad, hm X X.property]

theorem zeroLevi {m : G} (hm : m ∈ S.zeroLeviSubgroup) : τ m ∈ T.zeroLeviSubgroup := by
  let f : S.leviSubgroup →* T.leviSubgroup :=
    (τ.toMonoidHom.comp S.leviSubgroup.subtype).codRestrict _ fun x => h.levi x.2
  have hf : Continuous f := (h.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨h.levi hm.1, fun χ hχ => ?_⟩
  exact hm.2 (χ.comp f) (hχ.comp hf)

def zeroMap : S.zeroLeviSubgroup →* T.zeroLeviSubgroup :=
  (τ.toMonoidHom.comp S.zeroLeviSubgroup.subtype).codRestrict _ fun x => h.zeroLevi x.2

theorem splitPartExp (X : S.splitPart) :
    τ (S.splitPartExp X : G) = (T.splitPartExp (θ X) : G) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  rw [S.coe_splitPartExp, T.coe_splitPartExp]
  apply R.toUnits_injective
  rw [h.units, inv_eq_iff_eq_inv, ← map_inv, ← R.exp_neg]
  apply Units.ext
  rw [s.units_val, R.coe_toUnits_exp, involution_apply_exp, R.coe_toUnits_exp]
  change NormedSpace.exp (s (X : 𝔸)) = NormedSpace.exp (-(θ X : 𝔸))
  rw [h.split, neg_neg]

end Langlands.RealReductive.ParabolicPair.InverseTwist

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open WeylLift WeylLift.CompactLabel Component

variable {π : HilbertRepresentation.{v,b} S.leviSubgroup} {ℓ : π.Space →L[ℂ] ℂ}
  {t : S.ComplexDual} {j : CompactLabel S} {D : RootSpectrum S}

/-- The return map on the full inducing representation, written on ambient group elements.
Only its covariance at elements returning to the Levi and its effect on the functional are used. -/
structure LeviReturn (π : HilbertRepresentation.{v,b} S.leviSubgroup)
    (δ : G → G) (ℓ : π.Space →L[ℂ] ℂ) where
  op : π.Space ≃L[ℂ] π.Space
  intertwines : ∀ (m n : S.leviSubgroup), (n : G) = δ m →
    ∀ v, op (π.action n v) = π.action m (op v)
  preserves : ∀ v, ℓ (op v) = ℓ v

namespace LeviReturn

variable {δ : G → G} (A : LeviReturn π δ ℓ)

include A

theorem parameter (hπ : SplitAction π t) (hn : Nontrivial π.Space)
    (E : S.splitPart →ₗ[ℝ] S.splitPart)
    (he : ∀ X, (S.splitPartExp (E X) : G) = δ (S.splitPartExp X)) : t.comp E = t := by
  have hh : SplitAction π (t.comp E) := by
    intro X v
    obtain ⟨v,rfl⟩ := A.op.surjective v
    rw [← A.intertwines _ _ (he X), hπ, map_smul]
    rfl
  exact hh.unique hπ hn

theorem gradedTransport (C : D.CompactCoordinates (onZero π) ℓ.toLinearMap)
    (hl : ℓ ≠ 0) {e : Dual ℝ S.splitPart → Dual ℝ S.splitPart}
    {γ : S.zeroLeviSubgroup → S.zeroLeviSubgroup}
    (hg : ∀ m, (γ m : G) = δ m)
    (he : Set.MapsTo e ((labeling S).pos (baseLabel S)) S.rootDirections.roots)
    (hm : ∀ α ∈ (labeling S).pos (baseLabel S), (C.coord α).Matches γ (C.coord (e α))) :
    D.GradedTransport e := by
  have hn : ℓ.toLinearMap ≠ 0 := by
    intro hz
    apply hl
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun hz v
  refine C.gradedTransport he hm hn A.op ?_ A.preserves
  intro m v
  exact A.intertwines ⟨m,m.property.1⟩ ⟨γ m,(γ m).property.1⟩ (hg m) v

end LeviReturn

namespace RootSpectrum.SplitPresentation

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {q : Dual ℝ S.splitPart → ℝ≥0} {B : RootBases S} {r : ℝ≥0} {cells : CompactLabel S → JacquetCell U}
  (p : D.SplitPresentation q B r (onZero π) cells χ ℓ)
  (C : D.CompactCoordinates (onZero π) ℓ.toLinearMap)

include p C

theorem stable_of_return (hπ : SplitAction π t) (a : WeylLift S S) (hc : a.rep ∈ R.maximalCompact)
    (A : LeviReturn π (fun m => a.rep⁻¹ * m * a.rep) ℓ)
    (hm : ∀ α ∈ (labeling S).pos (baseLabel S),
      (C.coord α).Matches a.levi (C.coord (S.mapDirection S a.split α))) :
    D.StableAt (baseLabel S) ⟨S,a,hc⟩ t := by
  refine p.stable_of_self a hc (A.parameter hπ p.irreducible.1 a.split.toLinearMap ?_)
    (A.gradedTransport C p.nonzero a.conjM ?_ hm)
  · intro X
    have hh := a.conjA X
    rw [ParabolicPair.coverA_id, ParabolicPair.coverA_id] at hh
    exact hh
  · intro α hα
    exact ((pullRay_bijOn a).mapsTo hα).1

variable {θ : S.splitPart ≃ₗ[ℝ] j.pair.splitPart}

theorem stable_of_twistedReturn (hπ : SplitAction π t) (hτ : ParabolicPair.InverseTwist τ s θ)
    (A : LeviReturn π (fun m => j.lift.rep⁻¹ * τ m * j.lift.rep) ℓ)
    (hm : ∀ α ∈ (labeling S).pos (baseLabel S),
      (C.coord α).Matches (j.lift.levi ∘ hτ.zeroMap)
        (C.coord (j.pair.mapDirection S j.lift.split (S.mapDirection j.pair θ α)))) :
    D.StableAt (baseLabel S) j t := by
  have he : t.comp (θ.trans j.lift.split).toLinearMap = t := by
    apply A.parameter hπ p.irreducible.1
    intro X
    rw [hτ.splitPartExp]
    have hh := j.lift.conjA (θ X)
    rw [ParabolicPair.coverA_id, ParabolicPair.coverA_id] at hh
    exact hh
  refine stable_of_inverseTwist p.walls.normalizedAxes p.axes hτ (fun X => DFunLike.congr_fun he X)
    (A.gradedTransport C p.nonzero (γ := j.lift.levi ∘ hτ.zeroMap) ?_ ?_ hm)
  · exact fun m => j.lift.conjM (hτ.zeroMap m)
  · have hb := (pullRay_bijOn j.lift).comp
      (bijOn_mapDirection (unitLift S) (unitLift j.pair) θ hτ.positive_iff)
    exact fun _ hα => (hb.mapsTo hα).1

end RootSpectrum.SplitPresentation

namespace RootSpectrum

/-- Return of the inducing representation and compact coordinates in the untwisted
or inverse-involution case. The label records the target of the original Weyl map. -/
inductive CompactReturn (D : RootSpectrum S) (π : HilbertRepresentation.{v,b} S.leviSubgroup)
    (ℓ : π.Space →L[ℂ] ℂ) : CompactLabel S → Prop where
  | ordinary (a : WeylLift S S) (hc : a.rep ∈ R.maximalCompact)
      (A : LeviReturn π (fun m => a.rep⁻¹ * m * a.rep) ℓ)
      (C : D.CompactCoordinates (onZero π) ℓ.toLinearMap)
      (hm : ∀ α ∈ (labeling S).pos (baseLabel S),
        (C.coord α).Matches a.levi (C.coord (S.mapDirection S a.split α))) :
      CompactReturn D π ℓ ⟨S,a,hc⟩
  | twisted {j : CompactLabel S} {τ : G ≃* G} {s : AlgebraInvolution ℝ 𝔸}
      {θ : S.splitPart ≃ₗ[ℝ] j.pair.splitPart} (hτ : ParabolicPair.InverseTwist τ s θ)
      (A : LeviReturn π (fun m => j.lift.rep⁻¹ * τ m * j.lift.rep) ℓ)
      (C : D.CompactCoordinates (onZero π) ℓ.toLinearMap)
      (hm : ∀ α ∈ (labeling S).pos (baseLabel S),
        (C.coord α).Matches (j.lift.levi ∘ hτ.zeroMap)
          (C.coord (j.pair.mapDirection S j.lift.split (S.mapDirection j.pair θ α)))) :
      CompactReturn D π ℓ j

namespace SplitPresentation

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {q : Dual ℝ S.splitPart → ℝ≥0} {B : RootBases S} {r : ℝ≥0} {cells : CompactLabel S → JacquetCell U}
  (p : D.SplitPresentation q B r (onZero π) cells χ ℓ)

include p

theorem stable (hπ : SplitAction π t) (hr : D.CompactReturn π ℓ j) :
    D.StableAt (baseLabel S) j t := by
  cases hr with
  | ordinary a hc A C hm => exact p.stable_of_return C hπ a hc A hm
  | twisted hτ A C hm => exact p.stable_of_twistedReturn C hπ hτ A hm

open _root_.MeasureTheory

private local instance (w : WeylLift S T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift S T) : BorelSpace w.domain := ⟨rfl⟩

variable [MeasurableSpace S.zeroLevi.zeroGroup] [BorelSpace S.zeroLevi.zeroGroup]
  {μ : Measure S.zeroLevi.zeroGroup} {k : Dual ℝ S.splitPart → ℂˣ}
  {x : S.ComplexDual} {N : j.lift.MeromorphicFamily (onZero π) x}
  {Ω : ∀ z, Whittaker.functionals U χ (Ind S (onZero π) z)}
  {Ω' : ∀ z, Whittaker.functionals U χ (Ind j.pair (j.lift.act (onZero π)) z)}

theorem whittaker_of_return (h : CuspidalJacquetExistence.{u,v,b}) (d : InducingDatum π t μ)
    (hr : D.CompactReturn π ℓ j)
    (hq : ∀ α ∈ (labeling S).crossings (baseLabel S) j, ((q α : ℝ) : ℂ) = (k α : ℂ))
    (hn : N.ByIntegral (B.labelMeasure r j) (D.pinnedProduct k j))
    (e : EntireJacquet (cells (baseLabel S)) χ (onZero π) ℓ.toLinearMap Ω)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.WhittakerEquation (onZero π) t (N.op t) (Ω t) (Ω' (j.lift.parameter t)) :=
  p.whittaker h d.imaginary (p.stable d.scalar hr) hq hn e e'

theorem exceptional_of_return (h : CuspidalJacquetExistence.{u,v,b}) (d : InducingDatum π t μ)
    (hr : D.CompactReturn π ℓ j)
    (hq : ∀ α ∈ (labeling S).crossings (baseLabel S) j, ((q α : ℝ) : ℂ) = (k α : ℂ))
    (hn : N.ByIntegral (B.labelMeasure r j) (D.pinnedProduct k j))
    {ε : CompactLabel S} (he : (labeling S).pos (baseLabel S) = (labeling S).pos ε)
    (hε : ε.lift.Carries) {L} (e : EntireJacquet (cells ε) χ (ε.lift.act (onZero π)) ℓ.toLinearMap L)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.ExceptionalEquation (onZero π) t ε.lift hε (N.op t)
      (L (ε.lift.parameter t)) (Ω' (j.lift.parameter t)) :=
  p.exceptional h d.imaginary (p.stable d.scalar hr) hq hn he hε e e'

end SplitPresentation
end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
