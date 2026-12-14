import Langlands.BaseChange.Unitary.SimilitudeArchCut

/-! # Projected trace families for all single-place variations -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BaseChange.Unitary

open MeasureTheory HarmonicAnalysis TraceFormula.MultiPlace
open scoped CompactlySupported

namespace ProductTraceAction
variable {G D B H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [LocallyCompactSpace D]
  [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopology B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (d : G × D ≃ₜ* B) (θ : G ≃* G) (σ : H →L[ℂ] H)
variable {d θ σ} (A : ProductTraceAction d θ σ) (μ : Measure G) [μ.IsHaarMeasure]
  (ν : Measure B) [ν.IsHaarMeasure]

/-- A fixed postcomposition commuting with the first factor may be included in
its outside operator before imposing finite rank. -/
theorem projected_left (Q : H →L[ℂ] H) (hQ : ∀ g, Commute Q (A.π (d (g, 1))))
    (w : D → ℂ) (F : SchwartzBruhat G → C_c(B, ℂ))
    (hF : ∀ f p, F f (d p) = f p.1 * w p.2)
    (R : SchwartzBruhat G → H →L[ℂ] H)
    (hR : ∀ f x, R f x = Q (∫ b, F f b • A.π b (σ x) ∂ν))
    (hfin : ∀ f, FiniteDimensional ℂ (R f).toLinearMap.range) :
    Nonempty (ProjectedAction μ θ R) := by
  obtain ⟨η, hη, hm⟩ := exists_productHaar d μ ν
  let P := A.π.comp d.toMonoidHom
  let L := P.comp (MonoidHom.inl G D)
  let U := P.comp (MonoidHom.inr G D)
  have hP (x : H) : Continuous (fun p => P p x) := (A.continuous x).comp d.continuous
  have hL (x : H) : Continuous (fun g => L g x) :=
    (hP x).comp (continuous_id.prodMk continuous_const)
  have hU (x : H) : Continuous (fun z => U z x) :=
    (hP x).comp (continuous_const.prodMk continuous_id)
  let Y := integrate η U (fun z => A.isometry (d (1, z))) (fun x => (hU x).aestronglyMeasurable) w
  have hcomm (g : G) : Commute (L g) Y := by
    apply commute_integrate
    intro z
    have he : Commute (g, (1 : D)) ((1 : G), z) := by
      change (g, (1 : D)) * ((1 : G), z) = ((1 : G), z) * (g, (1 : D))
      simp
    exact he.map P
  refine ⟨⟨L, fun g => A.isometry (d (g, 1)), hL, (Q * Y).comp σ, ?_, A.inverseContinuous, ?_, hfin⟩⟩
  · intro g x
    change (Q * Y) (σ (A.π (d (g, 1)) x)) = L (θ g) ((Q * Y) (σ x))
    rw [A.twist]
    have he : Commute (Q * Y) (L (θ g)) := (hQ _).mul_left (hcomm (θ g)).symm
    exact congrArg (fun T : H →L[ℂ] H => T (σ x)) he.eq
  · intro f x
    have he := integrate_equiv d (μ.prod η) ν hm A.π A.isometry A.continuous (F f)
    have he' : (F f : B → ℂ) ∘ d = fun p => f p.1 * w p.2 := funext (hF f)
    rw [he'] at he
    have hp := integrate_prod μ η P (fun p => A.isometry (d p)) hP f w
    have heq := congrArg (Q * ·) (he.trans hp)
    have hq := commute_integrate μ L (fun g => A.isometry (d (g, 1)))
      (fun z => (hL z).aestronglyMeasurable) Q hQ f
    erw [← mul_assoc, hq.eq, mul_assoc,
      integrate_eq ν _ _ _ (F f) ((F f).continuous.integrable_of_hasCompactSupport (F f).hasCompactSupport),
      integrate_eq μ _ _ _ f (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)] at heq
    rw [hR]
    exact congrArg (fun T : H →L[ℂ] H => T (σ x)) heq

end ProductTraceAction
end Langlands.BaseChange.Unitary

open AlgebraicGeometry CategoryTheory MeasureTheory Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.HarmonicAnalysis
open Langlands.GroupScheme Langlands.TraceFormula Langlands.Hecke.TestFunction
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.PositiveRealTorus
open Langlands.TraceFormula.AdelicGroupAutomorphism
open Langlands.Global.RankinSelbergGlobal.UnipotentClass (prodCongr)
open scoped CategoryTheory.MonObj CompactlySupported NumberField Classical

namespace Langlands.BaseChange.Unitary.SimilitudeTensorTest

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {S : Finset (Langlands.Global.FinitePlace k)} {U : SimilitudeTensorLevel k G S}
  (f : SimilitudeTensorTest k G U) {v : Langlands.Global.FinitePlace k}
  {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  (c : X ≃ₜ* PlaceGroupPoints k G (.inr v))

local notation "A" => AdelicGroupPoints k G
variable [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (dx : Measure X) [dx.IsHaarMeasure] {i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
  (d : SimilitudeTraceNormalization k G i)
local notation "T" => Gm (Spec (CommRingCat.of k))
local notation "e" => splitTorus.gmIso (Spec (CommRingCat.of k))
local notation "μQ" => positiveRationalQuotientHaarMeasure k G T i
local notation "E" => Lp ℂ 2 μQ

local notation "P" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (atPlace k G (.inr v)))

/-- Vary the local factor with the same orthogonal projection at infinity. -/
def cutFamily (hv : v ∈ S) (J : E →L[ℂ] E) (b : SchwartzBruhat X) : E →L[ℂ] E :=
  f.archCut d * f.placeFamily c d hv J b

omit [IsTopologicalGroup X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] in
theorem finiteDimensional_cutFamily (hv : v ∈ S) (J : E →L[ℂ] E) (b : SchwartzBruhat X) :
    FiniteDimensional ℂ (f.cutFamily c d hv J b).toLinearMap.range := by
  let u := pullback c.symm.toHomeomorph b
  obtain ⟨K, hK, he, _, g, ha, hb⟩ := similitudeRefinedTensor U (fun _ => MonoidHom.id _)
    f.arch (Function.update f.atFinite v u) (fun _ => continuous_id) 1 Nat.one_pos
    (fun _ _ => rfl) (fun _ _ => Subgroup.map_id _) f.archConvolutions (by
      intro w hw z
      rw [Function.update_of_ne (show w ≠ v from fun h => hw (h ▸ hv))]
      exact f.unitAway w hw z)
  have heq : g.archCut d = f.archCut d := by
    apply congrArg (fun T₁ : E →L[ℂ] E => (ContinuousLinearMap.id ℂ E - T₁).ker.starProjection)
      (show g.archOperator d = f.archOperator d from ?_)
    unfold archOperator
    erw [ha]
    rfl
  let Y := g.archCut d * similitudeIntegratedAction k G i d g.global
  let : FiniteDimensional ℂ Y.toLinearMap.range := g.finiteDimensional_cut d
  apply Submodule.finiteDimensional_of_le (S₂ := Y.toLinearMap.range)
  rintro _ ⟨x, rfl⟩
  refine ⟨J x, ?_⟩
  change g.archCut d (similitudeIntegratedAction k G i d g.global (J x)) =
    f.archCut d (similitudeIntegratedAction k G i d (f.vary hv u) (J x))
  rw [heq, f.vary_eq hv g u he ha hb]

/-- The projected family has a fixed outside intertwiner for all local tests. -/
theorem projected_cutFamily (hv : v ∈ S) (J : E →L[ℂ] E) (θ : X ≃* X)
    (hc : Continuous θ.symm)
    (hJ : ∀ g x, J (placeAction c d g x) = placeAction c d (θ g) (J x)) :
    Nonempty (ProjectedAction dx θ (f.cutFamily c d hv J)) := by
  let := d.finiteIndex
  let := d.rightInvariant
  have hP : IsClosed (P : Set A) := isClosed_singleton.preimage (atPlace k G (.inr v)).continuous
  let : LocallyCompactSpace P := hP.locallyCompactSpace
  let : SecondCountableTopology P := TopologicalSpace.Subtype.secondCountableTopology (P : Set A)
  let : BorelSpace P := Subtype.borelSpace (· ∈ P)
  let a : ProductTraceAction (placeProduct c) θ J := {
    π := haarQuotientL2BoundedRightAction k G T i d.injective PUnit e d.central
    isometry := norm_haarQuotientL2BoundedRightAction k G T i d.injective PUnit e d.central
    continuous := fun x => (haarQuotientL2OrbitMap k G T i d.injective PUnit e d.central x).continuous
    twist := hJ
    inverseContinuous := hc }
  have hQ (g : X) : Commute (f.archCut d) (a.π (placeProduct c (g, 1))) := by
    let y := ofPlace k G (.inr v) (c g)
    have he : placeProduct c (g, 1) = ofFinite k G (finite k G y) := by
      change y * 1 = _
      rw [mul_one, ofFinite_eq_pair, ← show infinite k G y = 1 from infinite_ofPlace_finite k G v _,
        pair_projections]
    rw [he]
    exact f.cut_commutes_finite d _
  exact a.projected_left dx Measure.haar (f.archCut d) hQ (fun z => f.outsideValue v z)
    (fun b => f.vary hv (pullback c.symm.toHomeomorph b)) (f.vary_product c hv)
    _ (fun _ _ => rfl) (f.finiteDimensional_cutFamily c d hv J)

omit [IsTopologicalGroup X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] in
/-- On tests at the prescribed level and for a projected real factor, the
result is the original operator, including the prescribed twist. -/
theorem cutFamily_eq (hv : v ∈ S) (J : E →L[ℂ] E) (b : SchwartzBruhat X)
    (K : Subgroup X) (hK : ∀ x ∈ U.level v, c.symm x ∈ K) (hb : b ∈ biInvariant K K)
    {I : Type} [Fintype I] {n : ℕ} (hG : IsConnectedReductive G)
    (a : SimilitudeArchimedeanChart (k := k) (G := G) i I n) (ha : a.AtLevel U)
    (p : SimilitudeArchimedeanSector I n) (hf : IsSimilitudeArchimedeanProjection a p f.arch) :
    f.cutFamily c d hv J b = f.placeFamily c d hv J b := by
  let u := pullback c.symm.toHomeomorph b
  let g : SimilitudeTensorTest k G U := ofFactors U f.arch (Function.update f.atFinite v u)
    (by
      intro w x y z
      by_cases hw : w = v
      · subst w
        rw [Function.update_self]
        change b (c.symm (x.val * z * y.val)) = b (c.symm z)
        rw [map_mul, map_mul]
        exact (hb.2 ⟨_, hK y y.property⟩ _).trans (hb.1 ⟨_, hK x x.property⟩ _)
      · rw [Function.update_of_ne hw]
        exact f.biLevel w x y z)
    (by
      intro w hw z
      rw [Function.update_of_ne (show w ≠ v from fun h => hw (h ▸ hv))]
      exact f.unitAway w hw z) f.archConvolutions
  have he : f.vary hv u = g.global := f.vary_eq hv g u (fun _ _ => rfl) rfl rfl
  have ht := g.cut_eq_of_projection d hG a ha p hf
  change f.archCut d * (similitudeIntegratedAction k G i d (f.vary hv u) * J) =
    similitudeIntegratedAction k G i d (f.vary hv u) * J
  rw [he, ← mul_assoc, show f.archCut d = g.archCut d from rfl, ht]

end Langlands.BaseChange.Unitary.SimilitudeTensorTest
