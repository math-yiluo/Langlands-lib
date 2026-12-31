import Langlands.Ngo.Nonstandard.ContactIncidence
import Langlands.Ngo.Nonstandard.KostantAffineDimension

/-! # Prescribed jets outside Levi images and multiple contact -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v i j
open AlgebraicGeometry CategoryTheory TensorProduct Langlands.GroupScheme
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.Picard
open scoped CategoryTheory.MonObj ENat

namespace Langlands.Ngo.Nonstandard
open Hitchin
variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {C : Over X.left} {n N : ℕ}

namespace KostantSection
variable {G : GroupScheme (Spec (.of k))} [IsAffineHom G.X.hom] (p : SplitPinning G)
    (D : LineBundle X.left) {σ : Type u}

/-- A point coming from a split section space with an equal-rank proper
root subsystem. Only the numerical features of the subsystem are needed. -/
def SubsystemImage (x : (affine k σ).left) : Prop :=
  ∃ (H : GroupScheme (Spec (.of k))) (_ : IsAffineHom H.X.hom) (q : SplitPinning H),
    GoodCharacteristic k q.base ∧
    Module.finrank ℤ (characterLattice q.torus) = Module.finrank ℤ (characterLattice p.torus) ∧
    ∃ S : Set p.rootIndex, S ≠ Set.univ ∧ (∀ i ∈ S, p.rootDatum.reflectionPerm i i ∈ S) ∧
      Nonempty (q.rootIndex ≃ S) ∧
      ∃ (C' : Over X.left) (τ : Type u) (_ : Fintype τ)
        (_ : (schemeYoneda (Spec (.of k))).obj (affine k τ) ≅ base X C')
        (_ : SplitPresentation X q D C') (f : affine k τ ⟶ affine k σ) (z : (affine k τ).left),
        f.left z = x

variable {p D}

theorem SubsystemImage.parametrized [Finite k] [Fintype σ] [IsProper X.hom]
    [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
    (hc : GoodCharacteristic k p.base) (hd : 0 ≤ Curve.degree X D)
    (hg : 2 * (Curve.genus X : ℤ) - 2 < Curve.degree X D)
    (e : (schemeYoneda (Spec (.of k))).obj (affine k σ) ≅ base X C)
    (L : SplitPresentation X p D C) {x : (affine k σ).left} (hx : SubsystemImage p D x) :
    LeviImage.Parametrized (Curve.degree X D).toNat x := by
  obtain ⟨H, _, q, hc', hr, S, hs, st, ⟨roots⟩, C', τ, _, e', L', f, z, rfl⟩ := hx
  exact image_bound X p D q hc hc' hd hg hr S hs st roots e e' L L' f z

end KostantSection

attribute [local instance] CameralJetCoordinates.finite CameralJetCoordinates.add
  CameralJetCoordinates.mod CameralJetCoordinates.finV LinearJetFiber.addV LinearJetFiber.modV
  LinearJetFiber.finV LinearJetFiber.addW LinearJetFiber.modW
  CameralChartData.affine CameralChartData.finiteI CameralChartData.characters
  CameralChartData.cocharacters CameralChartData.group

namespace CameralJetCoordinates
variable (J : CameralJetCoordinates X C n N) (h : Function.Surjective J.ev) (w₀ : J.Index → k)
    (O : (Spec (.of (MvPolynomial (J.fiber h w₀).σ k))).Opens)

/-- Test the complement of the open only on vectors realizing the prescription. -/
def CoveredBy (e : (schemeYoneda (Spec (.of k))).obj (J.ambient h w₀) ≅ base X C)
    (R : (J.ambient h w₀).left → Prop) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (v : Ω ⊗[k] J.V),
    J.ev.baseChange Ω v = (1 : Ω) ⊗ₜ[k] w₀ →
    (J.fiber h w₀).vector v (IsLocalRing.closedPoint Ω) ∉ O →
      R ((J.fiber h w₀).vector v (IsLocalRing.closedPoint Ω)) ∨
        MovingJet.HasContact e J.ι n N ((J.fiber h w₀).vector v)

/-- The exceptional points admit affine parametrizations with a dimension gap. -/
def HasLeviCharts (d : ℕ) : Prop :=
  ∃ e, J.CoveredBy h w₀ O e (LeviImage.Parametrized d)

variable {J h w₀ O}

theorem HasLeviCharts.contact {d : ℕ} (hl : J.HasLeviCharts h w₀ O d)
    (gap : n * Fintype.card (J.ι × Fin N) < d) : J.HasContactCharts h w₀ O := by
  obtain ⟨e, cover⟩ := hl
  refine ⟨e, {x | LeviImage.Parametrized d x}, lt_of_lt_of_le ?_
    (LeviImage.codim (d := d) (fun _ hx => hx)), ?_⟩
  · exact_mod_cast gap
  · intro Ω _ _ _ v hv ho hs
    exact (cover Ω v hv ho).resolve_left hs

open KostantSection in
theorem CoveredBy.split [Finite k] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
    [GeometricallyConnected X.hom] {G : GroupScheme (Spec (.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {D : LineBundle X.left} (hc : GoodCharacteristic k p.base)
    (hd : 0 ≤ Curve.degree X D) (hg : 2 * (Curve.genus X : ℤ) - 2 < Curve.degree X D)
    {e : (schemeYoneda (Spec (.of k))).obj (J.ambient h w₀) ≅ base X C}
    (L : SplitPresentation X p D C) (cover : J.CoveredBy h w₀ O e (SubsystemImage p D)) :
    J.HasLeviCharts h w₀ O (Curve.degree X D).toNat := by
  refine ⟨e, ?_⟩
  intro Ω _ _ _ v hv ho
  exact (cover Ω v hv ho).imp_left (fun hx => hx.parametrized hc hd hg e L)

end CameralJetCoordinates

namespace CameralChartData

theorem leviThreshold [Finite k] [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (H : CameralChartData.{u,v,i,j} X) (n N : ℕ) (hN : 2 ≤ N) :
    ∃ d : ℤ, ∀ D : LineBundle X.left, d ≤ Curve.degree X D →
      ∀ (J : CameralJetCoordinates X (H.E.twistedBase D) n N),
      Function.Surjective J.ev ∧
      ∀ (h : Function.Surjective J.ev) (w₀ : J.Index → k)
        (O : (Spec (.of (MvPolynomial (J.fiber h w₀).σ k))).Opens),
        n * Fintype.card (J.ι × Fin N) < (Curve.degree X D).toNat →
        J.HasLeviCharts h w₀ O (Curve.degree X D).toNat → J.HasSection h w₀ O := by
  obtain ⟨d, hd⟩ := H.incidenceThreshold n N
  refine ⟨d, ?_⟩
  intro D hD J
  obtain ⟨he, hs⟩ := hd D hD J
  exact ⟨he, fun h w₀ O gap hl => hs h w₀ O ((hl.contact gap).incidence hN)⟩

end CameralChartData
end Langlands.Ngo.Nonstandard
