import Langlands.Endoscopy.GenericIntertwining.CellRayPair
import Langlands.Endoscopy.GenericIntertwining.EmptyStep
import Langlands.Endoscopy.GenericIntertwining.WeylCosetChart

/-! # Same-Levi gallery products on domains of absolute convergence -/

noncomputable section
open Filter Topology MeasureTheory
namespace Langlands.Endoscopy.GenericIntertwining
open QuotientIntegration WeylProductCoordinates

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {M : Subgroup G} {P Q R : LeviParabolic M}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ M V}
    {I : SameLeviFamily M τ}

namespace LeviParabolic

theorem IntegralAtOne.diagonal (hM : IsClosed (M : Set G)) (hs : IsSmooth τ)
    [MeasurableSpace (WeylQuotient P.N P.N 1)] {μ : Measure (WeylQuotient P.N P.N 1)}
    [IsProbabilityMeasure μ] (h : P.IntegralAtOne P τ μ (I P P))
    (f : P.toParabolic.sections τ) : I P P f = f := by
  let : Subsingleton (WeylQuotient P.N P.N 1) :=
    (P.direct_transports P).conjugator.subsingleton_domain
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨H, hH, ht⟩ := h.realizes f g
  refine ht.unique (Plancherel.StandardIntertwining.compactCofinal hM) hs ?_
  have he : H = fun _ => P.toParabolic.eval τ f g := by
    funext x
    rw [Subsingleton.elim x (Quotient.mk _ (1 : P.N)), hH]
    simp
  rw [he]
  intro ℓ
  exact ⟨integrable_const _, by rw [integral_const, probReal_univ, one_smul]; rfl⟩

variable [MeasurableSpace (WeylQuotient P.N Q.N 1)] [MeasurableSpace (WeylQuotient Q.N R.N 1)]
    [MeasurableSpace (WeylQuotient P.N R.N 1)] {μ : Measure (WeylQuotient P.N Q.N 1)}
    {ν : Measure (WeylQuotient Q.N R.N 1)} {ξ : Measure (WeylQuotient P.N R.N 1)}

/-- Multiplication of representatives of the two successive radical quotients
realizes the specified measure on the long quotient. -/
structure MeasuredSplit (P Q R : LeviParabolic M)
    [MeasurableSpace (WeylQuotient P.N Q.N 1)] [MeasurableSpace (WeylQuotient Q.N R.N 1)]
    [MeasurableSpace (WeylQuotient P.N R.N 1)] (μ : Measure (WeylQuotient P.N Q.N 1))
    (ν : Measure (WeylQuotient Q.N R.N 1)) (ξ : Measure (WeylQuotient P.N R.N 1)) : Prop where
  first : SFinite μ
  second : SFinite ν
  chart : ∃ c : WeylProductCoordinates (P.directLift Q) (Q.directLift R),
    MeasurePreserving (c.chart (P.directLift R)) (μ.prod ν) ξ

/-- It suffices to compute one nonzero finite patch volume for invariant measures. -/
theorem MeasuredSplit.of_patch [T2Space G] [SecondCountableTopology G]
    [BorelSpace (WeylQuotient P.N Q.N 1)] [BorelSpace (WeylQuotient Q.N R.N 1)]
    [BorelSpace (WeylQuotient P.N R.N 1)] [IsLocallyFiniteMeasure μ]
    [IsLocallyFiniteMeasure ν] [IsLocallyFiniteMeasure ξ] [SFinite μ] [SFinite ν]
    (hf : (P.directLift Q).FactorsThrough (Q.directLift R))
    (hle : (P.directLift R).kernel ≤ (Q.directLift R).kernel)
    (hR : Jacquet.Localization.IsLimitOfCompactSubgroups R.N)
    (hμ : ∀ g : Q.N, MeasurePreserving (rightTranslate (P.directLift Q).kernel g) μ μ)
    (hν : ∀ g : R.N, MeasurePreserving (rightTranslate (Q.directLift R).kernel g) ν ν)
    (hξ : ∀ g : R.N, MeasurePreserving (rightTranslate (P.directLift R).kernel g) ξ ξ)
    (K : OpenSubgroup G) (h₀ : ξ (patch (P.directLift R) K.toSubgroup) ≠ 0)
    (hfin : ξ (patch (P.directLift R) K.toSubgroup) ≠ ⊤)
    (hvol : ξ (patch (P.directLift R) K.toSubgroup) =
      μ (firstPatch (P.directLift Q) (Q.directLift R) K) * ν (patch (Q.directLift R) K.toSubgroup)) :
    P.MeasuredSplit Q R μ ν ξ := by
  let p : LiftProduct (P.directLift Q) (Q.directLift R) (P.directLift R) :=
    ⟨1, Subgroup.one_mem _, by change (1 : G) = 1 * 1 * 1; simp⟩
  obtain ⟨c, _, _, hc⟩ := p.exists_measurePreserving hf hle hR μ ν ξ hμ hν hξ K h₀ hfin hvol
  exact ⟨inferInstance, inferInstance, c, hc⟩

set_option maxHeartbeats 600000 in
/-- Weak Fubini on the product chart. Absolute convergence of the single
integral gives exactly the scalar integrability needed on the product. -/
theorem MeasuredSplit.eq_comp (c : P.MeasuredSplit Q R μ ν ξ) (hM : IsClosed (M : Set G))
    (hs : IsSmooth τ) (ha : P.IntegralAtOne Q τ μ (I P Q)) (hb : Q.IntegralAtOne R τ ν (I Q R))
    (hw : P.IntegralAtOne R τ ξ (I P R)) (f : P.toParabolic.sections τ) :
    I P R f = I Q R (I P Q f) := by
  let := c.first
  let := c.second
  obtain ⟨u, hu⟩ := c.chart
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨H, hH, ht⟩ := hw.realizes f g
  obtain ⟨K, hK, hk⟩ := hb.realizes (I P Q f) g
  have ht' := LiftProduct.integral_chart (w := P.directLift R) (H := H) τ u hu ht
  refine ht'.unique (Plancherel.StandardIntertwining.compactCofinal hM) hs
    (hk.prod (fun ℓ => (ht' ℓ).1) ?_)
  refine Eventually.of_forall fun y => ?_
  obtain ⟨L, hL, hl⟩ := ha.realizes f (1⁻¹ * (u.v y : G) * g)
  have hy := hK (u.v y)
  rw [u.section_v] at hy
  have he : (fun x => H (u.chart (P.directLift R) (x, y))) = L := by
    funext x
    have hx := hL (u.u x)
    rw [u.section_u] at hx
    rw [WeylProductCoordinates.chart, hH, hx]
    congr 1
    change (1 : G)⁻¹ * (1 * (u.u x : G) * 1⁻¹ * (u.v y : G)) * g = _
    simp [mul_assoc]
  rw [he, hy]
  exact hl

end LeviParabolic

namespace SameLeviFamily
variable {Λ : Type*} [TopologicalSpace Λ] {S : Set (LeviParabolic M)}
    {d : LeviParabolic M → LeviParabolic M → ℕ} {π : Λ → Representation ℂ M V}
    {J : ∀ s, SameLeviFamily M (π s)}

/-- Each additive triple may use a different open set in the full parameter space. -/
structure LocalProducts (S : Set (LeviParabolic M)) (d : LeviParabolic M → LeviParabolic M → ℕ)
    (π : Λ → Representation ℂ M V) (J : ∀ s, SameLeviFamily M (π s)) : Prop where
  distance : ChamberDistance S d
  diagonal : ∀ P ∈ S, ∃ t : Λ, ∀ᶠ s in 𝓝 t, ∀ f, J s P P f = f
  split : ∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S, d P R = d P Q + d Q R →
    ∃ t : Λ, ∀ᶠ s in 𝓝 t, ∀ f, J s P R f = J s Q R (J s P Q f)

/-- A common convergence chamber based at each source, with fixed measures
for all of its length-additive factorizations. -/
structure ChamberIntegrals (S : Set (LeviParabolic M)) (d : LeviParabolic M → LeviParabolic M → ℕ)
    (π : Λ → Representation ℂ M V) (J : ∀ s, SameLeviFamily M (π s))
    [∀ A B : LeviParabolic M, MeasurableSpace (WeylQuotient A.N B.N 1)]
    (μ : ∀ A B : LeviParabolic M, Measure (WeylQuotient A.N B.N 1)) : Prop where
  distance : ChamberDistance S d
  unit : ∀ P ∈ S, IsProbabilityMeasure (μ P P)
  measured : ∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S, d P R = d P Q + d Q R →
    P.MeasuredSplit Q R (μ P Q) (μ Q R) (μ P R)
  based : ∀ P ∈ S, ∃ t : Λ, ∀ᶠ s in 𝓝 t, ∀ Q ∈ S, ∀ R ∈ S, d P R = d P Q + d Q R →
    Q.IntegralAtOne R (π s) (μ Q R) (J s Q R)

theorem ChamberIntegrals.products
    [∀ A B : LeviParabolic M, MeasurableSpace (WeylQuotient A.N B.N 1)]
    {μ : ∀ A B : LeviParabolic M, Measure (WeylQuotient A.N B.N 1)}
    (c : ChamberIntegrals S d π J μ) (hM : IsClosed (M : Set G)) (hs : ∀ s, IsSmooth (π s)) :
    LocalProducts S d π J where
  distance := c.distance
  diagonal P hp := by
    let := c.unit P hp
    obtain ⟨t, ht⟩ := c.based P hp
    refine ⟨t, ht.mono fun s h => ?_⟩
    exact LeviParabolic.IntegralAtOne.diagonal (I := J s) hM (hs s)
      (h P hp P hp (by rw [c.distance.self_eq_zero P hp, zero_add]))
  split P hp Q hq R hr hd := by
    obtain ⟨t, ht⟩ := c.based P hp
    refine ⟨t, ht.mono fun s h => ?_⟩
    exact (c.measured P hp Q hq R hr hd).eq_comp (I := J s) hM (hs s)
      (h P hp Q hq (by rw [c.distance.self_eq_zero P hp, zero_add])) (h Q hq R hr hd)
      (h P hp R hr (by rw [c.distance.self_eq_zero P hp, zero_add]))

end SameLeviFamily
end Langlands.Endoscopy.GenericIntertwining
