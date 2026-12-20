import Langlands.Ngo.DeltaCodimension.SectionIncidence
import Langlands.Ngo.DeltaCodimension.LocalBoundProof
import Langlands.Ngo.DeltaStrataProof
import Langlands.Ngo.Hitchin.LinearFlatJetEvaluation
import Langlands.Ngo.Hitchin.SmoothCurveFormalDisc
import Langlands.AlgebraicGeometry.OpenBlockEvaluationProof
import Langlands.AlgebraicGeometry.PositiveSupportProof

/-! # Incidence of positive local defects on a scheme of sections -/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.AffineJet Langlands.AlgebraicGeometry Langlands.RootValuation
open scoped ENat

universe u v w z

namespace Langlands.Ngo.DeltaCodimension

open Hitchin

/-- Lifting the coordinate index preserves the jet point up to a renaming isomorphism. -/
private theorem coheight_up {K Ω : Type u} [Field K] [Field Ω] (φ : K →+* Ω) (r N : ℕ)
    (a : ULift.{u} (Fin r) → PowerSeries Ω) :
    Order.coheight (point φ (truncate N (fun i => a (ULift.up i)))) =
      Order.coheight (point φ (truncate N a)) := by
  let e : Fin r × Fin N ≃ ULift.{u} (Fin r) × Fin N :=
    Equiv.prodCongr Equiv.ulift.symm (Equiv.refl _)
  let g := (MvPolynomial.renameEquiv K e).toRingEquiv.toCommRingCatIso
  have he : Spec.map g.hom (point φ (truncate N a)) =
      point φ (truncate N (fun i => a (ULift.up i))) := by
    apply PrimeSpectrum.ext
    ext f
    change MvPolynomial.eval₂Hom φ (truncate N a) (MvPolynomial.rename e f) = 0 ↔ _
    rw [MvPolynomial.eval₂Hom_rename]
    rfl
  rw [← he]
  exact coheight_eq_of_isOpenImmersion (Spec.map g.hom)

/-- The finite positive support is unique on every geometric lift. -/
private theorem delta_eq_total {B : Scheme.{u}} {X U : Over B}
    (W : GeometricWeight X U) (Δ : GeometricDeltaFunction U.left)
    (hΔ : DeltaExtensionInvariant U.left Δ)
    (hs : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (b : Spec (.of Ω) ⟶ U.left),
      ∃ s : Finset (Over.mk (b ≫ U.hom) ⟶ X),
        (∀ x, x ∈ s ↔ 0 < W Ω b x) ∧ ∑ x ∈ s, W Ω b x = Δ Ω b) (d : ℕ) :
    deltaStratum (A := U.left) (deltaAtPoint U.left Δ) d = totalWeightLocus W d := by
  ext p
  rw [(deltaGeometricPoint U.left Δ hΔ).1 p d]
  constructor
  · rintro ⟨Ω, _, _, b, hb, hd⟩
    obtain ⟨s, hp, he⟩ := hs Ω b
    exact ⟨Ω, inferInstance, inferInstance, b, hb, s, hp, he.trans hd⟩
  · rintro ⟨Ω, _, _, b, hb, s, hp, hd⟩
    obtain ⟨t, ht, he⟩ := hs Ω b
    have : t = s := Finset.ext fun x => (ht x).trans (hp x).symm
    subst t
    exact ⟨Ω, inferInstance, inferInstance, b, hb, he.symm.trans hd⟩

set_option maxHeartbeats 1800000 in
theorem sectionIncidence : SectionIncidenceStatement.{u,v,w,z} := by
  intro k _ X _ _ _ ι _ M M' _ _ _ _ _ _ P _ β hchar c hc d
  -- Fix the jet length before choosing the degree threshold or any charts.
  let L := uniformLevel (Module.finrank ℤ M) d
  obtain ⟨d₀, h₀⟩ := linearFlatJetEvaluation k X c hc d L
  refine ⟨d₀.toNat, ?_⟩
  intro D hD A U _ e j _ W Δ hΔ hs charts
  have hd : d₀ ≤ Hitchin.Curve.degree X D := (Int.self_le_toNat _).trans hD.le
  dsimp only
  rw [delta_eq_total W Δ hΔ hs d]
  obtain ⟨cover, cost⟩ := positiveSupport.{u,u} _ X U W d
  refine ⟨cover, (cost ?_).2⟩
  intro Ω _ _ b n x _ hn _ hx K _ _ φ t y hb hy ht he
  -- The discs live over the configuration field, with centres lifting to the given marks.
  choose δ hδ using fun i => smoothCurveFormalDisc k X K t (y i) (ht i)
  have inj : Function.Injective (fun i => (δ i).point) := by
    intro i j h
    exact hy ((hδ i).symm.trans (h.trans (hδ j)))
  choose F τ hτ using fun i => charts K t (δ i) Ω φ b hb (x i)
    (by rw [hδ]; exact he i) (hx i).1
  let J := ULift.{u} (Fin (Module.finrank ℤ M))
  obtain ⟨ε, hflat, hε⟩ := h₀ D hd A e K t n hn δ inj L le_rfl J τ
  -- Restrict evaluation and read off its blocks at this geometric parameter.
  let εU := pullback.map U.hom t A.hom t j.left (𝟙 _) (𝟙 _) (by simp) (by simp) ≫ ε
  obtain ⟨hu, hblock⟩ := openBlockEvaluation.{u,u} _ U A j K t (J × Fin L) n ε
  refine ⟨J × Fin L, εU, hu, ?_⟩
  intro i
  let s := pointSection e (b ≫ j.left) (by simpa using hb :
    (b ≫ j.left) ≫ A.hom = Spec.map (CommRingCat.ofHom φ) ≫ t)
  let a := fun i => localArc φ (δ i) rfl (τ i) s
  have hb' := hblock Ω φ b hb (fun i => truncate L (a i))
    (hε Ω φ (b ≫ j.left) (by simpa using hb)) i
  dsimp only at hb' ⊢
  rw [hb']
  change (W Ω b (x i) : ℕ∞) + 1 ≤ Order.coheight (point φ (truncate L (a i)))
  rw [← coheight_up]
  have hK : GoodCharacteristic K β := by
    let : Algebra k K := (Spec.preimage t).hom.toAlgebra
    unfold GoodCharacteristic at hchar ⊢
    rwa [← Algebra.ringChar_eq k K]
  have bound := localBound.{z,u,u,v,w} K Ω φ ι M M' P β hK (F i) (fun j => a i (ULift.up j)) d
    (W Ω b (x i)) (hτ i) (hx i).1 (hx i).2
  rw [Nat.cast_add, Nat.cast_one] at bound
  exact bound

end Langlands.Ngo.DeltaCodimension
