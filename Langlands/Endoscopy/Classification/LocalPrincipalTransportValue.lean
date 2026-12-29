import Langlands.Endoscopy.Classification.LocalPrincipalTransport
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicOrbit
import Langlands.BaseChange.Unitary.SaturatedOrbitMass
import Langlands.BaseChange.TraceDistributionHaarScaling

noncomputable section
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open MeasureTheory HarmonicAnalysis SimultaneousTransfer BaseChange BaseChange.Unitary TraceFormula
open scoped Classical ENNReal
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe g b

variable {G : LocalGroup.{g}} {M : LocalGroup.{b}} {θ : MulAut G.X} {τ : MulAut M.X}

private abbrev hits (x : Orbit G θ) (J : OpenSubgroup G.X) (f : SchwartzBruhat G.X) :=
  saturatedFixedCosets θ.toMonoidHom x.point J.toSubgroup {u | f u ≠ 0}

private abbrev cent (x : Orbit G θ) := twistedCentralizer θ.toMonoidHom x.point

private abbrev mass (x : Orbit G θ) (J : OpenSubgroup G.X) (f : SchwartzBruhat G.X) :=
  orbitMassSum (P := ↥(cent x)) (hits x J f) x.measure.dh

private theorem value_piece (x : Orbit G θ) {J : OpenSubgroup G.X}
    {f : SchwartzBruhat G.X} {c : ℂ} (hp : Piece θ J f c) :
    x.value f = x.discriminant * c * (G.haar.real (J : Set G.X) : ℂ) *
      ((mass x J f).toReal : ℂ) := by
  let := x.second
  let lc : LocallyCompactSpace (cent x) := x.measure.closed.locallyCompactSpace
  let sc : SecondCountableTopology (cent x) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let pm : TopologicalSpace.PseudoMetrizableSpace (cent x) :=
    TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology _
  let μ : Measure (cent x) := x.measure.dh
  let hμ : μ.IsHaarMeasure := x.measure.haar
  let hμ' : μ.IsMulRightInvariant := x.measure.rightInv
  let hreg : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let greg : G.haar.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let S := {u | f u ≠ 0}
  have hS : ∀ k ∈ J, ∀ s ∈ S, k⁻¹ * s * θ.toMonoidHom k ∈ S :=
    fun k hk s hs => (hp.2 s hs).2 k hk
  have he : (f : G.X → ℂ) = c • S.indicator (fun _ => (1 : ℂ)) := by
    funext u
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hu : f u ≠ 0
    · rw [Set.indicator_of_mem (show u ∈ S from hu), mul_one, (hp.2 u hu).1]
    · rw [Set.indicator_of_notMem (show u ∉ S from hu), mul_zero, not_not.mp hu]
  let ν : Measure (QuotientIntegration.LeftQuotient (cent x)) := x.measure.ν
  have hv : x.value f = x.discriminant *
      twistedOrbitalIntegral θ.toMonoidHom x.point ν f := by
    unfold Orbit.value SimultaneousTransfer.orbital twistedOrbitalIntegral
    congr 1
    apply integral_congr_ae
    refine Filter.Eventually.of_forall ?_
    intro q
    obtain ⟨t,rfl⟩ := Quotient.exists_rep q
    have ht : (TwistedSpace.ofAut θ).centralizer x.point ≤ (1 : G.X →* ℂˣ).ker := by
      intro y _; rfl
    rw [weightedOrbit, dite_eq_left ht]
    exact one_mul _
  rw [hv, he, twistedOrbitalIntegral_const_smul, twistedOrbitalIntegral_saturated _ _ J S hS,
    measure_saturatedPiece_eq θ.toMonoidHom x.point x.measure.closed J hp.1 S hS G.haar μ
      ν x.measure.compat, ENNReal.toReal_mul, Complex.ofReal_mul,
    measureReal_def, ← mul_assoc, ← mul_assoc]
  rfl

private theorem transport_mass (x : Orbit G θ) (y : Orbit M τ)
    (i : M.X →* G.X) (t : G.X) (J : OpenSubgroup G.X) (U : OpenSubgroup M.X)
    (f : SchwartzBruhat G.X) (φ : SchwartzBruhat M.X)
    (e : (TwistedSpace.ofAut τ).centralizer y.point ≃ₜ* (TwistedSpace.ofAut θ).centralizer x.point)
    (he : ∀ m, (e m).val * t = t * i m.val)
    (hp : MeasurePreserving e y.measure.dh x.measure.dh)
    (hu : ∀ m, m ∈ U ↔ i m ∈ J)
    (hit : ∀ m, f ((TwistedSpace.ofAut θ).conj (t * i m) x.point) ≠ 0 ↔
      φ ((TwistedSpace.ofAut τ).conj m y.point) ≠ 0)
    (cover : ∀ q, f ((TwistedSpace.ofAut θ).conj q x.point) ≠ 0 →
      ∃ m, ∃ k ∈ J, q = t * i m * k)
    (sat : ∀ a, f a ≠ 0 → ∀ k ∈ J, f ((TwistedSpace.ofAut θ).conj k a) ≠ 0) :
    mass y U φ = mass x J f := by
  have rel (a b : M.X) : (t * i a)⁻¹ * (t * i b) ∈ J ↔ a⁻¹ * b ∈ U := by
    rw [hu, map_mul, map_inv, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  let q : M.X ⧸ U.toSubgroup → G.X ⧸ J.toSubgroup :=
    Quotient.map' (fun m => t * i m) fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      exact (rel a b).mpr hab
  have mem (a : hits y U φ) : q a.val ∈ hits x J f := by
    obtain ⟨m,hm,hm'⟩ := a.property
    exact ⟨t * i m, congrArg q hm, (hit m).mpr hm'⟩
  let p : hits y U φ → hits x J f := fun a => ⟨q a.val,mem a⟩
  have bij : Function.Bijective p := by
    constructor
    · rintro ⟨_,a,rfl,ha⟩ ⟨_,b,rfl,hb⟩ hab
      have h : (QuotientGroup.mk (t * i a) : G.X ⧸ J.toSubgroup) =
          QuotientGroup.mk (t * i b) := congrArg Subtype.val hab
      exact Subtype.ext (QuotientGroup.eq.mpr ((rel a b).mp (QuotientGroup.eq.mp h)))
    · rintro ⟨_,a,rfl,ha⟩
      obtain ⟨m,k,hk,rfl⟩ := cover a ha
      have hm := sat ((TwistedSpace.ofAut θ).conj (t * i m * k) x.point) ha k⁻¹ (J.inv_mem hk)
      rw [← TwistedSpace.conj_mul, mul_inv_cancel_right] at hm
      refine ⟨saturatedCosetOfRep τ.toMonoidHom y.point U.toSubgroup {u | φ u ≠ 0} m
        ((hit m).mp hm), Subtype.ext ?_⟩
      change (QuotientGroup.mk (t * i m) : G.X ⧸ J.toSubgroup) = QuotientGroup.mk (t * i m * k)
      rw [QuotientGroup.eq, inv_mul_cancel_left]
      exact hk
  let μ : Measure (cent x) := x.measure.dh
  let hμ : μ.IsHaarMeasure := x.measure.haar
  let hμ' : μ.IsMulRightInvariant := x.measure.rightInv
  refine orbitMassSum_congr (P := ↥(cent y)) (Q := ↥(cent x)) y.measure.dh μ
    (Equiv.ofBijective p bij) e.toMulEquiv ?_ ?_
  · rintro a ⟨_,m,rfl,hm⟩
    apply Subtype.ext
    change (QuotientGroup.mk (t * i (a.val * m)) : G.X ⧸ J.toSubgroup) =
      QuotientGroup.mk ((e a).val * (t * i m))
    rw [map_mul, ← mul_assoc, ← mul_assoc]
    exact congrArg (fun g => (QuotientGroup.mk (g * i m) : G.X ⧸ J.toSubgroup)) (he a).symm
  · intro A
    exact (hp.measure_preimage_emb e.toHomeomorph.measurableEmbedding A).symm

theorem Descent.Transports.value_eq {P : Descent G θ M τ} {z : M.X} {x : Orbit G θ}
    {y : Orbit M τ} {f : SchwartzBruhat G.X} {φ : SchwartzBruhat M.X}
    (h : P.Transports z x y f φ) : x.value f = y.value φ := by
  obtain ⟨hz,t,J,U,c,d,ht,⟨e,he,hp⟩,hu,hf,hφ,hh,hq,hn⟩ := h
  have hit (m : M.X) : f ((TwistedSpace.ofAut θ).conj (t * P.chart.i m) x.point) ≠ 0 ↔
      φ ((TwistedSpace.ofAut τ).conj m y.point) ≠ 0 := by
    have hz' : (TwistedSpace.ofAut τ).conj m (z * y.point) =
        z * (TwistedSpace.ofAut τ).conj m y.point := by
      change m⁻¹ * (z * y.point) * τ m = z * (m⁻¹ * y.point * τ m)
      rw [← mul_assoc, Subgroup.mem_center_iff.mp hz m⁻¹]
      simp only [mul_assoc]
    rw [TwistedSpace.conj_mul, ht, ← P.inclusion (z * y.point), P.chart.conj_i, P.inclusion, hz']
    exact hh _
  have hm := transport_mass x y P.chart.i.toMonoidHom t J U f φ e he hp hu hit hq
    (fun a ha => (hf.2 a ha).2)
  rw [value_piece x hf, value_piece y hφ, hn, hm]

end Langlands.Endoscopy.Classification.PrincipalCuts
