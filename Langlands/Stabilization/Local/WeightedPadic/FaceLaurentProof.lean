import Langlands.Stabilization.Local.WeightedPadic.FaceLaurent
import Langlands.Stabilization.Local.WeightedPadic.FaceTransportProof
import Langlands.Stabilization.Local.WeightedPadic.LaurentMatrices

/-! # Rational dependence of the relative limit on the spectral parameter -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open WeightedReal TraceFormula.Ordinary.WeightedCharacter BanachWeight
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v r

namespace FaceLaurent

variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B} {S : Set (RealTorus Λ)}

private theorem inverse_at_base {Y : Type*} [Zero Y] [TopologicalSpace Y]
    {H K : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
    {J : RealTorus Λ → H →L[ℂ] K} {O : RealTorus Λ → K →L[ℂ] H}
    (hJ : Operator (Y := Y) S (fun s _ => J s)) (hO : Operator (Y := Y) S (fun s _ => O s))
    (hu : ∀ s ∈ S, (J s).IsInvertible ∧ IsUnit ((O s).comp (J s))) :
    Operator (Y := Y) S (fun s _ => (J s).inverse) := by
  have he (s) (hs : s ∈ S) : (Ring.inverse ((O s).comp (J s))).comp (O s) = (J s).inverse := by
    ext x
    obtain ⟨y, rfl⟩ := (hu s hs).1.surjective x
    rw [(hu s hs).1.inverse_apply_self]
    change (Ring.inverse ((O s).comp (J s)) * (O s).comp (J s)) y = y
    rw [Ring.inverse_mul_cancel _ (hu s hs).2]
    rfl
  intro i j
  obtain ⟨n, d, hn, hd, h⟩ :=
    (((hO.comp hJ).ringInverse (fun _ _ => continuousAt_const) (fun s hs => (hu s hs).2)).comp hO) i j
  refine ⟨n, d, hn, hd, fun s hs => ?_⟩
  simpa only [he s hs] using h s hs

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {C : RationalChambers L e R a} {τ : TemperedOmega.{u} M}
  {N : OpenSubgroup (rationalPoints X.G)} {D : C.Block τ}

private theorem shift_continuous (C : RationalChambers L e R a) : Continuous C.shift := by
  apply QuotientAddGroup.continuous_mk.comp
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro x
  exact continuous_id.clm_apply (continuous_const (y := C.realize x))

set_option maxHeartbeats 850000 in
private theorem chamber (hD : C.IsWeightBlock τ N D S) {P : Finset B}
    (hP : P ∈ parabolics R a) :
    Operator S (fun s ℓ => RegularWeight.chamber a (D.J s) (D.opp s) P ℓ) := by
  obtain ⟨fin, _, _, _, J, O, _, _, _, _, _, hr, hj⟩ := hD.2.2.2.2.2.1 ⟨P, hP⟩
  let : FiniteDimensional ℂ (D.K P) := fin
  have h (φ : StrongDual ℝ a → StrongDual ℝ a) (hc : Continuous φ) (hz : φ 0 = 0) :
      Operator S (fun s ℓ => D.J s P (φ ℓ)) ∧ Operator S (fun s ℓ => D.opp s P (φ ℓ)) := by
    have hz' : C.shift (φ 0) = 0 := by rw [hz]; rfl
    have hJ (s ℓ) : D.J s P ℓ = J.imaginary (s + C.shift ℓ) := (hj s ℓ).1
    have hO (s ℓ) : D.opp s P ℓ = O.imaginary (s + C.shift ℓ) := (hj s ℓ).2
    simp only [hJ, hO]
    have ht := ((shift_continuous C).comp hc).continuousAt (x := 0)
    exact ⟨Operator.imaginary J (C.shift ∘ φ) ht hz' (fun _ hs => (hr hs).1),
      Operator.imaginary O (C.shift ∘ φ) ht hz' (fun _ hs => (hr hs).2)⟩
  have hd (s) (hs : s ∈ S) := (hD.2.2.2.2.2.2.2.2 s hs).1
  have hu (s) (hs : s ∈ S) := (hd s hs).base P hP
  obtain ⟨hJ, hO⟩ := h (fun _ => 0) continuous_const rfl
  let half := fun ℓ : StrongDual ℝ a => (2 : ℝ)⁻¹ • ℓ
  have hh : Continuous half := (continuous_const (y := (2 : ℝ)⁻¹)).smul continuous_id
  have hz : half 0 = 0 := smul_zero _
  obtain ⟨hJ', hO'⟩ := h half hh hz
  have hprod := hO'.comp hJ'
  have hinv := hprod.ringInverse (by
    intro s hs
    obtain ⟨hf, hg⟩ := (hd s hs).smooth.self_of_nhds P hP
    have hc := hg.continuousAt.clm_comp hf.continuousAt
    exact (show ContinuousAt (fun ℓ => (D.opp s P ℓ).comp (D.J s P ℓ)) (half 0) by
      rw [hz]; exact hc).comp hh.continuousAt) (by
    intro s hs
    rw [hz]
    exact (hu s hs).2)
  exact ((hO.comp hJ).comp hinv).comp
    ((inverse_at_base hJ hO hu).comp (h id continuous_id rfl).1)

private theorem trace_sum (hD : C.IsWeightBlock τ N D S) {Q : Finset B} (hQ : Q ∈ faces R a)
    (A : Finset Λ) (T : Λ → D.H →L[ℂ] D.H) :
    Fraction S (fun s => cM (leviRoots R Q) a (fun P ℓ => weightedBlock
      (RegularWeight.chamber a (D.J s) (D.opp s) (Q ∪ P) ℓ) (∑ x ∈ A, phase x s • T x))) := by
  refine Fraction.sum (parabolics (leviRoots R Q) a) (fun P s ℓ => weightedBlock
    (RegularWeight.chamber a (D.J s) (D.opp s) (Q ∪ P) ℓ) (∑ x ∈ A, phase x s • T x) *
    (theta a P ℓ)⁻¹) ?_
  intro P hP
  have h := chamber hD (union_mem_parabolics C.A.roots hQ hP)
  exact (h.comp (Operator.polynomial A T)).trace.mul (Fraction.coeff _)

open private Langlands.Stabilization.Local.WeightedPadic.FaceTransport.pairing from
  Langlands.Stabilization.Local.WeightedPadic.FaceTransportProof

private theorem limit {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {c : Finset B → StrongDual ℝ a → H →L[ℂ] H}
    (hR : IsRootSet R) (ha : IsLeviSpace R a) {Q : Finset B} (hQ : Q ∈ faces R a)
    (hc : SmoothGerm R a c) (T : H →L[ℂ] H) :
    HasWeight (leviRoots R Q) a (fun P ℓ => weightedBlock (c (Q ∪ P) ℓ) T)
      (faceWeight R a (fun P ℓ => weightedBlock (c P ℓ) T) Q) := by
  have hr := isRootSet_leviRoots hR hQ
  have hl := isLeviSpace_leviRoots_of_mem_faces hR ha hQ
  have : NeBot (𝓝[{ℓ : StrongDual ℝ a | ∀ P ∈ parabolics (leviRoots R Q) a,
      theta a P ℓ ≠ 0}] 0) :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_theta_domain hr hl 0)
  let := FiniteDimensional.complete ℂ H
  obtain ⟨F, -, -, -, hw⟩ := banachWeight _ a hr hl _ (FaceTransport.restrict_germ hR hQ hc)
  have hh := hw (Langlands.Stabilization.Local.WeightedPadic.FaceTransport.pairing T)
  unfold HasWeight at hh
  have he : faceWeight R a (fun P ℓ => weightedBlock (c P ℓ) T) Q = (Langlands.Stabilization.Local.WeightedPadic.FaceTransport.pairing T) (F 0) :=
    hh.limUnder_eq
  rw [he]
  exact hh

end FaceLaurent

theorem faceLaurent : FaceLaurentStatement.{u,v,r} := by
  intro F _ _ _ _ X M L E _ _ Λ e B _ _ _ R a C τ N D S hD Q hQ A T f
  have hr := isRootSet_leviRoots C.A.roots hQ
  have hl := isLeviSpace_leviRoots_of_mem_faces C.A.roots C.A.flat hQ
  have : NeBot (𝓝[regular (leviRoots R Q) a] 0) :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_theta_domain hr hl 0)
  refine (FaceLaurent.trace_sum hD hQ A T).limit (𝓝[regular (leviRoots R Q) a] 0)
    nhdsWithin_le_nhds f ?_
  intro s hs
  have hd := (hD.2.2.2.2.2.2.2.2 s hs).1
  exact FaceLaurent.limit C.A.roots C.A.flat hQ
    (regularWeight R a C.A.roots C.A.flat _ _ hd).2.1 (∑ x ∈ A, phase x s • T x)

end Langlands.Stabilization.Local.WeightedPadic
