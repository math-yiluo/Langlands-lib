import Langlands.Covering.CentralCoverEisensteinRegularInjectivityAnchor
import Langlands.Covering.CentralCoverEisensteinCompactAverage
import Langlands.Covering.CentralCoverEisensteinCompactComparison
import Langlands.Global.AdelicEisensteinRegularRegion
import Langlands.Global.EisensteinGenericInjectivity.MeromorphicDet
import Langlands.Analysis.Meromorphic.LocalScalarMeromorphy

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj Manifold Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.EisensteinGenericInjectivity

universe u v w

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))} {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
  (jU : parabolicUnipotentImage F p iU →* E)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

/-- On an open dense set, a linear relation among continued covering
Eisenstein series gives the corresponding relation among the inducing sections. -/
def CoverEisensteinGenericInjectivityStatement : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹IsAffine P.X.left›;
  have := ‹IsTopologicalGroup E›
  have := ‹IsAffineHom G.X.hom›
  IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
  IsFiniteCentralCovering π → IsRationalLift π σ → IsUnipotentLift π σ _ jU →
  ∀ {Index : Type w} [Fintype Index] (φ : Index → E → ℂ),
    (∀ i, IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
      (K.comap (ofInfinite F G).toMonoidHom) rho (φ i)) →
    ∀ (EP : Index → ComplexCharacterParameter F P → E → ℂ) (D : Set (ComplexCharacterParameter F P)),
      (∀ i g, IsMeromorphicInCoordinatesOn (fun lam => EP i lam g) D) →
      (∀ i, ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → EP i lam = eisensteinSeries hK π σ (φ i) lam) →
    ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P),
      ∃ O : Set (Fin n → ℂ), IsOpen O ∧ Dense O ∧ ∀ s ∈ O, e s ∈ D →
        ∀ c : Index → ℂ, (∀ g, ∑ i, c i * EP i (e s) g = 0) → ∀ g, ∑ i, c i * φ i g = 0

set_option maxHeartbeats 6500000 in
theorem coverEisensteinGenericInjectivity : CoverEisensteinGenericInjectivityStatement.{u, v, w}
    r hA hT hK π σ jU rho hsmooth hcalc := by
  intro hG hU hπ hσ hjU Index _ φ hφ EP D hEP hAgree n e
  classical
  let : Smooth G.X.hom := hG.smooth
  by_cases hI : IsEmpty Index
  · exact ⟨univ, isOpen_univ, dense_univ, fun s _ _ c _ g => by simp⟩
  obtain ⟨i₀⟩ := not_isEmpty_iff.mp hI
  let D' := e ⁻¹' D
  have hmer (i : Index) (g : E) : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (fun s => EP i (e s) g) D' := (hEP i g).2 n e
  have hDo := (hmer i₀ 1).1
  have hDd := (hmer i₀ 1).2.1
  obtain ⟨m, ψ, b, hb, hind, hspan⟩ : ∃ (m : ℕ) (ψ : Fin m → E → ℂ) (b : Fin m → Index),
      (∀ k, φ (b k) = ψ k) ∧ LinearIndependent ℂ ψ ∧ ∀ i, ∃ c : Fin m → ℂ, ∑ k, c k • ψ k = φ i := by
    let : FiniteDimensional ℂ (Submodule.span ℂ (range φ)) :=
      FiniteDimensional.span_of_finite ℂ (finite_range φ)
    obtain ⟨ψ, hψ, hψspan, hψind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (range φ)
    choose b hb using hψ
    refine ⟨_, ψ, b, hb, hψind, fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).mp ?_⟩
    rw [hψspan]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose co hco using hspan
  choose Rc hRc using fun i => coverEisensteinRegularContinuity F G P M U A p iU l a r hA hT hG hU
    E π σ jU hπ hσ hjU K hK rho (φ i) (hφ i).2.1.1 (hφ i).1 (hφ i).2.2.2.2
  choose Rh hRh using fun i => exists_regular_differentiableOn_eisensteinSeries r hA hT hG hU hπ hσ hjU hK rho
    (hφ i).1 (hφ i).2.2.2.2
  choose Ra hRa using hAgree
  let bound (i : Index) := max (max (Rc i) (Rh i)) (Ra i)
  let R : ℝ := ∑ i, max (bound i) 0
  have hBound (i : Index) : bound i ≤ R := (le_max_left _ _).trans
    (Finset.single_le_sum (f := fun i => max (bound i) 0) (fun j _ => le_max_right (bound j) 0) (Finset.mem_univ i))
  have hRegMono {lam : ComplexCharacterParameter F P} (h : r.IsRegularParameter hA hT R lam) {T : ℝ} (hTle : T ≤ R) :
      r.IsRegularParameter hA hT T lam := fun α hα => hTle.trans_lt (h α hα)
  let Reg := {s | r.IsRegularParameter hA hT R (e s)}
  have hRegO : IsOpen Reg := r.isOpen_regularParameter_inCoordinates hA hT R e
  have hRegNe : Reg.Nonempty := r.nonempty_regularParameter_inCoordinates hA hT R e
  have hAgr (i : Index) (s : Fin n → ℂ) (hs : s ∈ Reg) : EP i (e s) = eisensteinSeries hK π σ (φ i) (e s) :=
    hRa i _ (hRegMono hs ((le_max_right _ _).trans (hBound i)))
  have hSum (i : Index) (lam : ComplexCharacterParameter F P) (hlam : r.IsRegularParameter hA hT R lam) (g : E) :=
    (hRc i lam (hRegMono hlam ((le_max_left _ _).trans ((le_max_left _ _).trans (hBound i))))).2 g
  have hLinear (i : Index) (g : E) (s : Fin n → ℂ) (hs : s ∈ D') :
      EP i (e s) g = ∑ k, co i k * EP (b k) (e s) g := by
    have hmerSum : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (fun s => ∑ k, co i k * EP (b k) (e s) g) D' := by
      refine (IsMeromorphicOn.sum (a := fun k s => co i k * EP (b k) (e s) g) Finset.univ hDo hDd
        (fun k _ => ?_)).congr_domain fun x _ => by simp only [Finset.sum_apply]
      exact ((hmer (b k) g).mul_const (co i k)).congr_domain fun _ _ => mul_comm _ _
    refine (hmer i g).eqOn_of_eqOn_open hmerSum hRegO hRegNe (fun x hx => ?_) ⟨hs, hs⟩
    change EP i (e x) g = ∑ k, co i k * EP (b k) (e x) g
    rw [hAgr i x hx.1, ← hco i, coverEisensteinSeries_eq_finset_sum_of_twist Finset.univ (co i) _ ψ (e x) hK hK
      (fun y => by simp only [parameterTwist, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc])
      g (fun k _ => by rw [← hb k]; exact (hSum (b k) (e x) hx.1 g).of_norm)]
    exact Finset.sum_congr rfl fun k _ => by rw [hAgr (b k) x hx.1, hb k]
  obtain ⟨lam₀, hlam₀⟩ := r.exists_regularParameter hA hT R
  obtain ⟨lam₁, g, hReal, hdet⟩ := coverEisensteinRegularInjectivityAnchor r hA hK (π := π) (σ := σ) (jU := jU)
    ψ lam₀ hG hU hπ hσ hjU (fun i => hb i ▸ (hφ (b i)).2.1.1) (fun i => hb i ▸ (hφ (b i)).1) hind
    (fun i x => by rw [← hb i]; exact hSum (b i) lam₀ hlam₀ x)
  have hlam₁ : r.IsRegularParameter hA hT R lam₁ := by
    unfold ParabolicRootPresentation.IsRegularParameter at hlam₀ ⊢
    rwa [hReal]
  let detReg (s : Fin n → ℂ) := (Matrix.of fun i k => eisensteinSeries hK π σ (ψ k) (e s) (g i)).det
  have hDetCont : ContinuousOn detReg Reg := by
    have hMat : ContinuousOn (fun s => Matrix.of (fun i k => eisensteinSeries hK π σ (ψ k) (e s) (g i))) Reg := by
      refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun k => ?_
      change ContinuousOn (fun s => eisensteinSeries hK π σ (ψ k) (e s) (g i)) Reg
      rw [← hb k]
      exact (hRh (b k) n e (g i)).continuousOn.mono (fun _ hs =>
        hRegMono hs ((le_max_right _ _).trans ((le_max_left _ _).trans (hBound (b k)))))
    exact continuous_id.matrix_det.continuousOn.comp hMat (mapsTo_univ _ _)
  let V := Reg ∩ detReg ⁻¹' {0}ᶜ
  have hVo : IsOpen V := hDetCont.isOpen_inter_preimage hRegO isOpen_compl_singleton
  have hVne : V.Nonempty := ⟨e.symm lam₁, by simpa [Reg] using hlam₁, by simpa [detReg] using hdet⟩
  obtain ⟨s₀, hsV, hsD⟩ := hDd.inter_open_nonempty V hVo hVne
  let detEP (s : Fin n → ℂ) := (Matrix.of fun i k => EP (b k) (e s) (g i)).det
  have hdetEP : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) detEP D' :=
    isMeromorphicOn_det (fun i k s => EP (b k) (e s) (g i)) hDo hDd fun i k => hmer (b k) (g i)
  have hdetEP₀ : detEP s₀ ≠ 0 := by
    have heq : detEP s₀ = detReg s₀ := by
      simp only [detEP, detReg]
      congr 1
      ext i k
      simp only [Matrix.of_apply]
      rw [hAgr (b k) s₀ hsV.1, hb k]
    rw [heq]
    exact hsV.2
  let O := D' ∩ detEP ⁻¹' {0}ᶜ
  have hDetContEP := (isHolomorphicOn_iff_differentiableOn_scalar.mp hdetEP.2.2.1).continuousOn
  have hOo : IsOpen O := hDetContEP.isOpen_inter_preimage hDo isOpen_compl_singleton
  have hOd : Dense O := by
    rw [dense_iff_inter_open]
    intro W hWo hWne
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hzero : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (fun _ => (0 : ℂ)) D' :=
      (isMeromorphicOn_const 0).restrict_domain hDo hDd (subset_univ _)
    have heq : EqOn detEP (fun _ => (0 : ℂ)) (W ∩ (D' ∩ D')) := by
      rintro s ⟨hsW, hsD, _⟩
      by_contra hne
      have hs : s ∈ W ∩ O := ⟨hsW, hsD, hne⟩
      rw [hempty] at hs
      exact hs
    exact hdetEP₀ (hdetEP.eqOn_of_eqOn_open hzero hWo hWne heq ⟨hsD, hsD⟩)
  refine ⟨O, hOo, hOd, fun s hs _ c hc x => ?_⟩
  let v (k : Fin m) := ∑ i, c i * co i k
  have hcomb (x' : E) : ∑ k, v k * EP (b k) (e s) x' = 0 := by
    have heq := hc x'
    rw [Finset.sum_congr rfl (fun i _ => by rw [hLinear i x' s hs.1])] at heq
    simp only [Finset.mul_sum] at heq
    rw [Finset.sum_comm] at heq
    simpa only [v, Finset.sum_mul, mul_assoc] using heq
  have hmul : (Matrix.of fun i k => EP (b k) (e s) (g i)) *ᵥ v = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    simpa only [mul_comm] using hcomb (g i)
  have hv : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero hs.2 hmul
  calc
    (∑ i, c i * φ i x) = ∑ i, c i * ∑ k, co i k * ψ k x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hco i]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    _ = ∑ k, v k * ψ k x := by
      simp only [v, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by simp [hv]

end Langlands.Covering.CentralCover
