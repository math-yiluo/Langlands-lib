import Langlands.Stabilization.Local.WeightedPadic.RationalPhi
import Langlands.Stabilization.Local.WeightedPadic.RationalHeightsProof
import Langlands.Stabilization.Local.WeightedPadic.HeightSupportProof
import Langlands.Stabilization.Local.WeightedPadic.PaleyWienerRealizationProof
import Langlands.Stabilization.Local.WeightedPadic.PhiProof
import Langlands.Stabilization.Local.WeightedPadic.HeightCoordinatesProof
import Langlands.Stabilization.Local.HeightCutoffProof
import Langlands.Stabilization.Local.OrbitalExtensionProof

/-! # The weighted character map on rational twisted spaces -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis
open Spectral hiding point
open HeightChart
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v w r k l

section Auxiliary

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {e : Weighted.HeightImage M.α ≃+ Λ} {σ : Measure (RealTorus Λ)}
  [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
  {J : RationalFamily.{u} X M Λ}
  {T : Type r} {V : Type k} [AddCommGroup V] [Module ℂ V]
  {P : TemperedModel.{_,_,_,_,_,_,_,l} (latticeOrbits M e) (rationalPoints X.G)
    (TemperedOmega.{u} M) T V}

omit [Module ℝ E] in
private theorem lattice_cut (y : Weighted.HeightImage M.α)
    (φ : SchwartzBruhat (rationalPoints M.G)) :
    (heightCoordinates (Weighted.twistedHeight M.α) e 0).compactCut (point (e y)) φ =
      (Weighted.twistedHeight M.α).compactCut (point y) φ := by
  apply Subtype.ext
  funext m
  let D := Weighted.twistedHeight M.α
  have hh : (heightCoordinates D e 0).height m = e (D.height m) := by
    simp [heightCoordinates, height]
  change point (e y) ((heightCoordinates D e 0).height m) * φ m = point y (D.height m) * φ m
  rw [hh]
  simp [point]

/-- Compute the torus coefficient on a representative in the original chart. -/
private theorem coefficient_on_test (hΛ : FullLattice Λ) (hP : SpectralInput e J P)
    (τ : TemperedOmega.{u} M) (y : Weighted.HeightImage M.α)
    (φ : SchwartzBruhat (rationalPoints M.G)) :
    P.spectrum.traceCoefficient σ τ (e y) ((latticeOrbits M e).compact.classOf φ) =
      τ.trace ((Weighted.twistedHeight M.α).compactCut (point y) φ) := by
  let D' := heightCoordinates (Weighted.twistedHeight M.α) e 0
  have htr : (fun s => P.spectrum.trace τ s ((latticeOrbits M e).compact.classOf φ)) =
      fun s => τ.traceAt e s φ := funext fun s => hP.1 τ s φ
  unfold WeightedSpectrum.traceCoefficient
  rw [htr, ← lattice_cut (e := e)]
  have hc := (Spectral.heightCutoff σ hΛ D'.linear D'.loc D'.origin M.D.dg
    τ.π.representation τ.admissible τ.A.toLinearMap φ).1 (e y)
  have he : (fun x => if x = e y then (1 : ℂ) else 0) = point (e y) := by
    funext x
    by_cases hx : x = e y <;> simp [point, hx]
  rw [he] at hc
  exact hc

/-- Twists on a fixed component are determined by the ordinary trace there. -/
private theorem twist_of_slice (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure]
    [IsProbabilityMeasure σ] (hΛ : FullLattice Λ) (hP : SpectralInput e J P)
    (φ : (Weighted.twistedHeight M.α).ac) (y : Weighted.HeightImage M.α)
    (τ : TemperedOmega.{u} M) (s : RealTorus Λ) :
    P.spectrum.trace τ s ((latticeOrbits M e).compact.classOf
      ((Weighted.twistedHeight M.α).slice y φ)) =
    phase (e y) s * τ.trace ((Weighted.twistedHeight M.α).slice y φ) := by
  let D := Weighted.twistedHeight M.α
  let D' := heightCoordinates D e 0
  rw [hP.1]
  refine ((Spectral.heightCutoff σ hΛ D'.linear D'.loc D'.origin M.D.dg
    τ.π.representation τ.admissible τ.A.toLinearMap (D.slice y φ)).2 (e y)).mpr ?_ s
  intro b
  have he : D'.compactCut b (D.slice y φ) = b (e y) • D.slice y φ := by
    apply Subtype.ext
    funext m
    change b (D'.height m) * (point y (D.height m) * φ.val m) =
      b (e y) * (point y (D.height m) * φ.val m)
    have hh : D'.height m = e (D.height m) := by simp [D', heightCoordinates, height]
    rw [hh]
    by_cases hy : D.height m = y <;> simp [point, hy]
  change τ.trace (D'.compactCut b (D.slice y φ)) = b (e y) * τ.trace (D.slice y φ)
  rw [he, map_smul, smul_eq_mul]

/-- Test equality componentwise using the compact spectral separation. -/
private theorem eq_by_slices (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure]
    [IsProbabilityMeasure σ] (hΛ : FullLattice Λ) (hP : SpectralInput e J P)
    (hsep : P.spectrum.TraceSeparates) (a a' : (Weighted.sourceChart M).almost.Q)
    (h : ∀ φ ψ, (Weighted.sourceChart M).almost.classOf φ = a →
      (Weighted.sourceChart M).almost.classOf ψ = a' →
      ∀ (τ : TemperedOmega.{u} M) y, τ.trace ((Weighted.twistedHeight M.α).slice y φ) =
        τ.trace ((Weighted.twistedHeight M.α).slice y ψ)) : a = a' := by
  let D := Weighted.twistedHeight M.α
  let O := Weighted.sourceChart M
  let Q := (latticeOrbits M e).compact
  obtain ⟨φ, rfl⟩ := O.almost.kernel.mkQ_surjective a
  obtain ⟨ψ, rfl⟩ := O.almost.kernel.mkQ_surjective a'
  apply (O.almost.classOf_eq_iff φ ψ).mpr
  intro p
  let y := O.ht p
  have he : Q.classOf (D.slice y φ) = Q.classOf (D.slice y ψ) := by
    apply sub_eq_zero.mp
    apply hsep.2
    intro τ s
    rw [map_sub, sub_eq_zero]
    exact (twist_of_slice σ hΛ hP φ y τ s).trans <|
      (congrArg (phase (e y) s * ·) (h φ ψ rfl rfl τ y)).trans
        (twist_of_slice σ hΛ hP ψ y τ s).symm
  exact congrArg (Q.eval p) he

/-- Transfer the linear support identity back across the ambient origin shift. -/
private theorem affine_support [CharZero F] (hr : RationalHeightsStatement.{v,w})
    (hs : HeightSupportStatement.{0,v,0,0,w,u}) (L : SourceLevi X M)
    {B : Type w} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}
    (g : Weighted.HeightImage X.α ≃+ Γ) (pull : RealTorus Γ →+ RealTorus Λ)
    (hΛ : FullLattice Λ) (hΓ : FullLattice Γ) (hd : DualProjection (projectLinear L e g) pull)
    (hP : SpectralInput e J P) (hc : P.spectrum.WeightedContinuous)
    (heq : ∀ τ, CentralEquivariant (basedAmbient L g) pull (J τ)) :
    P.spectrum.WeightedSupport σ (Weighted.twistedHeight X.α) (projectHeight L e) := by
  intro τ x b f
  have hcont : ∀ f, Continuous fun s => J τ s f := by
    rw [← hP.2.1]
    exact hc τ
  let C := Weighted.twistedHeight X.α
  let b' := fun z : Γ => b (g.symm (z + g (C.height L.L.z)))
  have hm := ((hr L).2.2 e g hΛ hΓ).2.2.2.1 b
  have hw := (hs.1 (basedAmbient L g) (projectLinear L e g) pull σ (J τ)
    hΛ hΓ hd hcont (heq τ)).2 x b' f
  have hcut : (basedAmbient L g).compactCut b' = C.compactCut b := hm.1
  have hval : b' (projectLinear L e g x) = b (projectHeight L e x) := hm.2 x
  rw [hcut, hval] at hw
  unfold WeightedSpectrum.weightedCoefficient
  rw [hP.2.1]
  exact hw

private theorem orbital_cutoff (p : Regular M.α) (b : Weighted.HeightImage M.α → ℂ)
    (φ : (Weighted.twistedHeight M.α).ac) (φ' : SchwartzBruhat (rationalPoints M.G))
    (hb : b ((Weighted.sourceChart M).ht p) = 1)
    (hφ : φ'.val = (Weighted.twistedHeight M.α).cut b φ.val) :
    (Weighted.sourceChart M).value p φ' = (Weighted.sourceChart M).almost.orbital p φ := by
  let D := Weighted.twistedHeight M.α
  let O := Weighted.sourceChart M
  have he : D.compactCut (point (O.ht p)) φ' = D.slice (O.ht p) φ := by
    apply Subtype.ext
    change D.cut (point (O.ht p)) φ'.val = D.cut (point (O.ht p)) φ.val
    rw [hφ, D.cut_point, hb, one_smul]
  have ha := O.atHeight p (point (O.ht p)) φ'
  rw [he] at ha
  change O.value p φ' = O.value p (D.slice (O.ht p) φ)
  simpa [point] using ha.symm

end Auxiliary

set_option maxHeartbeats 1400000 in
private theorem rationalPhi_of_spectral_results
    (hr : RationalHeightsStatement.{v,w})
    (hs : HeightSupportStatement.{0,v,0,0,w,u})
    (hpw : PaleyWienerRealizationStatement.{0,v,0,0,r,u+1,k,l})
    (hphi : WeightedCharacterPhiStatement.{0,v,0,0,0,u+1})
    (hcoord : HeightCoordinatesStatement.{0,0,v,0,0,0}) :
    RationalPhiStatement.{u,v,w,r,k,l} := by
  intro F _ _ _ _ _ X M L E _ _ Λ B _ _ Γ e g pull σ _ _ J T V _ _ P
    hΛ hΓ hd hP heq
  let C := Weighted.twistedHeight X.α
  let D := Weighted.twistedHeight M.α
  let O := Weighted.sourceChart M
  let D' := heightCoordinates D e 0
  let O' := latticeOrbits M e
  let p := projectHeight L e
  have hp (y) : p (e y) = Weighted.leviHeight L.L y := by
    simp only [p, projectHeight, AddEquiv.symm_apply_apply]
  have ht (j) : O'.ht j = e (O.ht j) := zero_add (e (O.ht j))
  have hJ (τ y f) : P.spectrum.weightedCoefficient σ τ (e y) f =
      rationalCoefficient e σ J τ y f := by
    unfold WeightedSpectrum.weightedCoefficient rationalCoefficient
    rw [hP.2.1]
  obtain ⟨hsep, hc, -, -, hloc⟩ := hpw P σ hΛ hP.2.2.1 hP.2.2.2.1
    hP.2.2.2.2.1 hP.2.2.2.2.2
  have hw : P.spectrum.WeightedSupport σ C p :=
    affine_support hr hs L g pull hΛ hΓ hd hP hc heq
  have hcut (τ y b f) : rationalCoefficient e σ J τ y (C.compactCut b f) =
      b (Weighted.leviHeight L.L y) * rationalCoefficient e σ J τ y f := by
    rw [← hJ, ← hJ, hw, hp]
  have hts : P.spectrum.TraceSupport σ := by
    intro τ
    exact (hs.2 (D := D') (O := O') σ M.D.dg τ.π.representation τ.admissible
      τ.A.toLinearMap (P.spectrum.trace τ) hΛ (hP.1 τ)).1
  obtain ⟨hex, hlaws⟩ := hphi C p P.spectrum σ hΛ hts hsep hc hw hloc
  let Φ := P.spectrum.weightedCharacterPhi σ C p hex
  have hrep : P.spectrum.Represents σ C p Φ := hex.exists.choose_spec
  let R : O'.almost.Q →ₗ[ℂ] O.almost.Q := restoreClass e O 0
  have hcoords := hcoord e O 0
  have hev (q j) : O.almost.eval j (R q) = O'.almost.eval j q := hcoords.2.2.1 q j
  have hcomp (q y) : O.component y (R q) = O'.component (e y) q := by
    have hh := hcoords.2.2.2.1 q y
    rw [zero_add] at hh
    exact hh
  have htr := coefficient_on_test (σ := σ) hΛ hP
  have hΦ : IsRationalPhi L e σ J (R.comp Φ) := by
    intro f φ hφ τ y
    have hclass : O'.compact.classOf (D.slice y φ) = O'.component (e y) (Φ f) := by
      change O.component y (O.almost.classOf φ) = _
      change O.almost.classOf φ = R (Φ f) at hφ
      rw [hφ, hcomp]
    have hid : D.compactCut (point y) (D.slice y φ) = D.slice y φ := by
      apply Subtype.ext
      change D.cut (point y) (D.cut (point y) φ.val) = D.cut (point y) φ.val
      rw [D.cut_point, show point y y = 1 by simp [point], one_smul]
    have htau : P.spectrum.traceCoefficient σ τ (e y) (O'.component (e y) (Φ f)) =
        P.spectrum.weightedCoefficient σ τ (e y) (C.slice (p (e y)) f) := hrep f τ (e y)
    rw [← hclass, htr, hid, hJ, hp] at htau
    exact htau
  have hu : ∃! Ψ, IsRationalPhi L e σ J Ψ := by
    refine ⟨R.comp Φ, hΦ, fun Ψ hΨ => LinearMap.ext fun f => ?_⟩
    apply eq_by_slices σ hΛ hP hsep
    intro φ ψ hφ hψ τ y
    exact (hΨ f φ hφ τ y).trans (hΦ f ψ hψ τ y).symm
  refine ⟨hcut, hu, ?_⟩
  intro h
  have er : rationalPhi L e σ J h = R.comp Φ := hu.unique h.exists.choose_spec hΦ
  have hcompact : IsCompactPhi e σ J ((R.comp Φ).comp C.includeTest) := by
    intro f φ hφ τ y
    have hf := hΦ (C.includeTest f) φ hφ τ y
    rw [C.slice_includeTest, hcut] at hf
    simpa [point] using hf
  have hm := (hlaws hex).1
  have hl := (hlaws hex).2.1
  have hcompare := (hlaws hex).2.2.1
  have hext := (hlaws hex).2.2.2.2
  dsimp only [RationalPhiLaws, rationalPhiCompact]
  rw [er]
  refine ⟨hcompact, ?_, ?_, ?_, ?_, ?_, orbital_cutoff, ?_⟩
  · intro Ψ hΨ
    apply LinearMap.ext
    intro f
    apply eq_by_slices σ hΛ hP hsep
    intro φ ψ hφ hψ τ y
    exact (hΨ f φ hφ τ y).trans (hcompact f ψ hψ τ y).symm
  · intro K
    obtain ⟨U, hU⟩ := hl K
    refine ⟨U, fun f hf => ?_⟩
    obtain ⟨φ, hφ, he⟩ := hU f hf
    exact ⟨restoreTest e D 0 φ, hφ, congrArg R he⟩
  · intro f b f' hf j
    change O.almost.eval j (R (Φ f')) = _ * O.almost.eval j (R (Φ f))
    rw [hev, hev, ← hp, ← ht]
    exact hm f b f' hf j
  · intro K
    obtain ⟨U, hU⟩ := hloc K
    refine ⟨U, fun f hf b hb => ?_⟩
    have hb' : (Function.support (b ∘ e.symm)).Finite :=
      Set.Finite.preimage e.symm.injective.injOn hb
    obtain ⟨φ, hφ, he⟩ := hU f hf (b ∘ e.symm) hb'
    refine ⟨φ, hφ, fun τ y => ?_⟩
    have hz := he τ (e y)
    rw [htr, hJ, Function.comp_apply, e.symm_apply_apply] at hz
    exact hz
  · intro f b φ hφ j
    have he : ∀ τ x, P.spectrum.traceCoefficient σ τ x (O'.compact.classOf φ) =
        P.spectrum.weightedCoefficient σ τ x f * (b ∘ e.symm) x := by
      intro τ x
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [htr, hJ, Function.comp_apply, e.symm_apply_apply]
      exact hφ τ y
    have hj : O'.compact.eval j (O'.compact.classOf φ) =
        (b ∘ e.symm) (O'.ht j) * O'.almost.eval j (Φ (C.includeTest f)) :=
      hcompare f (b ∘ e.symm) φ he j
    rw [ht, Function.comp_apply, e.symm_apply_apply, ← hev] at hj
    exact hj
  · intro τ y b f f' hb hf
    have hz : P.spectrum.weightedCoefficient σ τ (e y) f' =
        P.spectrum.weightedCoefficient σ τ (e y) (C.slice (p (e y)) f) :=
      hext τ (e y) b f f' (by rw [hp]; exact hb) hf
    rw [hJ, hJ, hp] at hz
    exact hz

/-- The rational weighted character map and its cutoff laws in the original height charts. -/
theorem rationalPhiStatement : RationalPhiStatement.{u,v,w,r,k,l} :=
  rationalPhi_of_spectral_results rationalHeights heightSupport paleyWienerRealization
    weightedCharacterPhiStatement heightCoordinatesStatement

end Langlands.Stabilization.Local.WeightedPadic
