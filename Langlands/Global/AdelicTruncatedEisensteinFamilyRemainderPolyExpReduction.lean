import Langlands.Global.AdelicTruncatedEisensteinFamilyRemainderPolyExpStatement
import Langlands.Global.AdelicTruncatedEisensteinFamilyRemainderGeneralPositionStatement
import Langlands.Global.AdelicTruncatedEisensteinFamilyL2ContinuityStatement
import Langlands.Analysis.PolynomialExponentialCoordinateLimit

/-! # Truncated Eisenstein families: the remainder for arbitrary parameters

`LocalTruncatedEisensteinFamilyRemainderPolyExpStatement` follows from three inputs, by the second
limit argument of Lapid 2011, §7 (pp.324–325):

* `Langlands.Analysis.PolynomialExponentialLimitStatement` (Lapid's Lemma 1);
* `LocalTruncatedEisensteinFamilyRemainderGeneralPositionStatement`: the polynomial exponential
  form of the remainder at pairs in general position, with bounded imaginary parts;
* `LocalTruncatedEisensteinFamilyL2ContinuityStatement`: continuity in `L²` of the truncated
  families in the parameter.

* `isOpen_continuousAt_comp_linear`: a function meromorphic in linear
  coordinates with domain of holomorphy `D` is continuous on `D` along any real linear map from a
  finite-dimensional normed space, and the preimage of `D` is open.
* `continuous_complexParameterPairing_comp`: the pairing `⟨L y, H⟩` depends continuously on `y`.
* `LocalTruncatedEisensteinFamilyRemainderPolyExpReductionStatement`, with its proof
  `localTruncatedEisensteinFamilyRemainderPolyExpReductionStatement`: the reduction. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct Filter Topology
open scoped CategoryTheory.MonObj TensorProduct CompactlySupported Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces Langlands.Analysis

open scoped Manifold in
/-- A function `f` meromorphic in linear coordinates with domain of holomorphy `D` is continuous
at every point of `D` along a real linear map `L` from a finite-dimensional real normed space,
and `{y : L y ∈ D}` is open. -/
theorem isOpen_continuousAt_comp_linear
    {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {f : X → ℂ} {D : Set X} (hf : IsMeromorphicInCoordinatesOn f D) (L : Y →ₗ[ℝ] X) :
    IsOpen {y | L y ∈ D} ∧ ∀ y, L y ∈ D → ContinuousAt (fun y => f (L y)) y := by
  obtain ⟨hfin, hmer⟩ := hf
  let e : (Fin (Module.finrank ℂ X) → ℂ) ≃ₗ[ℂ] X := (Module.finBasis ℂ X).equivFun.symm
  obtain ⟨hopen, -, hhol, -⟩ := hmer _ e
  let L' : Y →ₗ[ℝ] (Fin (Module.finrank ℂ X) → ℂ) :=
    (e.symm.toLinearMap.restrictScalars ℝ).comp L
  have hL' : Continuous L' := L'.continuous_of_finiteDimensional
  have hpre : {y | L y ∈ D} = L' ⁻¹' (e ⁻¹' D) := by
    ext y; simp [L']
  refine ⟨hpre ▸ hopen.preimage hL', fun y hy => ?_⟩
  have hcont : ContinuousOn (f ∘ e) (e ⁻¹' D) := by
    have := (hhol (ContinuousLinearMap.id ℂ ℂ)).continuousOn
    exact (by simpa using this : ContinuousOn (fun s => f (e s)) (e ⁻¹' D))
  have heq : (fun y => f (L y)) = (f ∘ e) ∘ L' := by
    ext y; simp [L']
  rw [heq]
  exact (hcont.continuousAt (hopen.mem_nhds (by simpa [L'] using hy))).comp hL'.continuousAt

/-- The pairing `⟨L y, H⟩` of a real linear family `L y` of complex parameters with a fixed `H`
depends continuously on `y`. -/
theorem continuous_complexParameterPairing_comp {F : Type} [Field F] [NumberField F]
    {P : GroupScheme (Spec (CommRingCat.of F))}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (L : Y →ₗ[ℝ] ComplexCharacterParameter F P) (H : RealCharacterDual F P) :
    Continuous fun y => complexParameterPairing F P (L y) H := by
  let g : Y →ₗ[ℝ] ℂ :=
    { toFun := fun y => complexParameterPairing F P (L y) H
      map_add' := fun a b => by simp only [map_add, LinearMap.add_apply]
      map_smul' := fun r a => by
        simp only [map_smul, LinearMap.map_smul_of_tower, LinearMap.smul_apply,
          RingHom.id_apply] }
  exact g.continuous_of_finiteDimensional

/-- **Reduction of `LocalTruncatedEisensteinFamilyRemainderPolyExpStatement` (Lapid 2011, §7,
second limit).** Lapid's Lemma 1, the general-position form of the remainder and the continuity
in `L²` of the truncated families imply the polynomial exponential form of the remainder at every
point of a compact admissible set where all main-term denominators are nonzero. -/
def LocalTruncatedEisensteinFamilyRemainderPolyExpReductionStatement : Prop :=
  PolynomialExponentialLimitStatement →
    LocalTruncatedEisensteinFamilyRemainderGeneralPositionStatement →
    LocalTruncatedEisensteinFamilyL2ContinuityStatement →
    LocalTruncatedEisensteinFamilyRemainderPolyExpStatement

/-- Proof of `LocalTruncatedEisensteinFamilyRemainderPolyExpReductionStatement`. -/
theorem localTruncatedEisensteinFamilyRemainderPolyExpReductionStatement :
    LocalTruncatedEisensteinFamilyRemainderPolyExpReductionStatement := by
  intro hLemma hGen hL2c F _ _ G _ _ T i _ ν hG hi hν
  obtain ⟨K, hKmax, hK₀', hK', hpos, hR⟩ := hGen F G T i ν hG hi hν
  refine ⟨K, hKmax, hK₀', hK', hpos, fun D hρ hK₀ hK => ?_⟩
  intro N d rho hsmooth hcalc hrho π hπ μM hμM n e β hβ m c hc hcspan μ₁ hμ₁ s hs hhaar
    J q v b E DE hv hb hE hEser Ω _ w cw hw hwinj hwsurj k ψ coeff DM hψ hcoeff hint
    J' q' v' b' E' DE' hv' hb' hE' hEser' Ω' _ w' cw' hw' hwinj' hwsurj' k' ψ' coeff' DM' hψ'
    hcoeff' hint' C hC hCx μQ ΛE ΛE' Λ denom mainTerm
  have : Module.Finite ℝ (V T) := hi.1.1.finite_realCocharacterSpace
  -- the parameters as real linear functions of the coordinates
  let L1 : (Fin (n J) → ℝ) × (Fin (n J') → ℝ) →ₗ[ℝ]
      ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) :=
    (imaginaryParameter F _).comp ((e J).toLinearMap.comp (LinearMap.fst ℝ _ _))
  let L2 : (Fin (n J) → ℝ) × (Fin (n J') → ℝ) →ₗ[ℝ]
      ComplexCharacterParameter F (Standard.parabolicScheme i ν J'.roots) :=
    (imaginaryParameter F _).comp ((e J').toLinearMap.comp (LinearMap.snd ℝ _ _))
  -- the admissible region is open
  have hDEo : IsOpen {y | L1 y ∈ DE} := (isOpen_continuousAt_comp_linear (hE 1) L1).1
  have hDE'o : IsOpen {y | L2 y ∈ DE'} := (isOpen_continuousAt_comp_linear (hE' 1) L2).1
  let DM₀ : Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)) :=
    if Nonempty (Σ S : ArthurTruncation.StandardIndex hG hi ν, Ω S × Fin k) then DM else Set.univ
  let DM'₀ : Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν J'.roots)) :=
    if Nonempty (Σ S : ArthurTruncation.StandardIndex hG hi ν, Ω' S × Fin k') then DM'
    else Set.univ
  have hDM₀ : DM ⊆ DM₀ := by
    simp only [DM₀]; split_ifs
    · exact le_rfl
    · exact Set.subset_univ _
  have hDM'₀ : DM' ⊆ DM'₀ := by
    simp only [DM'₀]; split_ifs
    · exact le_rfl
    · exact Set.subset_univ _
  have hcoeff₀ : ∀ (S : ArthurTruncation.StandardIndex hG hi ν) t a,
      IsMeromorphicInCoordinatesOn (coeff S t a) DM₀ := by
    intro S t a
    have h : Nonempty (Σ S : ArthurTruncation.StandardIndex hG hi ν, Ω S × Fin k) := ⟨⟨S, t, a⟩⟩
    simp only [DM₀, h, ↓reduceIte]
    exact hcoeff S t a
  have hcoeff'₀ : ∀ (S : ArthurTruncation.StandardIndex hG hi ν) t a,
      IsMeromorphicInCoordinatesOn (coeff' S t a) DM'₀ := by
    intro S t a
    have h : Nonempty (Σ S : ArthurTruncation.StandardIndex hG hi ν, Ω' S × Fin k') :=
      ⟨⟨S, t, a⟩⟩
    simp only [DM'₀, h, ↓reduceIte]
    exact hcoeff' S t a
  have hDM₀o : IsOpen {y | L1 y ∈ DM₀} := by
    by_cases h : Nonempty (Σ S : ArthurTruncation.StandardIndex hG hi ν, Ω S × Fin k)
    · obtain ⟨⟨S, t, a⟩⟩ := h
      exact (isOpen_continuousAt_comp_linear (hcoeff₀ S t a) L1).1
    · simp only [DM₀, h, ↓reduceIte, Set.mem_univ]
      simp
  have hDM'₀o : IsOpen {y | L2 y ∈ DM'₀} := by
    by_cases h : Nonempty (Σ S : ArthurTruncation.StandardIndex hG hi ν, Ω' S × Fin k')
    · obtain ⟨⟨S, t, a⟩⟩ := h
      exact (isOpen_continuousAt_comp_linear (hcoeff'₀ S t a) L2).1
    · simp only [DM'₀, h, ↓reduceIte, Set.mem_univ]
      simp
  set O : Set ((Fin (n J) → ℝ) × (Fin (n J') → ℝ)) :=
    {y | L1 y ∈ DE} ∩ {y | L1 y ∈ DM₀} ∩ ({y | L2 y ∈ DE'} ∩ {y | L2 y ∈ DM'₀}) with hOdef
  have hOo : IsOpen O := (hDEo.inter hDM₀o).inter (hDE'o.inter hDM'₀o)
  -- pairs with equal central components form a closed set
  set W : Set ((Fin (n J) → ℝ) × (Fin (n J') → ℝ)) := {y |
    restrictToTorus F i ν J.roots (e J y.1) - restrictToTorus F i ν J'.roots (e J' y.2) ∈
      relativeRootSpanReal i} with hWdef
  have hWc : IsClosed W := by
    let Lw : (Fin (n J) → ℝ) × (Fin (n J') → ℝ) →ₗ[ℝ] Vstar T :=
      (restrictToTorus F i ν J.roots).comp ((e J).toLinearMap.comp (LinearMap.fst ℝ _ _)) -
        (restrictToTorus F i ν J'.roots).comp ((e J').toLinearMap.comp (LinearMap.snd ℝ _ _))
    have : W = ((relativeRootSpanReal i).comap Lw : Set _) := by
      ext y; simp [hWdef, Lw]
    rw [this]
    exact Submodule.closed_of_finiteDimensional _
  have hCO : C ⊆ O := fun x hx => by
    obtain ⟨-, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hCx x hx
    exact ⟨⟨h1, hDM₀ h2⟩, ⟨h3, hDM'₀ h4⟩⟩
  -- a compact neighbourhood of `C` in `W` inside the admissible region
  obtain ⟨δ, hδ, hδO⟩ := hC.exists_cthickening_subset_open hOo hCO
  set C' := Metric.cthickening δ C ∩ W with hC'def
  have hC' : IsCompact C' := hC.cthickening.inter_right hWc
  have hC'x : ∀ x ∈ C',
      restrictToTorus F i ν J.roots (e J x.1) - restrictToTorus F i ν J'.roots (e J' x.2) ∈
        relativeRootSpanReal i ∧
      imaginaryParameter F _ (e J x.1) ∈ DE ∩ DM₀ ∧
      imaginaryParameter F _ (e J' x.2) ∈ DE' ∩ DM'₀ := by
    rintro x ⟨hx1, hx2⟩
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hδO hx1
    exact ⟨hx2, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have hCC' : C ⊆ C' := fun x hx => ⟨Metric.self_subset_cthickening C hx, (hCx x hx).1⟩
  -- the general-position form on `C'`
  obtain ⟨A, hA, l, c₁, bound, Z, hZ, hRx⟩ := hR D hρ hK₀ hK rho hsmooth hcalc hrho π hπ μM hμM n
    e β hβ m c hc hcspan μ₁ hμ₁ s hs hhaar J q v b E DE hv hb hE hEser Ω w cw hw hwinj hwsurj k
    ψ coeff DM₀ hψ hcoeff₀ hint J' q' v' b' E' DE' hv' hb' hE' hEser' Ω' w' cw' hw' hwinj'
    hwsurj' k' ψ' coeff' DM'₀ hψ' hcoeff'₀ hint' C' hC' hC'x
  -- continuity in `L²` on the projections of `C'`
  obtain ⟨c₂, hL2⟩ := hL2c F G T i ν hG hi hν K hKmax hpos D hρ hK₀ hK rho hsmooth hcalc hrho μ₁
    hμ₁ J q v b E DE hv hb hE hEser (n J) (e J) (Prod.fst '' C') (hC'.image continuous_fst)
    (fun x hx => by obtain ⟨y, hy, rfl⟩ := hx; exact (hC'x y hy).2.1.1)
  obtain ⟨c₃, hL2'⟩ := hL2c F G T i ν hG hi hν K hKmax hpos D hρ hK₀ hK rho hsmooth hcalc hrho
    μ₁ hμ₁ J' q' v' b' E' DE' hv' hb' hE' hEser' (n J') (e J') (Prod.snd '' C')
    (hC'.image continuous_snd)
    (fun x hx => by obtain ⟨y, hy, rfl⟩ := hx; exact (hC'x y hy).2.2.1)
  refine ⟨A, hA, l, max c₁ (max c₂ c₃), fun x hx hden => ?_⟩
  -- continuity of the denominators and of the main term at `x`
  have hpair : ∀ (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S) (t' : Ω' S)
      (H : RealCharacterDual F (Standard.parabolicScheme i ν S.roots)),
      Continuous fun y => complexParameterPairing F _ (Λ S t t' (L1 y) (L2 y)) H := by
    intro S t t' H
    exact continuous_complexParameterPairing_comp
      ((((weylParameter (Standard.leviToParabolic i ν J.roots) (cw S t) (π S)).restrictScalars
        ℝ).comp L1) +
        ((weylParameter (Standard.leviToParabolic i ν J'.roots) (cw' S t') (π S)).restrictScalars
          ℝ).comp ((parameterConj F _).comp L2)) H
  have hdenc : ∀ (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S) (t' : Ω' S),
      ContinuousAt (fun y => denom S t t' (L1 y) (L2 y)) x := by
    intro S t t'
    simp only [denom]
    exact tendsto_finsetProd _ fun α _ => (hpair S t t' _).continuousAt
  have hco : ∀ (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S) a,
      ContinuousAt (fun y => coeff S t a (L1 y)) x := fun S t a =>
    (isOpen_continuousAt_comp_linear (hcoeff S t a) L1).2 x (hCx x hx).2.1.2
  have hco' : ∀ (S : ArthurTruncation.StandardIndex hG hi ν) (t' : Ω' S) a,
      ContinuousAt (fun y => coeff' S t' a (L2 y)) x := fun S t' a =>
    (isOpen_continuousAt_comp_linear (hcoeff' S t' a) L2).2 x (hCx x hx).2.2.2
  have hMc : ∀ Tp : V T, ContinuousAt (fun y => mainTerm Tp (L1 y) (L2 y)) x := by
    intro Tp
    simp only [mainTerm]
    refine tendsto_finsetSum _ fun S _ => tendsto_finsetSum _ fun t _ =>
      tendsto_finsetSum _ fun t' _ => ?_
    refine ContinuousAt.div (ContinuousAt.mul (ContinuousAt.mul continuousAt_const ?_) ?_)
      (hdenc S t t') (hden S t t')
    · exact Complex.continuous_exp.continuousAt.comp (hpair S t t' _).continuousAt
    · refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
      exact ((hco S t a).mul (Complex.continuous_conj.continuousAt.comp (hco' S t' b))).mul
        continuousAt_const
  -- a sequence of pairs in general position converging to `x`
  have hev : ∀ᶠ y in 𝓝 x, dist y x < δ ∧
      ∀ (S : ArthurTruncation.StandardIndex hG hi ν) t t', denom S t t' (L1 y) (L2 y) ≠ 0 := by
    have hb : ∀ᶠ y in 𝓝 x, dist y x < δ := Metric.ball_mem_nhds x hδ
    refine hb.and ?_
    simp only [Filter.eventually_all]
    intro S t t'
    exact (hdenc S t t').eventually_ne (hden S t t')
  have hfreq := (mem_closure_iff_frequently.mp (hZ x (hCx x hx).1)).and_eventually hev
  obtain ⟨u, hu, hulim⟩ := mem_closure_iff_seq_limit.mp (mem_closure_iff_frequently.mpr hfreq)
  have huC' : ∀ j, u j ∈ C' := fun j =>
    ⟨Metric.mem_cthickening_of_dist_le (u j) x δ C hx (hu j).2.1.le, (hu j).1.1⟩
  -- the general-position form at `u j`
  have hfu := fun j => hRx (u j) (huC' j) (hu j).1.2 (hu j).2.2
  -- convergence of the remainders on the cone
  set cc := max c₁ (max c₂ c₃) with hccdef
  have hlim : ∀ Tp : V T, (∀ a ∈ (simpleFinset ν hG hi).image (eval T), cc < a Tp) →
      Tendsto (fun j =>
        (∫ q, ΛE Tp (L1 (u j)) q * (starRingEnd ℂ) (ΛE' Tp (L2 (u j)) q) ∂μQ) -
          mainTerm Tp (L1 (u j)) (L2 (u j))) atTop
        (𝓝 ((∫ q, ΛE Tp (L1 x) q * (starRingEnd ℂ) (ΛE' Tp (L2 x) q) ∂μQ) -
          mainTerm Tp (L1 x) (L2 x))) := by
    intro Tp hTp
    have hreg : ∀ α ∈ simpleRelativeRoots i ν, cc < eval T α Tp := fun α hα =>
      hTp _ (Finset.mem_image_of_mem _ ((mem_simpleFinset hG hi).mpr hα))
    have hreg₂ : ∀ α ∈ simpleRelativeRoots i ν, c₂ < eval T α Tp := fun α hα =>
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (hreg α hα)
    have hreg₃ : ∀ α ∈ simpleRelativeRoots i ν, c₃ < eval T α Tp := fun α hα =>
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) (hreg α hα)
    have hx1 : x.1 ∈ Prod.fst '' C' := ⟨x, hCC' hx, rfl⟩
    have hx2 : x.2 ∈ Prod.snd '' C' := ⟨x, hCC' hx, rfl⟩
    have hu1 : Tendsto (fun j => (u j).1) atTop (𝓝[Prod.fst '' C'] x.1) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_fst.tendsto x).comp hulim,
        Eventually.of_forall fun j => ⟨u j, huC' j, rfl⟩⟩
    have hu2 : Tendsto (fun j => (u j).2) atTop (𝓝[Prod.snd '' C'] x.2) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_snd.tendsto x).comp hulim,
        Eventually.of_forall fun j => ⟨u j, huC' j, rfl⟩⟩
    have hJ := tendsto_integral_mul_conj_of_eLpNorm
      (u := fun j => ΛE Tp (L1 (u j))) (v := fun j => ΛE' Tp (L2 (u j)))
      (u₀ := ΛE Tp (L1 x)) (v₀ := ΛE' Tp (L2 x))
      (fun j => (hL2 Tp hreg₂ (u j).1 ⟨u j, huC' j, rfl⟩).1) (hL2 Tp hreg₂ x.1 hx1).1
      (fun j => (hL2' Tp hreg₃ (u j).2 ⟨u j, huC' j, rfl⟩).1) (hL2' Tp hreg₃ x.2 hx2).1
      (((hL2 Tp hreg₂ x.1 hx1).2).comp hu1) (((hL2' Tp hreg₃ x.2 hx2).2).comp hu2)
    exact hJ.sub ((hMc Tp).tendsto.comp hulim)
  obtain ⟨p, lam, deg, P, hre, -, hP, hdeg, heq⟩ := exists_polyExp_of_tendsto_on_cone hLemma A
    bound l ((simpleFinset ν hG hi).image (eval T)) cc _ _ (fun j => by
      obtain ⟨p, lam, deg, P, hre, him, hP, hdeg, heq⟩ := hfu j
      refine ⟨p, lam, deg, P, hre, him, hP, hdeg, fun Tp hTp => heq Tp fun α hα => ?_⟩
      exact lt_of_le_of_lt (le_max_left _ _)
        (hTp _ (Finset.mem_image_of_mem _ ((mem_simpleFinset hG hi).mpr hα)))) hlim
  refine ⟨p, lam, deg, P, hre, hP, hdeg, fun Tp hTp => heq Tp fun a ha => ?_⟩
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp ha
  exact hTp α ((mem_simpleFinset hG hi).mp hα)

end Langlands.Global
