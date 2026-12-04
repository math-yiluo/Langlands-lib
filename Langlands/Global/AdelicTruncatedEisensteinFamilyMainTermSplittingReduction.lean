import Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermSplittingReductionStatement
import Langlands.Global.AdelicNestedExponentPairingProof
import Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermSplittingExponents
import Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermCentralPairing
import Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermCompact
import Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermEquivariance
import Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermHyperplanes
import Langlands.Global.LocalWavePacketMainTermWeylSets

/-! # Reduction of the main-term splitting to its inputs -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces

section Sums

variable {X : Type*}

/-- Sesquilinearity over finite sets from sesquilinearity over `Fin m`: if a relation
`Reg φ ψ v` between pairs of functions and values is compatible with finite linear combinations
indexed by `Fin m`, `Fin m'`, then it is compatible with linear combinations indexed by finite
sets of any types. -/
theorem sesquilinear_finset_of_fin (Aut : (X → ℂ) → Prop)
    (Reg : (X → ℂ) → (X → ℂ) → ℂ → Prop)
    (hlin : ∀ (m m' : ℕ) (φs : Fin m → X → ℂ) (ψs : Fin m' → X → ℂ),
      (∀ a, Aut (φs a)) → (∀ b, Aut (ψs b)) →
      ∀ (c : Fin m → ℂ) (c' : Fin m' → ℂ) (v : Fin m → Fin m' → ℂ),
        (∀ a b, Reg (φs a) (ψs b) (v a b)) →
        Reg (fun x => ∑ a, c a * φs a x) (fun x => ∑ b, c' b * ψs b x)
          (∑ a, ∑ b, c a * (starRingEnd ℂ) (c' b) * v a b))
    {κ κ' : Type*} (s : Finset κ) (s' : Finset κ') (φs : κ → X → ℂ) (ψs : κ' → X → ℂ)
    (hφ : ∀ a ∈ s, Aut (φs a)) (hψ : ∀ b ∈ s', Aut (ψs b))
    (c : κ → ℂ) (c' : κ' → ℂ) (v : κ → κ' → ℂ)
    (hv : ∀ a ∈ s, ∀ b ∈ s', Reg (φs a) (ψs b) (v a b)) :
    Reg (fun x => ∑ a ∈ s, c a * φs a x) (fun x => ∑ b ∈ s', c' b * ψs b x)
      (∑ a ∈ s, ∑ b ∈ s', c a * (starRingEnd ℂ) (c' b) * v a b) := by
  let e := s.equivFin
  let e' := s'.equivFin
  have h := hlin s.card s'.card (fun j => φs (e.symm j)) (fun j => ψs (e'.symm j))
    (fun j => hφ _ (e.symm j).2) (fun j => hψ _ (e'.symm j).2)
    (fun j => c (e.symm j)) (fun j => c' (e'.symm j)) (fun j j' => v (e.symm j) (e'.symm j'))
    (fun j j' => hv _ (e.symm j).2 _ (e'.symm j').2)
  have hs : ∀ f : κ → ℂ, ∑ j : Fin s.card, f (e.symm j) = ∑ a ∈ s, f a := by
    intro f
    rw [← Finset.sum_coe_sort s f]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have hs' : ∀ f : κ' → ℂ, ∑ j : Fin s'.card, f (e'.symm j) = ∑ b ∈ s', f b := by
    intro f
    rw [← Finset.sum_coe_sort s' f]
    exact Fintype.sum_equiv e'.symm _ _ (fun _ => rfl)
  have h1 : (fun x => ∑ a ∈ s, c a * φs a x) =
      (fun x => ∑ j, c (e.symm j) * φs (e.symm j) x) :=
    funext fun x => (hs fun a => c a * φs a x).symm
  have h2 : (fun x => ∑ b ∈ s', c' b * ψs b x) =
      (fun x => ∑ j, c' (e'.symm j) * ψs (e'.symm j) x) :=
    funext fun x => (hs' fun b => c' b * ψs b x).symm
  have h3 : ∑ a ∈ s, ∑ b ∈ s', c a * (starRingEnd ℂ) (c' b) * v a b =
      ∑ j, ∑ j', c (e.symm j) * (starRingEnd ℂ) (c' (e'.symm j')) *
        v (e.symm j) (e'.symm j') := by
    rw [← hs (fun a => ∑ b ∈ s', c a * (starRingEnd ℂ) (c' b) * v a b)]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (hs' (fun b => c (e.symm j) * (starRingEnd ℂ) (c' b) * v (e.symm j) b)).symm
  rw [h1, h2, h3]
  exact h

/-- A sum over a finite set of pairs `⟨i, x⟩` collapses to the fibre over `i₀` when the fibre
lies in the set and the summand vanishes on the other elements of the set. -/
theorem sum_eq_sum_sigma_fiber {κ : Type*} [Fintype κ] {Xs : κ → Type*} [∀ i, Fintype (Xs i)]
    {M : Type*} [AddCommMonoid M] (s : Finset (Σ i, Xs i)) (i₀ : κ) (g : (Σ i, Xs i) → M)
    (hs : ∀ x, (⟨i₀, x⟩ : Σ i, Xs i) ∈ s) (hg : ∀ p ∈ s, p.1 ≠ i₀ → g p = 0) :
    ∑ p ∈ s, g p = ∑ x : Xs i₀, g ⟨i₀, x⟩ := by
  classical
  have hsub : Finset.univ.filter (fun p : Σ i, Xs i => p.1 = i₀) ⊆ s := by
    intro p hp
    obtain ⟨i, x⟩ := p
    have h : i = i₀ := (Finset.mem_filter.mp hp).2
    subst h
    exact hs x
  rw [← Finset.sum_subset hsub fun p hp hpn =>
      hg p hp fun h => hpn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
    Finset.sum_filter, Fintype.sum_sigma, Fintype.sum_eq_single i₀]
  · exact Finset.sum_congr rfl fun x _ => by simp
  · intro i hi
    exact Finset.sum_eq_zero fun x _ => by simp [hi]

end Sums

section Bounds

variable {F : Type} [Field F]

/-- A complex-linear form on a finite-dimensional space normed through a linear isomorphism
`e₀` onto `ℂ^m` is bounded: `|⟨w, H⟩| ≤ C_H ‖e₀ w‖` for the pairing with each `H`. -/
theorem exists_complexParameterPairing_bound {P : GroupScheme (Spec (CommRingCat.of F))}
    {m : ℕ} (e0 : ComplexCharacterParameter F P ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m)) :
    ∃ Cb : RealCharacterDual F P → ℝ, (∀ H, 0 ≤ Cb H) ∧ ∀ (H : RealCharacterDual F P)
      (w : ComplexCharacterParameter F P),
      ‖complexParameterPairing F P w H‖ ≤ Cb H * ‖e0 w‖ := by
  have h : ∀ H : RealCharacterDual F P, ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ w : ComplexCharacterParameter F P,
      ‖complexParameterPairing F P w H‖ ≤ Cb * ‖e0 w‖ := by
    intro H
    let L : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] ℂ :=
      { toFun := fun z => complexParameterPairing F P (e0.symm z) H
        map_add' := fun z z' => by simp only [map_add, LinearMap.add_apply]
        map_smul' := fun r z => by
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] }
    refine ⟨‖LinearMap.toContinuousLinearMap L‖, norm_nonneg _, fun w => ?_⟩
    have := (LinearMap.toContinuousLinearMap L).le_opNorm (e0 w)
    simpa [L] using this
  choose Cb hCb0 hCb using h
  exact ⟨Cb, hCb0, hCb⟩

/-- On a compact set of pairs of real coordinates, the norm of the restriction to a subgroup of
the imaginary parameter of the first coordinate is bounded. -/
theorem exists_norm_parameterRestrict_imaginaryParameter_le [NumberField F]
    {P Q : GroupScheme (Spec (CommRingCat.of F))} (f : Q ⟶ P) {m n : ℕ}
    (e0 : ComplexCharacterParameter F Q ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m))
    (eP : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) {B : Type*} [TopologicalSpace B]
    (C : Set ((Fin n → ℝ) × B)) (hC : IsCompact C) :
    ∃ R : ℝ, ∀ x ∈ C, ‖e0 (parameterRestrict f (imaginaryParameter F P (eP x.1)))‖ ≤ R := by
  let g : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℂ (Fin m) :=
    { toFun := fun y => e0 (parameterRestrict f (imaginaryParameter F P (eP y)))
      map_add' := fun y y' => by simp only [map_add]
      map_smul' := fun r y => by
        rw [RingHom.id_apply, map_smul eP, map_smul (imaginaryParameter F P),
          algebra_compatible_smul ℂ r ((imaginaryParameter F P) (eP y)),
          map_smul (parameterRestrict f), map_smul e0, ← algebra_compatible_smul ℂ r] }
  have hg : Continuous g := LinearMap.continuous_of_finiteDimensional g
  obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn (f := fun x => g x.1)
    (hg.comp continuous_fst).continuousOn
  exact ⟨R, fun x hx => hR x hx⟩

/-- The pairing of a pair exponent `(x₁ + ρ) + conj (x₂ + ρ) − 2ρ` with a real `ρ`. -/
theorem complexParameterPairing_shifted_pairExponent
    {P : GroupScheme (Spec (CommRingCat.of F))}
    (x₁ x₂ ρ : ComplexCharacterParameter F P) (hρ : parameterConj F P ρ = ρ)
    (H : RealCharacterDual F P) :
    complexParameterPairing F P ((x₁ + ρ) + parameterConj F P (x₂ + ρ) - (2 : ℂ) • ρ) H =
      complexParameterPairing F P x₁ H +
        (starRingEnd ℂ) (complexParameterPairing F P x₂ H) := by
  rw [map_add (parameterConj F P), hρ]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, complexParameterPairing_parameterConj, smul_eq_mul]
  ring

/-- A list of degrees with `∑ (deg j + 1) ≤ kb` has at most `kb` entries, each at most `kb`. -/
theorem card_le_and_le_of_sum_succ_le {n kb : ℕ} (deg : Fin n → ℕ)
    (h : ∑ j, (deg j + 1) ≤ kb) : n ≤ kb ∧ ∀ j, deg j ≤ kb := by
  refine ⟨?_, fun j => ?_⟩
  · calc n = ∑ _j : Fin n, 1 := by simp
      _ ≤ ∑ j, (deg j + 1) := Finset.sum_le_sum fun j _ => Nat.le_add_left 1 (deg j)
      _ ≤ kb := h
  · calc deg j ≤ deg j + 1 := Nat.le_succ _
      _ ≤ ∑ j, (deg j + 1) :=
        Finset.single_le_sum (f := fun j => deg j + 1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)
      _ ≤ kb := h

end Bounds

section ExponentBound

open PositiveRealTorus

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {hG : IsConnectedReductive G} {hi : IsMaximalSplitTorus i}
  {hν : IsGenericCocharacter i ν} {D : RelativeRootReflectionData i}

/-- The one-sided exponent `⟨ν − ρ_S, (X − X_G)_S⟩` is the pairing of the restriction
`(ν − ρ_S)|_T` with the functional of `X − X_G`; hence its imaginary part is bounded by
`C · ‖e₀((ν − ρ_S)|_T)‖` whenever `|⟨w, H⟩| ≤ C_H ‖e₀ w‖` on `X^*(T) ⊗ ℂ`. -/
theorem abs_truncatedInnerProductExponent_im_le (S : StandardIndex F G i ν) {m : ℕ}
    (e0 : ComplexCharacterParameter F T.toGrp ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m))
    (Cb : RealCharacterDual F T.toGrp → ℝ)
    (hCb : ∀ (H : RealCharacterDual F T.toGrp) (w : ComplexCharacterParameter F T.toGrp),
      ‖complexParameterPairing F T.toGrp w H‖ ≤ Cb H * ‖e0 w‖)
    (ν₁ : ComplexCharacterParameter F
      ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).P S)) (X : V T) :
    letI := (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).affineP S
    letI := (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).finiteTypeP S
    |(truncatedInnerProductExponent F i ν hG hi hν D S ν₁ (halfModulusParameter F _) X).im| ≤
      Cb (cocharacterFunctional (X - ArthurRelative.levelProjection hG hi ν D
          (simpleRelativeRoots i ν) X)) *
        ‖e0 (parameterRestrict (torusToParabolic F i ν S.1)
          (ν₁ - halfModulusParameter F _))‖ := by
  let := (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).affineP S
  let := (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).finiteTypeP S
  have h : truncatedInnerProductExponent F i ν hG hi hν D S ν₁ (halfModulusParameter F _) X =
      complexParameterPairing F T.toGrp (parameterRestrict (torusToParabolic F i ν S.1)
          (ν₁ - halfModulusParameter F _))
        (cocharacterFunctional (X - ArthurRelative.levelProjection hG hi ν D
          (simpleRelativeRoots i ν) X)) := by
    rw [complexParameterPairing_parameterRestrict,
      ← ArthurParabolicSpaces.toCharacterDual_eq_realCharacterDualMap]
    change complexParameterPairing F _ (ν₁ + parameterConj F _ (halfModulusParameter F _) -
        (2 : ℂ) • halfModulusParameter F _) (toCharacterDual F i ν S.1
          (X - ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν) X)) = _
    rw [parameterConj_halfModulusParameter, two_smul]
    congr 2
    abel
  rw [h]
  exact (Complex.abs_im_le_norm _).trans (hCb _ _)

end ExponentBound

set_option maxHeartbeats 1600000 in
/-- The splitting of the main term (Lapid 2011, §6–§7) follows from the splitting of the constant
terms, the basic properties and the factorization of the regularized integrals, the value of the
regularized Levi integral of square-integrable forms, and the vanishing of the regularized Levi
integrals of pairs of relative Eisenstein series in general position. -/
theorem localTruncatedEisensteinFamilyMainTermSplitting_of :
    LocalTruncatedEisensteinFamilyMainTermSplittingReductionStatement := by
  intro hparts hbasic hfact hsq hvan F _ _ G _ _ T i _ ν hG hi hν
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  intro 𝓕
  obtain ⟨K, hKmax, hK₀', hK', hKpos, hKlevi⟩ :=
    exists_mainTermSplittingCompact F G T i ν hG hi hν
  refine ⟨K, hKmax, hK₀', hK', hKpos, ?_⟩
  intro D hρ hK₀ hK N d rho hsmooth hcalc hrho π hπ μM hμM n e β hβ m c hc hspan μ₁ hμ₁ s hs
    hhaar J q v b E DE hv hb hE hEreg Ω _ w cw hw hinj hsurj k ψ coeff DM hψ hcoeff hexp
    J' q' v' b' E' DE' hv' hb' hE' hEreg' Ω' _ w' cw' hw' hinj' hsurj' k' ψ' coeff' DM' hψ'
    hcoeff' hexp' C hC hCx Kinf Δ0 Λ denom mainTerm
  have hP := hparts F G T i ν hG hi hν K hKmax hK hKlevi D rho hsmooth hcalc hrho π hπ J q v b E
    DE hv hb hE hEreg Ω w cw hw hinj hsurj k ψ coeff DM hψ hcoeff hexp
  have hP' := hparts F G T i ν hG hi hν K hKmax hK hKlevi D rho hsmooth hcalc hrho π hπ J' q' v'
    b' E' DE' hv' hb' hE' hEreg' Ω' w' cw' hw' hinj' hsurj' k' ψ' coeff' DM' hψ' hcoeff' hexp'
  obtain ⟨kb, AM, AE, hAMAE, h0AE, m0, e0, bruhat, Erel, DR, hErel, hErelS,
    good, hgood, hgoodDR, hmain⟩ := hP
  obtain ⟨kb', AM', AE', hAMAE', h0AE', m0', e0', bruhat', Erel', DR', hErel', hErelS',
    good', hgood', hgoodDR', hmain'⟩ := hP'
  -- Notation.
  let Idx := ArthurTruncation.StandardIndex hG hi ν
  have hsub (S : Idx) : S.roots ⊆ simpleRelativeRoots i ν :=
    fun _ h => (mem_simpleFinset hG hi).mp ((Finset.mem_powerset.mp S.2) h)
  have hLevi (S : Idx) : IsRationalLeviSubgroup (Standard.leviToParabolic i ν S.roots) :=
    (Standard.parabolicStructure i ν hG hi hν S.roots (hsub S)).2.1
  let idx (S : Idx) : StandardIndex F G i ν := ⟨S.roots, hsub S⟩
  let wE (S : Idx) (t : Ω S) :
      RealCharacterParameter F (Standard.parabolicScheme i ν J.roots) ≃ₗ[ℝ]
        RealCharacterParameter F (Standard.parabolicScheme i ν S.roots) :=
    LinearEquiv.ofBijective _
      (realWeylParameter_bijective (hLevi J) (hLevi S) (π S) (hπ S) (hw S t))
  let wE' (S : Idx) (t : Ω' S) :
      RealCharacterParameter F (Standard.parabolicScheme i ν J'.roots) ≃ₗ[ℝ]
        RealCharacterParameter F (Standard.parabolicScheme i ν S.roots) :=
    LinearEquiv.ofBijective _
      (realWeylParameter_bijective (hLevi J') (hLevi S) (π S) (hπ S) (hw' S t))
  let wpar (S : Idx) (t : Ω S) :=
    weylParameter (Standard.leviToParabolic i ν J.roots) (cw S t) (π S)
  let wpar' (S : Idx) (t : Ω' S) :=
    weylParameter (Standard.leviToParabolic i ν J'.roots) (cw' S t) (π S)
  have hwi (S : Idx) (t : Ω S) (y : RealCharacterParameter F (Standard.parabolicScheme i ν J.roots)) :
      imaginaryParameter F _ (wE S t y) = wpar S t (imaginaryParameter F _ y) :=
    (weylParameter_imaginaryParameter _ _ _ y).symm
  have hwi' (S : Idx) (t : Ω' S)
      (y : RealCharacterParameter F (Standard.parabolicScheme i ν J'.roots)) :
      imaginaryParameter F _ (wE' S t y) = wpar' S t (imaginaryParameter F _ y) :=
    (weylParameter_imaginaryParameter _ _ _ y).symm
  let Y : Set ((Fin (n J) → ℝ) × (Fin (n J') → ℝ)) :=
    {x | restrictToTorus F i ν J.roots (e J x.1) - restrictToTorus F i ν J'.roots (e J' x.2) ∈
      relativeRootSpanReal i}
  have hYeq (S₁ S₂ : Idx) (t : Ω S₁) (t' : Ω' S₂) :
      {y : (Fin (n J) → ℝ) × (Fin (n J') → ℝ) |
        restrictToTorus F i ν S₁.roots (((e J).trans (wE S₁ t)) y.1) -
          restrictToTorus F i ν S₂.roots (((e J').trans (wE' S₂ t')) y.2) ∈
            relativeRootSpanReal i} = Y := by
    ext y
    have h1 := restrictToTorus_realWeylParameter_sub_mem hG hi hν (hsub J) (hsub S₁) (π S₁)
      (hπ S₁) (hw S₁ t) (e J y.1)
    have h2 := restrictToTorus_realWeylParameter_sub_mem hG hi hν (hsub J') (hsub S₂) (π S₂)
      (hπ S₂) (hw' S₂ t') (e J' y.2)
    simp only [Set.mem_ofPred_eq, Y, LinearEquiv.trans_apply]
    change _ - _ ∈ _ ↔ _
    constructor
    · intro h
      have e1 : restrictToTorus F i ν J.roots (e J y.1) -
            restrictToTorus F i ν J'.roots (e J' y.2) =
          (restrictToTorus F i ν S₁.roots (wE S₁ t (e J y.1)) -
              restrictToTorus F i ν S₂.roots (wE' S₂ t' (e J' y.2))) -
            (restrictToTorus F i ν S₁.roots (wE S₁ t (e J y.1)) -
              restrictToTorus F i ν J.roots (e J y.1)) +
            (restrictToTorus F i ν S₂.roots (wE' S₂ t' (e J' y.2)) -
              restrictToTorus F i ν J'.roots (e J' y.2)) := by abel
      rw [e1]
      exact add_mem (sub_mem h h1) h2
    · intro h
      have e2 : restrictToTorus F i ν S₁.roots (wE S₁ t (e J y.1)) -
            restrictToTorus F i ν S₂.roots (wE' S₂ t' (e J' y.2)) =
          (restrictToTorus F i ν S₁.roots (wE S₁ t (e J y.1)) -
              restrictToTorus F i ν J.roots (e J y.1)) -
            (restrictToTorus F i ν S₂.roots (wE' S₂ t' (e J' y.2)) -
              restrictToTorus F i ν J'.roots (e J' y.2)) +
            (restrictToTorus F i ν J.roots (e J y.1) -
              restrictToTorus F i ν J'.roots (e J' y.2)) := by abel
      rw [e2]
      exact add_mem (sub_mem h1 h2) h
  -- The parts require open dense domains in the two source parameters.
  obtain ⟨hYclosed, hYopen, hYopen'⟩ := mainTermEqualCentre_projections hG hi (e J) (e J')
  let Zleft : Set ((Fin (n J) → ℝ) × (Fin (n J') → ℝ)) :=
    (Prod.fst ⁻¹' ((e J) ⁻¹' good))ᶜ
  let Zright : Set ((Fin (n J) → ℝ) × (Fin (n J') → ℝ)) :=
    (Prod.snd ⁻¹' ((e J') ⁻¹' good'))ᶜ
  have hZleft := closed_dense_compl_preimage_on hYclosed continuous_fst hYopen
    (hgood (e J)).1 (hgood (e J)).2
  have hZright := closed_dense_compl_preimage_on hYclosed continuous_snd hYopen'
    (hgood' (e J')).1 (hgood' (e J')).2
  -- The vanishing sets of the pairs with `P_{S₁}, P_{S₂} ⊆ Q` not both equal to `Q`.
  have hZv : ∀ (SQ S₁ S₂ : Idx) (t : Ω S₁) (t' : Ω' S₂) (a : Fin k) (b : Fin k'),
      ∃ Zv : Set ((Fin (n J) → ℝ) × (Fin (n J') → ℝ)),
        IsClosed (Y ∩ Zv) ∧ Y ⊆ closure (Y \ Zv) ∧
        ∀ C' : Set ((Fin (n J) → ℝ) × (Fin (n J') → ℝ)), IsCompact C' →
        ∃ c₁ : ℝ, ∀ y ∈ C', y ∉ Zv → S₁.1 ⊆ SQ.1 → S₂.1 ⊆ SQ.1 → (S₁ ≠ SQ ∨ S₂ ≠ SQ) →
        wpar S₁ t (imaginaryParameter F _ (e J y.1)) ∈ DR SQ.1 S₁ t a →
        wpar' S₂ t' (imaginaryParameter F _ (e J' y.2)) ∈ DR' SQ.1 S₂ t' b →
        ∀ (μM' : Measure (AdelicGroupPoints F (Standard.leviScheme i ν SQ.roots))),
          μM'.IsHaarMeasure →
        ∀ (n' : ℕ) (e' : (Fin n' → ℝ) ≃ₗ[ℝ]
            RealCharacterParameter F (Standard.parabolicScheme i ν SQ.roots))
          (β' : (Fin n' → ℝ) → ℝ), Continuous β' → HasCompactSupport β' →
        ∀ (x₁ x₂ : ComplexCharacterParameter F (Standard.parabolicScheme i ν SQ.roots)),
          (∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F (Standard.leviScheme i ν SQ.roots),
            ∀ g : AdelicGroupPoints F G,
              Erel SQ.1 S₁ t a (wpar S₁ t (imaginaryParameter F _ (e J y.1)))
                  (map F _ G (Standard.parabolicHom i ν SQ.roots)
                    (map F _ _ (Standard.leviToParabolic i ν SQ.roots) z) * g) =
                parameterPower F _ x₁ (map F _ _ (Standard.leviToParabolic i ν SQ.roots) z) *
                  Erel SQ.1 S₁ t a (wpar S₁ t (imaginaryParameter F _ (e J y.1))) g) →
          (∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F (Standard.leviScheme i ν SQ.roots),
            ∀ g : AdelicGroupPoints F G,
              Erel' SQ.1 S₂ t' b (wpar' S₂ t' (imaginaryParameter F _ (e J' y.2)))
                  (map F _ G (Standard.parabolicHom i ν SQ.roots)
                    (map F _ _ (Standard.leviToParabolic i ν SQ.roots) z) * g) =
                parameterPower F _ x₂ (map F _ _ (Standard.leviToParabolic i ν SQ.roots) z) *
                  Erel' SQ.1 S₂ t' b (wpar' S₂ t' (imaginaryParameter F _ (e J' y.2))) g) →
        ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₁ < eval T α Tp) →
          HasRegularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ SQ.1 μM' Tp e' β' x₁ x₂
            (Erel SQ.1 S₁ t a (wpar S₁ t (imaginaryParameter F _ (e J y.1))))
            (Erel' SQ.1 S₂ t' b (wpar' S₂ t' (imaginaryParameter F _ (e J' y.2)))) 0 0 := by
    intro SQ S₁ S₂ t t' a b
    by_cases hc : S₁.1 ⊆ SQ.1 ∧ S₂.1 ⊆ SQ.1 ∧ (S₁ ≠ SQ ∨ S₂ ≠ SQ)
    · obtain ⟨h₁, h₂, hne⟩ := hc
      have hL₁ : idx S₁ ≤ 𝓕.finsetIndex SQ.1 := fun _ hα =>
        ⟨h₁ hα, (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp SQ.2 (h₁ hα))⟩
      have hL₂ : idx S₂ ≤ 𝓕.finsetIndex SQ.1 := fun _ hα =>
        ⟨h₂ hα, (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp SQ.2 (h₂ hα))⟩
      obtain ⟨hD₁, hm₁, ⟨R₁, hR₁⟩, ha₁⟩ := hErel SQ.1 S₁ t a hL₁
      obtain ⟨hD₂, hm₂, ⟨R₂, hR₂⟩, ha₂⟩ := hErel' SQ.1 S₂ t' b hL₂
      let np₁ := (StandardParabolicFamily.standardNestedLeviParabolic 𝓕 _ _ hL₁).some
      let np₂ := (StandardParabolicFamily.standardNestedLeviParabolic 𝓕 _ _ hL₂).some
      obtain ⟨Zv, hZc, hZd, hZC⟩ := hvan F G T i ν hG hi hν D hρ K hKmax hK₀ hK hKpos rho
        hsmooth hcalc hrho SQ S₁ S₂ h₁ h₂ hne (ψ S₁ t a) (ψ' S₂ t' b) (hψ S₁ t a)
        (hψ' S₂ t' b) np₁ (Erel SQ.1 S₁ t a) (DR SQ.1 S₁ t a) hD₁ hm₁
        ⟨R₁, fun lam h => hR₁ lam h np₁⟩ ha₁ np₂ (Erel' SQ.1 S₂ t' b) (DR' SQ.1 S₂ t' b) hD₂ hm₂
        ⟨R₂, fun lam h => hR₂ lam h np₂⟩ ha₂ (n J) (n J') ((e J).trans (wE S₁ t))
        ((e J').trans (wE' S₂ t'))
      refine ⟨Zv, ?_, ?_, fun C' hC' => ?_⟩
      · rw [← hYeq S₁ S₂ t t']; exact hZc
      · rw [← hYeq S₁ S₂ t t']; exact hZd
      · obtain ⟨c₁, hc₁⟩ := hZC C' hC'
        refine ⟨c₁, fun y hy hyZ _ _ _ hy₁ hy₂ μM' hμM' n' e' β' hβc hβs x₁ x₂ hx₁ hx₂
          Tp hTp => ?_⟩
        rw [← hwi S₁ t (e J y.1)] at hy₁ hx₁
        rw [← hwi' S₂ t' (e J' y.2)] at hy₂ hx₂
        rw [← hwi S₁ t (e J y.1), ← hwi' S₂ t' (e J' y.2)]
        exact hc₁ y hy hyZ hy₁ hy₂ μM' hμM' n' e' β' hβc hβs x₁ x₂ hx₁ hx₂ Tp hTp
    · refine ⟨∅, by simp, by rw [Set.sdiff_empty]; exact subset_closure, fun C' _ => ⟨0, ?_⟩⟩
      intro y _ _ h₁ h₂ hne
      exact absurd ⟨h₁, h₂, hne⟩ hc
  -- The hyperplanes `⟨w_t λ, (α^∨)_Q⟩ + conj ⟨w_{t'} λ', (α^∨)_Q⟩ = 0`.
  have hZh : ∀ (SQ S₁ S₂ : Idx) (t : Ω S₁) (t' : Ω' S₂) (α : Δ0),
      ∃ Zh : Set ((Fin (n J) → ℝ) × (Fin (n J') → ℝ)),
        IsClosed (Y ∩ Zh) ∧ Y ⊆ closure (Y \ Zh) ∧
        ∀ y, y ∉ Zh → S₁.1 ⊆ SQ.1 → (α : characterLattice T) ∉ SQ.1 →
          complexParameterPairing F (Standard.parabolicScheme i ν S₁.roots)
              (wpar S₁ t (imaginaryParameter F _ (e J y.1)))
              (toCharacterDual F i ν S₁.roots
                (ArthurRelative.levelProjection hG hi ν D SQ.roots (corootVector D α))) +
            (starRingEnd ℂ) (complexParameterPairing F (Standard.parabolicScheme i ν S₂.roots)
              (wpar' S₂ t' (imaginaryParameter F _ (e J' y.2)))
              (toCharacterDual F i ν S₂.roots
                (ArthurRelative.levelProjection hG hi ν D SQ.roots (corootVector D α)))) ≠
            0 := by
    intro SQ S₁ S₂ t t' α
    by_cases hc : S₁.1 ⊆ SQ.1 ∧ (α : characterLattice T) ∉ SQ.1
    · obtain ⟨h₁, hαQ⟩ := hc
      have hα : (α : characterLattice T) ∈ simpleRelativeRoots i ν :=
        (mem_simpleFinset hG hi).mp α.2
      obtain ⟨hc', hd'⟩ := mainTermHyperplane_closed_dense hG hi hν D (hsub J)
        (Finset.coe_subset.mpr h₁) (hsub SQ) (hLevi J) (hLevi S₁) (π S₁) (hπ S₁) (π S₂)
        (hw S₁ t) (cw' S₂ t') (e J) (e J') hα hαQ
      exact ⟨_, hc', hd', fun y hy _ _ h0 => hy h0⟩
    · refine ⟨∅, by simp, by rw [Set.sdiff_empty]; exact subset_closure, ?_⟩
      intro y _ h₁ hαQ
      exact absurd ⟨h₁, hαQ⟩ hc
  choose Zv hZvc hZvd hZvC using hZv
  choose Zh hZhc hZhd hZhne using hZh
  let Z : Set ((Fin (n J) → ℝ) × (Fin (n J') → ℝ)) :=
    ((⋃ q : (Σ SQ : ArthurTruncation.StandardIndex hG hi ν,
          Σ S₁ : ArthurTruncation.StandardIndex hG hi ν,
          Σ S₂ : ArthurTruncation.StandardIndex hG hi ν, Ω S₁ × Ω' S₂ × Fin k × Fin k'),
        Zv q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2) ∪
      (⋃ q : (Σ SQ : ArthurTruncation.StandardIndex hG hi ν,
          Σ S₁ : ArthurTruncation.StandardIndex hG hi ν,
          Σ S₂ : ArthurTruncation.StandardIndex hG hi ν, Ω S₁ × Ω' S₂ × Δ0),
        Zh q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)) ∪
    (Zleft ∪ Zright)
  have hZd : Y ⊆ closure (Y \ Z) := by
    have h1 := subset_closure_diff_iUnion (Y := Y)
      (Z := fun q : (Σ SQ : ArthurTruncation.StandardIndex hG hi ν,
        Σ S₁ : ArthurTruncation.StandardIndex hG hi ν,
        Σ S₂ : ArthurTruncation.StandardIndex hG hi ν, Ω S₁ × Ω' S₂ × Fin k × Fin k') =>
          Zv q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2)
      (fun q => hZvc _ _ _ _ _ _ _) (fun q => hZvd _ _ _ _ _ _ _)
    have h2 := subset_closure_diff_iUnion (Y := Y)
      (Z := fun q : (Σ SQ : ArthurTruncation.StandardIndex hG hi ν,
        Σ S₁ : ArthurTruncation.StandardIndex hG hi ν,
        Σ S₂ : ArthurTruncation.StandardIndex hG hi ν, Ω S₁ × Ω' S₂ × Δ0) =>
          Zh q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)
      (fun q => hZhc _ _ _ _ _ _) (fun q => hZhd _ _ _ _ _ _)
    exact (closed_dense_compl_union (closed_dense_compl_union h1 h2)
      (closed_dense_compl_union hZleft hZright)).2
  -- The threshold.
  obtain ⟨c₀b, hc₀b⟩ := hbasic F G T i ν hG hi hν D hρ K hKmax hK₀ hK hKpos rho hsmooth hrho
    μ₁ hμ₁
  obtain ⟨c₀s, hc₀s⟩ := hsq F G T i ν hG hi hν D hρ K hKmax hK₀ hK hKpos rho hsmooth hcalc hrho
  choose c₁ hc₁ using fun q : (Σ SQ : ArthurTruncation.StandardIndex hG hi ν,
      Σ S₁ : ArthurTruncation.StandardIndex hG hi ν,
      Σ S₂ : ArthurTruncation.StandardIndex hG hi ν, Ω S₁ × Ω' S₂ × Fin k × Fin k') =>
    hZvC q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2 C hC
  let c₀ : ℝ := max c₀b (max c₀s (∑ q, |c₁ q|))
  -- The exponents.
  let A₀ : Finset (V T →ₗ[ℝ] ℝ) :=
    ((AM ×ˢ AE' ∪ AE ×ˢ AM') ∪ AE ×ˢ AE').image (fun p => p.1 + p.2)
  have hA₀ : ∀ a ∈ A₀, a ≠ 0 ∧ ∃ y : characterLattice T → ℝ, (∀ α, y α ≤ 0) ∧
      a = ∑ α ∈ simpleFinset ν hG hi, y α • eval T α := by
    intro a ha
    obtain ⟨⟨a₁, a₂⟩, hp, rfl⟩ := Finset.mem_image.mp ha
    have hmem : (a₁ ∈ AM ∪ AE) ∧ (a₂ ∈ AM' ∪ AE') ∧ (a₁ ∈ AE ∨ a₂ ∈ AE') := by
      simp only [Finset.mem_union, Finset.mem_product] at hp
      rcases hp with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> simp [h1, h2]
    obtain ⟨y₁, hy₁, hy₁e⟩ := hAMAE a₁ hmem.1
    obtain ⟨y₂, hy₂, hy₂e⟩ := hAMAE' a₂ hmem.2.1
    refine ⟨?_, y₁ + y₂, fun α => add_nonpos (hy₁ α) (hy₂ α), ?_⟩
    · rcases hmem.2.2 with h | h
      · have h₁ : ∑ α ∈ simpleFinset ν hG hi, y₁ α • eval T α ≠ 0 := by
          rw [← hy₁e]; rintro rfl; exact h0AE h
        rw [hy₁e, hy₂e, add_comm]
        exact simpleRootNegativeCone_add_ne_zero hG hi y₂ y₁ hy₂ hy₁ h₁
      · have h₂ : ∑ α ∈ simpleFinset ν hG hi, y₂ α • eval T α ≠ 0 := by
          rw [← hy₂e]; rintro rfl; exact h0AE' h
        rw [hy₁e, hy₂e]
        exact simpleRootNegativeCone_add_ne_zero hG hi y₁ y₂ hy₁ hy₂ h₂
    · rw [hy₁e, hy₂e]
      exact simpleRootNegativeCone_add hG hi y₁ y₂
  obtain ⟨Cb, hCb0, hCb⟩ := exists_complexParameterPairing_bound e0
  obtain ⟨Cb', hCb0', hCb'⟩ := exists_complexParameterPairing_bound e0'
  obtain ⟨Rb, hRb⟩ := exists_norm_parameterRestrict_imaginaryParameter_le
    (torusToParabolic F i ν J.roots) e0 (e J) C hC
  obtain ⟨Rb', hRb'⟩ := exists_norm_parameterRestrict_imaginaryParameter_le
    (torusToParabolic F i ν J'.roots) e0' (e J') (Prod.swap '' C) (hC.image continuous_swap)
  let bound₀ (X : V T) : ℝ :=
    Cb (PositiveRealTorus.cocharacterFunctional
        (X - ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν) X)) * (Rb + kb) +
      Cb' (PositiveRealTorus.cocharacterFunctional
        (X - ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν) X)) *
          (Rb' + kb')
  let bnd : ℕ := max kb kb'
  refine ⟨A₀, hA₀, bnd, bnd, c₀, bound₀, Z, fun x hx => hZd hx, ?_⟩
  intro x hxC hxZ hden
  obtain ⟨hxY, hxD, hxD'⟩ := hCx x hxC
  have hxgood : e J x.1 ∈ good := Classical.byContradiction fun h => hxZ (Or.inr (Or.inl h))
  have hxgood' : e J' x.2 ∈ good' := Classical.byContradiction fun h => hxZ (Or.inr (Or.inr h))
  have hxDR := hgoodDR (e J x.1) hxgood
  have hxDR' := hgoodDR' (e J' x.2) hxgood'
  obtain ⟨hautE, hM⟩ := hmain (e J x.1) hxgood hxD
  obtain ⟨hautE', hM'⟩ := hmain' (e J' x.2) hxgood' hxD'
  refine ⟨hautE, hautE', ?_⟩
  let lam := imaginaryParameter F (Standard.parabolicScheme i ν J.roots) (e J x.1)
  let lam' := imaginaryParameter F (Standard.parabolicScheme i ν J'.roots) (e J' x.2)
  let IsRed (SQ : Finset (characterLattice T)) (S : ArthurTruncation.StandardIndex hG hi ν)
      (t : Ω S) : Prop :=
    ∀ α ∈ SQ \ S.1, ∀ lam₀ : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots),
      IsStandardRegularParameter D J.roots 0 lam₀ →
      0 < pair T (restrictToTorus F i ν S.roots (parameterRealPart F _ (wpar S t lam₀)))
        (corootVector D α)
  let IsRed' (SQ : Finset (characterLattice T)) (S : ArthurTruncation.StandardIndex hG hi ν)
      (t : Ω' S) : Prop :=
    ∀ α ∈ SQ \ S.1, ∀ lam₀ : ComplexCharacterParameter F (Standard.parabolicScheme i ν J'.roots),
      IsStandardRegularParameter D J'.roots 0 lam₀ →
      0 < pair T (restrictToTorus F i ν S.roots (parameterRealPart F _ (wpar' S t lam₀)))
        (corootVector D α)
  let φM (SQ : Finset (characterLattice T)) : AdelicGroupPoints F G → ℂ :=
    ∑ S : ArthurTruncation.StandardIndex hG hi ν,
      ∑ t ∈ Finset.univ.filter (fun t : Ω S => S.1 ⊆ SQ ∧ IsRed SQ S t),
        ∑ a, coeff S t a lam • Erel SQ S t a (wpar S t lam)
  let ψM (SQ : Finset (characterLattice T)) : AdelicGroupPoints F G → ℂ :=
    ∑ S : ArthurTruncation.StandardIndex hG hi ν,
      ∑ t ∈ Finset.univ.filter (fun t : Ω' S => S.1 ⊆ SQ ∧ IsRed' SQ S t),
        ∑ b, coeff' S t b lam' • Erel' SQ S t b (wpar' S t lam')
  let φE (SQ : Finset (characterLattice T)) : AdelicGroupPoints F G → ℂ :=
    𝓕.constantTerm (𝓕.finsetIndex SQ) (E lam) - φM SQ
  let ψE (SQ : Finset (characterLattice T)) : AdelicGroupPoints F G → ℂ :=
    𝓕.constantTerm (𝓕.finsetIndex SQ) (E' lam') - ψM SQ
  have hR : ‖e0 (parameterRestrict (torusToParabolic F i ν J.roots) lam)‖ ≤ Rb := hRb x hxC
  have hR' : ‖e0' (parameterRestrict (torusToParabolic F i ν J'.roots) lam')‖ ≤ Rb' :=
    hRb' (Prod.swap x) (Set.mem_image_of_mem _ hxC)
  -- The exponent data of the four parts.
  have hdat : ∀ (SQ : Finset (characterLattice T)) (S : StandardIndex F G i ν),
      letI := 𝓕.affineP S
      letI := 𝓕.finiteTypeP S
      ∃ (nM : ℕ) (nuM : Fin nM → ComplexCharacterParameter F (𝓕.P S))
        (fM : Fin nM → AdelicGroupPoints F G → ℂ) (nE : ℕ)
        (nuE : Fin nE → ComplexCharacterParameter F (𝓕.P S))
        (fE : Fin nE → AdelicGroupPoints F G → ℂ),
        nM ≤ bnd ∧ nE ≤ bnd ∧
        (SQ ∈ Δ0.powerset → S ≤ 𝓕.finsetIndex SQ →
          (∀ j, 𝓕.HasPolynomialOrbit S (nuM j) bnd (fM j)) ∧
          (∀ j, 𝓕.HasPolynomialOrbit S (nuE j) bnd (fE j)) ∧
          𝓕.constantTerm S (φM SQ) = ∑ j, fM j ∧
          𝓕.constantTerm S (φE SQ) = ∑ j, fE j ∧
          (∀ j, (∃ a ∈ AM, ∀ X : V T, (truncatedInnerProductExponent F i ν hG hi hν D S (nuM j)
              (halfModulusParameter F (𝓕.P S)) X).re = a X) ∧
            ‖e0 (parameterRestrict (torusToParabolic F i ν S.1)
              (nuM j - halfModulusParameter F (𝓕.P S)))‖ ≤ Rb + kb) ∧
          (∀ j, (∃ a ∈ AE, ∀ X : V T, (truncatedInnerProductExponent F i ν hG hi hν D S (nuE j)
              (halfModulusParameter F (𝓕.P S)) X).re = a X) ∧
            ‖e0 (parameterRestrict (torusToParabolic F i ν S.1)
              (nuE j - halfModulusParameter F (𝓕.P S)))‖ ≤ Rb + kb)) := by
    intro SQ S
    by_cases hS : SQ ∈ Δ0.powerset ∧ S ≤ 𝓕.finsetIndex SQ
    · obtain ⟨-, -, hct⟩ := hM SQ hS.1
      obtain ⟨⟨n₁, nu₁, deg₁, f₁, hdeg₁, horb₁, hct₁, hex₁⟩,
        ⟨n₂, nu₂, deg₂, f₂, hdeg₂, horb₂, hct₂, hex₂⟩⟩ := hct S hS.2
      obtain ⟨hn₁, hd₁⟩ := card_le_and_le_of_sum_succ_le deg₁ hdeg₁
      obtain ⟨hn₂, hd₂⟩ := card_le_and_le_of_sum_succ_le deg₂ hdeg₂
      refine ⟨n₁, nu₁, f₁, n₂, nu₂, f₂, hn₁.trans (le_max_left _ _),
        hn₂.trans (le_max_left _ _), fun _ _ => ⟨fun j => (horb₁ j).mono
          ((hd₁ j).trans (le_max_left _ _)), fun j => (horb₂ j).mono
          ((hd₂ j).trans (le_max_left _ _)), hct₁, hct₂, fun j => ?_, fun j => ?_⟩⟩
      · obtain ⟨⟨a, ha, -, hre⟩, hnorm⟩ := hex₁ j
        exact ⟨⟨a, ha, hre⟩, hnorm.trans (add_le_add hR le_rfl)⟩
      · obtain ⟨⟨a, ha, -, hre⟩, hnorm, -⟩ := hex₂ j
        exact ⟨⟨a, ha, hre⟩, hnorm.trans (add_le_add hR le_rfl)⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, 0, Fin.elim0, Fin.elim0, Nat.zero_le _, Nat.zero_le _,
        fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hS⟩
  have hdat' : ∀ (SQ : Finset (characterLattice T)) (S : StandardIndex F G i ν),
      letI := 𝓕.affineP S
      letI := 𝓕.finiteTypeP S
      ∃ (nM : ℕ) (nuM : Fin nM → ComplexCharacterParameter F (𝓕.P S))
        (fM : Fin nM → AdelicGroupPoints F G → ℂ) (nE : ℕ)
        (nuE : Fin nE → ComplexCharacterParameter F (𝓕.P S))
        (fE : Fin nE → AdelicGroupPoints F G → ℂ),
        nM ≤ bnd ∧ nE ≤ bnd ∧
        (SQ ∈ Δ0.powerset → S ≤ 𝓕.finsetIndex SQ →
          (∀ j, 𝓕.HasPolynomialOrbit S (nuM j) bnd (fM j)) ∧
          (∀ j, 𝓕.HasPolynomialOrbit S (nuE j) bnd (fE j)) ∧
          𝓕.constantTerm S (ψM SQ) = ∑ j, fM j ∧
          𝓕.constantTerm S (ψE SQ) = ∑ j, fE j ∧
          (∀ j, (∃ a ∈ AM', ∀ X : V T, (truncatedInnerProductExponent F i ν hG hi hν D S (nuM j)
              (halfModulusParameter F (𝓕.P S)) X).re = a X) ∧
            ‖e0' (parameterRestrict (torusToParabolic F i ν S.1)
              (nuM j - halfModulusParameter F (𝓕.P S)))‖ ≤ Rb' + kb') ∧
          (∀ j, (∃ a ∈ AE', ∀ X : V T, (truncatedInnerProductExponent F i ν hG hi hν D S (nuE j)
              (halfModulusParameter F (𝓕.P S)) X).re = a X) ∧
            ‖e0' (parameterRestrict (torusToParabolic F i ν S.1)
              (nuE j - halfModulusParameter F (𝓕.P S)))‖ ≤ Rb' + kb')) := by
    intro SQ S
    by_cases hS : SQ ∈ Δ0.powerset ∧ S ≤ 𝓕.finsetIndex SQ
    · obtain ⟨-, -, hct⟩ := hM' SQ hS.1
      obtain ⟨⟨n₁, nu₁, deg₁, f₁, hdeg₁, horb₁, hct₁, hex₁⟩,
        ⟨n₂, nu₂, deg₂, f₂, hdeg₂, horb₂, hct₂, hex₂⟩⟩ := hct S hS.2
      obtain ⟨hn₁, hd₁⟩ := card_le_and_le_of_sum_succ_le deg₁ hdeg₁
      obtain ⟨hn₂, hd₂⟩ := card_le_and_le_of_sum_succ_le deg₂ hdeg₂
      refine ⟨n₁, nu₁, f₁, n₂, nu₂, f₂, hn₁.trans (le_max_right _ _),
        hn₂.trans (le_max_right _ _), fun _ _ => ⟨fun j => (horb₁ j).mono
          ((hd₁ j).trans (le_max_right _ _)), fun j => (horb₂ j).mono
          ((hd₂ j).trans (le_max_right _ _)), hct₁, hct₂, fun j => ?_, fun j => ?_⟩⟩
      · obtain ⟨⟨a, ha, -, hre⟩, hnorm⟩ := hex₁ j
        exact ⟨⟨a, ha, hre⟩, hnorm.trans (add_le_add hR' le_rfl)⟩
      · obtain ⟨⟨a, ha, -, hre⟩, hnorm, -⟩ := hex₂ j
        exact ⟨⟨a, ha, hre⟩, hnorm.trans (add_le_add hR' le_rfl)⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, 0, Fin.elim0, Fin.elim0, Nat.zero_le _, Nat.zero_le _,
        fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hS⟩
  choose nM nuM fM nE nuE fE hnM hnE hdatS using hdat
  choose nM' nuM' fM' nE' nuE' fE' hnM' hnE' hdatS' using hdat'
  -- The exponents of the cross pairs.
  have hexpo : ∀ (S : StandardIndex F G i ν) (ν₁ ν₂ : ComplexCharacterParameter F (𝓕.P S))
      (a₁ a₂ : V T →ₗ[ℝ] ℝ), (a₁, a₂) ∈ (AM ×ˢ AE' ∪ AE ×ˢ AM') ∪ AE ×ˢ AE' →
      letI := 𝓕.affineP S
      letI := 𝓕.finiteTypeP S
      (∀ X : V T, (truncatedInnerProductExponent F i ν hG hi hν D S ν₁
          (halfModulusParameter F (𝓕.P S)) X).re = a₁ X) →
      (∀ X : V T, (truncatedInnerProductExponent F i ν hG hi hν D S ν₂
          (halfModulusParameter F (𝓕.P S)) X).re = a₂ X) →
      ‖e0 (parameterRestrict (torusToParabolic F i ν S.1)
          (ν₁ - halfModulusParameter F (𝓕.P S)))‖ ≤ Rb + kb →
      ‖e0' (parameterRestrict (torusToParabolic F i ν S.1)
          (ν₂ - halfModulusParameter F (𝓕.P S)))‖ ≤ Rb' + kb' →
      (∃ a ∈ A₀, ∀ X : V T,
          (truncatedInnerProductExponent F i ν hG hi hν D S ν₁ ν₂ X).re = a X) ∧
        ∀ X : V T, |(truncatedInnerProductExponent F i ν hG hi hν D S ν₁ ν₂ X).im| ≤
          bound₀ X := by
    intro S ν₁ ν₂ a₁ a₂ hp h₁ h₂ hn₁ hn₂
    refine ⟨⟨a₁ + a₂, Finset.mem_image.mpr ⟨(a₁, a₂), hp, rfl⟩, fun X => ?_⟩, fun X => ?_⟩
    · rw [truncatedInnerProductExponent_re_eq_add, h₁, h₂]
      rfl
    · rw [truncatedInnerProductExponent_im_eq_sub]
      have b₁ := abs_truncatedInnerProductExponent_im_le (D := D) S e0 Cb hCb ν₁ X
      have b₂ := abs_truncatedInnerProductExponent_im_le (D := D) S e0' Cb' hCb' ν₂ X
      exact (abs_sub _ _).trans (add_le_add
        (b₁.trans (mul_le_mul_of_nonneg_left hn₁ (hCb0 _)))
        (b₂.trans (mul_le_mul_of_nonneg_left hn₂ (hCb0' _))))
  refine ⟨φM, φE, ψM, ψE, nM, nE, nM', nE', nuM, nuE, nuM', nuE', fM, fE, fM', fE', ?_, ?_⟩
  · intro SQ hSQ
    obtain ⟨hφM, hφE, -⟩ := hM SQ hSQ
    obtain ⟨hψM, hψE, -⟩ := hM' SQ hSQ
    refine ⟨fun S => ⟨hnM SQ S, hnE SQ S, hnM' SQ S, hnE' SQ S⟩, hφM, hφE, hψM, hψE,
      (add_sub_cancel _ _).symm, (add_sub_cancel _ _).symm, fun S hS => ?_⟩
    obtain ⟨o₁, o₂, c₁, c₂, x₁, x₂⟩ := hdatS SQ S hSQ hS
    obtain ⟨o₁', o₂', c₁', c₂', x₁', x₂'⟩ := hdatS' SQ S hSQ hS
    refine ⟨o₁, o₂, o₁', o₂', c₁, c₂, c₁', c₂', ?_⟩
    rintro ν₁ ν₂ (⟨⟨j, rfl⟩, ⟨j', rfl⟩⟩ | ⟨⟨j, rfl⟩, ⟨j', rfl⟩⟩ | ⟨⟨j, rfl⟩, ⟨j', rfl⟩⟩)
    · obtain ⟨⟨a₁, ha₁, hr₁⟩, hn₁⟩ := x₁ j
      obtain ⟨⟨a₂, ha₂, hr₂⟩, hn₂⟩ := x₂' j'
      exact hexpo S _ _ a₁ a₂ (by simp [ha₁, ha₂]) hr₁ hr₂ hn₁ hn₂
    · obtain ⟨⟨a₁, ha₁, hr₁⟩, hn₁⟩ := x₂ j
      obtain ⟨⟨a₂, ha₂, hr₂⟩, hn₂⟩ := x₁' j'
      exact hexpo S _ _ a₁ a₂ (by simp [ha₁, ha₂]) hr₁ hr₂ hn₁ hn₂
    · obtain ⟨⟨a₁, ha₁, hr₁⟩, hn₁⟩ := x₂ j
      obtain ⟨⟨a₂, ha₂, hr₂⟩, hn₂⟩ := x₂' j'
      exact hexpo S _ _ a₁ a₂ (by simp [ha₁, ha₂]) hr₁ hr₂ hn₁ hn₂
  intro Tp hTp
  have hTb : ∀ α ∈ simpleRelativeRoots i ν, c₀b < eval T α Tp := fun α hα =>
    (le_max_left _ _).trans_lt (hTp α hα)
  have hTs : ∀ α ∈ simpleRelativeRoots i ν, c₀s < eval T α Tp := fun α hα =>
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hTp α hα)
  have hTv : ∀ q, ∀ α ∈ simpleRelativeRoots i ν, c₁ q < eval T α Tp := fun q α hα =>
    (((le_abs_self _).trans (Finset.single_le_sum (fun q _ => abs_nonneg (c₁ q))
      (Finset.mem_univ q))).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt
      (hTp α hα)
  have hLe : ∀ (SQ : Finset (characterLattice T)) (S : ArthurTruncation.StandardIndex hG hi ν),
      S.1 ⊆ SQ → idx S ≤ 𝓕.finsetIndex SQ := fun SQ S h _ hα => ⟨h hα, hsub S hα⟩
  have hwl (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S) :
      wpar S t lam =
        imaginaryParameter F (Standard.parabolicScheme i ν S.roots) (wE S t (e J x.1)) :=
    (hwi S t (e J x.1)).symm
  have hwl' (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω' S) :
      wpar' S t lam' =
        imaginaryParameter F (Standard.parabolicScheme i ν S.roots) (wE' S t (e J' x.2)) :=
    (hwi' S t (e J' x.2)).symm
  have hwc' (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω' S)
      (z : ComplexCharacterParameter F (Standard.parabolicScheme i ν J'.roots)) :
      wpar' S t (parameterConj F _ z) = parameterConj F _ (wpar' S t z) :=
    weylParameter_parameterConj _ _ _ z
  -- The pairs of terms of `M_Q` and `M'_Q`.
  let φp (SQ : Finset (characterLattice T))
      (p : Σ S : ArthurTruncation.StandardIndex hG hi ν, Ω S × Fin k) :
      AdelicGroupPoints F G → ℂ :=
    Erel SQ p.1 p.2.1 p.2.2 (wpar p.1 p.2.1 lam)
  let ψp (SQ : Finset (characterLattice T))
      (p : Σ S : ArthurTruncation.StandardIndex hG hi ν, Ω' S × Fin k') :
      AdelicGroupPoints F G → ℂ :=
    Erel' SQ p.1 p.2.1 p.2.2 (wpar' p.1 p.2.1 lam')
  let sp (SQ : Finset (characterLattice T)) :
      Finset (Σ S : ArthurTruncation.StandardIndex hG hi ν, Ω S × Fin k) :=
    Finset.univ.filter (fun p => p.1.1 ⊆ SQ ∧ IsRed SQ p.1 p.2.1)
  let sp' (SQ : Finset (characterLattice T)) :
      Finset (Σ S : ArthurTruncation.StandardIndex hG hi ν, Ω' S × Fin k') :=
    Finset.univ.filter (fun p => p.1.1 ⊆ SQ ∧ IsRed' SQ p.1 p.2.1)
  let Vp (SQ : Finset (characterLattice T))
      (p : Σ S : ArthurTruncation.StandardIndex hG hi ν, Ω S × Fin k)
      (p' : Σ S : ArthurTruncation.StandardIndex hG hi ν, Ω' S × Fin k') : ℂ :=
    regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φp SQ p) (ψp SQ p') 0
  let fullVal (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S) (a : Fin k) (t' : Ω' S)
      (b : Fin k') : ℂ :=
    (-1 : ℂ) ^ (Δ0 \ S.1).card *
      ((corootCovolume hG hi ν D S (e S) c : ℂ) *
        Complex.exp (complexParameterPairing F _ (Λ S t t' lam lam')
          (toCharacterDual F i ν S.roots Tp)) *
        inducedInnerProduct K (hK S).isCompact (Standard.parabolicHom i ν S.roots)
          (Standard.leviToParabolic i ν S.roots) (μM S) (e S) (β S) (ψ S t a) (ψ' S t' b) /
        denom S t t' lam lam')
  have hself (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S) (a : Fin k) :
      (⟨S, t, a⟩ : Σ S : ArthurTruncation.StandardIndex hG hi ν, Ω S × Fin k) ∈ sp S.1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _,
      fun α hα => absurd hα (by simp)⟩
  have hself' (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω' S) (b : Fin k') :
      (⟨S, t, b⟩ : Σ S : ArthurTruncation.StandardIndex hG hi ν, Ω' S × Fin k') ∈ sp' S.1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _,
      fun α hα => absurd hα (by simp)⟩
  have hφMeq : ∀ SQ, φM SQ = fun g => ∑ p ∈ sp SQ, coeff p.1 p.2.1 p.2.2 lam * φp SQ p g := by
    intro SQ
    funext g
    simp only [φM, sp, φp, Finset.sum_apply, Finset.sum_filter,
      Fintype.sum_sigma, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  have hψMeq : ∀ SQ, ψM SQ = fun g => ∑ p ∈ sp' SQ, coeff' p.1 p.2.1 p.2.2 lam' * ψp SQ p g := by
    intro SQ
    funext g
    simp only [ψM, sp', ψp, Finset.sum_apply, Finset.sum_filter,
      Fintype.sum_sigma, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  have hautp : ∀ SQ ∈ Δ0.powerset, ∀ p ∈ sp SQ,
      𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) (φp SQ p) := by
    intro SQ hSQ p hp
    have hL := hLe SQ p.1 (Finset.mem_filter.mp hp).2.1
    have hμ : wpar p.1 p.2.1 lam ∈ DR SQ p.1 p.2.1 p.2.2 := hxDR SQ hSQ p.1 p.2.1 p.2.2 hL
    show 𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ)
      (Erel SQ p.1 p.2.1 p.2.2 (wpar p.1 p.2.1 lam))
    rw [hwl] at hμ ⊢
    exact (hErel SQ p.1 p.2.1 p.2.2 hL).2.2.2 _ hμ
  have hautp' : ∀ SQ ∈ Δ0.powerset, ∀ p ∈ sp' SQ,
      𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) (ψp SQ p) := by
    intro SQ hSQ p hp
    have hL := hLe SQ p.1 (Finset.mem_filter.mp hp).2.1
    have hμ : wpar' p.1 p.2.1 lam' ∈ DR' SQ p.1 p.2.1 p.2.2 := hxDR' SQ hSQ p.1 p.2.1 p.2.2 hL
    show 𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ)
      (Erel' SQ p.1 p.2.1 p.2.2 (wpar' p.1 p.2.1 lam'))
    rw [hwl'] at hμ ⊢
    exact (hErel' SQ p.1 p.2.1 p.2.2 hL).2.2.2 _ hμ
  have huniq : ∀ SQ ∈ Δ0.powerset, ∀ φ ψ : AdelicGroupPoints F G → ℂ,
      𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) φ →
      𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) ψ → ∀ v : ℂ,
      HasRegularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp φ ψ 0 v →
        regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp φ ψ 0 = v :=
    fun SQ hSQ φ ψ hφ hψ v h =>
      ((hc₀b SQ (Finset.mem_powerset.mp hSQ) Tp).1 φ ψ hφ hψ).1 0 v h
  -- Pairs with `P_{S₁}` or `P_{S₂}` different from `Q`: the regularized value is `0`.
  have hnonfull : ∀ SQ ∈ Δ0.powerset, ∀ p ∈ sp SQ, ∀ p' ∈ sp' SQ, (p.1.1 ≠ SQ ∨ p'.1.1 ≠ SQ) →
      HasRegularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φp SQ p) (ψp SQ p') 0 0 := by
    intro SQ hSQ p hp p' hp' hne
    obtain ⟨S₁, t, a⟩ := p
    obtain ⟨S₂, t', b⟩ := p'
    let SQ' : ArthurTruncation.StandardIndex hG hi ν := ⟨SQ, hSQ⟩
    have h₁ : S₁.1 ⊆ SQ := (Finset.mem_filter.mp hp).2.1
    have h₂ : S₂.1 ⊆ SQ := (Finset.mem_filter.mp hp').2.1
    have hne' : S₁ ≠ SQ' ∨ S₂ ≠ SQ' :=
      hne.imp (fun h h' => h (congrArg Subtype.val h')) (fun h h' => h (congrArg Subtype.val h'))
    have hL₁ : idx S₁ ≤ 𝓕.finsetIndex SQ := hLe SQ S₁ h₁
    have hL₂ : idx S₂ ≤ 𝓕.finsetIndex SQ := hLe SQ S₂ h₂
    have hL₁' : idx S₁ ≤ idx SQ' := fun _ hα => h₁ hα
    have hL₂' : idx S₂ ≤ idx SQ' := fun _ hα => h₂ hα
    have hJeq : 𝓕.finsetIndex SQ = idx SQ' := Subtype.ext (Set.inter_eq_left.mpr (hsub SQ'))
    obtain ⟨-, hm₁, ⟨R₁, hR₁⟩, -⟩ := hErel SQ S₁ t a hL₁
    obtain ⟨-, hm₂, ⟨R₂, hR₂⟩, -⟩ := hErel' SQ S₂ t' b hL₂
    let np₁ := (StandardParabolicFamily.standardNestedLeviParabolic 𝓕 _ _ hL₁).some
    let np₂ := (StandardParabolicFamily.standardNestedLeviParabolic 𝓕 _ _ hL₂).some
    have hmu₁ : wpar S₁ t lam ∈ DR SQ S₁ t a := hxDR SQ hSQ S₁ t a hL₁
    have hmu₂ : wpar' S₂ t' lam' ∈ DR' SQ S₂ t' b := hxDR' SQ hSQ S₂ t' b hL₂
    have heq₁ := np₁.relativeImaginaryContinuation_splitCentre_mul_of_eq hL₁ hJeq hL₁' (hK S₁)
      (hψ S₁ t a).1.1 (hψ S₁ t a).2.1 hm₁ R₁ (fun mu h => (hR₁ mu h np₁).2) hmu₁
    have heq₂ := np₂.relativeImaginaryContinuation_splitCentre_mul_of_eq hL₂ hJeq hL₂' (hK S₂)
      (hψ' S₂ t' b).1.1 (hψ' S₂ t' b).2.1 hm₂ R₂ (fun mu h => (hR₂ mu h np₂).2) hmu₂
    let ρQ := halfModulusParameter F (Standard.parabolicScheme i ν SQ'.roots)
    let z₁ : ComplexCharacterParameter F (Standard.parabolicScheme i ν SQ'.roots) :=
      𝓕.nestedExponentRestrict hL₁' (wpar S₁ t lam)
    let z₂ : ComplexCharacterParameter F (Standard.parabolicScheme i ν SQ'.roots) :=
      𝓕.nestedExponentRestrict hL₂' (wpar' S₂ t' lam')
    have hxv : x ∉ Zv SQ' S₁ S₂ t t' a b := fun h =>
      hxZ (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨SQ', S₁, S₂, t, t', a, b⟩, h⟩)))
    have hlevi := hc₁ ⟨SQ', S₁, S₂, t, t', a, b⟩ x hxC hxv h₁ h₂ hne' hmu₁ hmu₂
      (μM SQ') (hμM SQ').1
      (n SQ') (e SQ') (β SQ') (hβ SQ').1 (hβ SQ').2.1 (z₁ + ρQ) (z₂ + ρQ) heq₁ heq₂ Tp (hTv _)
    have hexne : ∀ α ∈ simpleFinset ν hG hi \ SQ'.1,
        complexParameterPairing F (Standard.parabolicScheme i ν SQ'.roots)
            ((z₁ + ρQ) + parameterConj F _ (z₂ + ρQ) - (2 : ℂ) • ρQ)
            (toCharacterDual F i ν SQ'.roots (corootVector D α)) +
          (0 : V T →ₗ[ℝ] ℂ)
            (ArthurRelative.levelProjection hG hi ν D SQ'.roots (corootVector D α)) ≠ 0 := by
      intro α hα
      obtain ⟨hαΔ, hαQ⟩ := Finset.mem_sdiff.mp hα
      rw [LinearMap.zero_apply, add_zero,
        complexParameterPairing_shifted_pairExponent z₁ z₂ ρQ parameterConj_halfModulusParameter]
      have e₁ : complexParameterPairing F (Standard.parabolicScheme i ν SQ'.roots) z₁
            (toCharacterDual F i ν SQ'.roots (corootVector D α)) =
          complexParameterPairing F (Standard.parabolicScheme i ν S₁.roots) (wpar S₁ t lam)
            (toCharacterDual F i ν S₁.roots
              (ArthurRelative.levelProjection hG hi ν D SQ'.roots (corootVector D α))) :=
        (LinearMap.congr_fun (nestedExponentPairing F G T i ν hG hi hν D (idx S₁) (idx SQ') hL₁'
          (wpar S₁ t lam)).1 (corootVector D α)).symm
      have e₂ : complexParameterPairing F (Standard.parabolicScheme i ν SQ'.roots) z₂
            (toCharacterDual F i ν SQ'.roots (corootVector D α)) =
          complexParameterPairing F (Standard.parabolicScheme i ν S₂.roots) (wpar' S₂ t' lam')
            (toCharacterDual F i ν S₂.roots
              (ArthurRelative.levelProjection hG hi ν D SQ'.roots (corootVector D α))) :=
        (LinearMap.congr_fun (nestedExponentPairing F G T i ν hG hi hν D (idx S₂) (idx SQ') hL₂'
          (wpar' S₂ t' lam')).1 (corootVector D α)).symm
      rw [e₁, e₂]
      exact hZhne SQ' S₁ S₂ t t' ⟨α, hαΔ⟩ x (fun h => hxZ (Or.inl (Or.inr (Set.mem_iUnion.mpr
        ⟨⟨SQ', S₁, S₂, t, t', ⟨α, hαΔ⟩⟩, h⟩)))) h₁ hαQ
    have hfa := hfact F G T i ν hG hi hν D hρ K hKmax hK₀ hK hKpos rho hsmooth hrho m c hc hspan
      μ₁ hμ₁ s hs hhaar SQ' (μM SQ') (hμM SQ').1 (hμM SQ').2 (n SQ') (e SQ') (β SQ') (hβ SQ').1
      (hβ SQ').2.1 (hβ SQ').2.2 (z₁ + ρQ) (z₂ + ρQ) (φp SQ ⟨S₁, t, a⟩) (ψp SQ ⟨S₂, t', b⟩)
      (hautp SQ hSQ _ hp) (hautp' SQ hSQ _ hp') heq₁ heq₂ Tp 0 hexne 0 hlevi
    rw [mul_zero] at hfa
    exact hfa
  -- Pairs with `P_{S₁} = P_{S₂} = Q`: the factorization of the regularized value.
  have hfull : ∀ (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S) (a : Fin k) (t' : Ω' S)
      (b : Fin k'), HasRegularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ S.1 Tp
        (φp S.1 ⟨S, t, a⟩) (ψp S.1 ⟨S, t', b⟩) 0 (fullVal S t a t' b) := by
    intro S t a t' b
    have hL := hLe S.1 S (Finset.Subset.refl _)
    have hφ : φp S.1 ⟨S, t, a⟩ = (hK S).parameterTwist (ψ S t a) (wpar S t lam) := by
      have hμ : wpar S t lam ∈ DR S.1 S t a := hxDR S.1 S.2 S t a hL
      show Erel S.1 S t a (wpar S t lam) = _
      rw [hwl S t] at hμ ⊢
      exact hErelS S t a _ hμ
    have hψ₂ : ψp S.1 ⟨S, t', b⟩ = (hK S).parameterTwist (ψ' S t' b) (wpar' S t' lam') := by
      have hμ : wpar' S t' lam' ∈ DR' S.1 S t' b := hxDR' S.1 S.2 S t' b hL
      show Erel' S.1 S t' b (wpar' S t' lam') = _
      rw [hwl' S t'] at hμ ⊢
      exact hErelS' S t' b _ hμ
    have hautφ : 𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex S.1)
        ((hK S).parameterTwist (ψ S t a) (wpar S t lam)) := by
      rw [← hφ]; exact hautp S.1 S.2 _ (hself S t a)
    have hautψ : 𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex S.1)
        ((hK S).parameterTwist (ψ' S t' b) (wpar' S t' lam')) := by
      rw [← hψ₂]; exact hautp' S.1 S.2 _ (hself' S t' b)
    have heqφ := StandardParabolicFamily.parameterTwist_splitCentre_mul 𝓕 (idx S) (hK S)
      (hψ S t a).2.1 (wpar S t lam)
    have heqψ := StandardParabolicFamily.parameterTwist_splitCentre_mul 𝓕 (idx S) (hK S)
      (hψ' S t' b).2.1 (wpar' S t' lam')
    have hlevi := hc₀s S (μM S) (hμM S).1 (n S) (e S) (β S) (hβ S).1 (hβ S).2.1 (ψ S t a)
      (ψ' S t' b) (hψ S t a) (hψ' S t' b) (wpar S t lam) (wpar' S t' lam') Tp hTs
    let ρS := halfModulusParameter F (Standard.parabolicScheme i ν S.roots)
    have hexΛ : ∀ H : V T,
        complexParameterPairing F (Standard.parabolicScheme i ν S.roots)
            ((wpar S t lam + ρS) + parameterConj F _ (wpar' S t' lam' + ρS) - (2 : ℂ) • ρS)
            (toCharacterDual F i ν S.roots H) +
          (0 : V T →ₗ[ℝ] ℂ) (ArthurRelative.levelProjection hG hi ν D S.roots H) =
        complexParameterPairing F (Standard.parabolicScheme i ν S.roots) (Λ S t t' lam lam')
          (toCharacterDual F i ν S.roots H) := by
      intro H
      rw [LinearMap.zero_apply, add_zero, complexParameterPairing_shifted_pairExponent
        (wpar S t lam) (wpar' S t' lam') ρS parameterConj_halfModulusParameter]
      show _ = complexParameterPairing F _ (wpar S t lam + wpar' S t' (parameterConj F _ lam')) _
      rw [hwc', map_add, LinearMap.add_apply, complexParameterPairing_parameterConj]
    have hdenS : ∏ α ∈ simpleFinset ν hG hi \ S.1,
        complexParameterPairing F (Standard.parabolicScheme i ν S.roots) (Λ S t t' lam lam')
          (toCharacterDual F i ν S.roots (corootVector D α)) ≠ 0 := hden S t t'
    have hexne : ∀ α ∈ simpleFinset ν hG hi \ S.1,
        complexParameterPairing F (Standard.parabolicScheme i ν S.roots)
            ((wpar S t lam + ρS) + parameterConj F _ (wpar' S t' lam' + ρS) - (2 : ℂ) • ρS)
            (toCharacterDual F i ν S.roots (corootVector D α)) +
          (0 : V T →ₗ[ℝ] ℂ)
            (ArthurRelative.levelProjection hG hi ν D S.roots (corootVector D α)) ≠ 0 := by
      intro α hα
      rw [hexΛ]
      exact Finset.prod_ne_zero_iff.mp hdenS α hα
    have hcent : complexParameterPairing F (Standard.parabolicScheme i ν S.roots)
          (Λ S t t' lam lam') (toCharacterDual F i ν S.roots
            (Tp - ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν) Tp)) =
        complexParameterPairing F (Standard.parabolicScheme i ν S.roots) (Λ S t t' lam lam')
          (toCharacterDual F i ν S.roots Tp) :=
      complexParameterPairing_weylParameter_sub_levelProjection hG hi hν D (hsub J) (hsub J')
        (hsub S) (π S) (hπ S) (hw S t) (hw' S t') (e J x.1) (e J' x.2) hxY Tp
    have hfa : HasRegularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ S.1 Tp
        ((hK S).parameterTwist (ψ S t a) (wpar S t lam))
        ((hK S).parameterTwist (ψ' S t' b) (wpar' S t' lam')) 0
        ((-1 : ℂ) ^ (simpleFinset ν hG hi \ S.1).card *
            (corootCovolume hG hi ν D S (e S) c : ℂ) *
            Complex.exp (complexParameterPairing F (Standard.parabolicScheme i ν S.roots)
                ((wpar S t lam + ρS) + parameterConj F _ (wpar' S t' lam' + ρS) - (2 : ℂ) • ρS)
                (toCharacterDual F i ν S.roots
                  (Tp - ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν) Tp)) +
              (0 : V T →ₗ[ℝ] ℂ) (ArthurRelative.levelProjection hG hi ν D S.roots
                (Tp - ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν) Tp))) /
            (∏ α ∈ simpleFinset ν hG hi \ S.1,
              (complexParameterPairing F (Standard.parabolicScheme i ν S.roots)
                  ((wpar S t lam + ρS) + parameterConj F _ (wpar' S t' lam' + ρS) -
                    (2 : ℂ) • ρS)
                  (toCharacterDual F i ν S.roots (corootVector D α)) +
                (0 : V T →ₗ[ℝ] ℂ)
                  (ArthurRelative.levelProjection hG hi ν D S.roots (corootVector D α)))) *
          inducedInnerProduct K (hK S).isCompact (Standard.parabolicHom i ν S.roots)
            (Standard.leviToParabolic i ν S.roots) (μM S) (e S) (β S) (ψ S t a) (ψ' S t' b)) :=
      hfact F G T i ν hG hi hν D hρ K hKmax hK₀ hK hKpos rho hsmooth hrho m c hc hspan
        μ₁ hμ₁ s hs hhaar S (μM S) (hμM S).1 (hμM S).2 (n S) (e S) (β S) (hβ S).1 (hβ S).2.1
        (hβ S).2.2 (wpar S t lam + ρS) (wpar' S t' lam' + ρS) _ _ hautφ hautψ heqφ heqψ Tp 0
        hexne _ hlevi
    simp only [hexΛ] at hfa
    rw [hcent] at hfa
    rw [hφ, hψ₂]
    convert hfa using 1
    show _ = _ * _ * _ / denom S t t' lam lam' * _
    simp only [fullVal]
    ring
  have hV0 : ∀ SQ ∈ Δ0.powerset, ∀ p ∈ sp SQ, ∀ p' ∈ sp' SQ, (p.1.1 ≠ SQ ∨ p'.1.1 ≠ SQ) →
      Vp SQ p p' = 0 := fun SQ hSQ p hp p' hp' hne =>
    huniq SQ hSQ _ _ (hautp SQ hSQ p hp) (hautp' SQ hSQ p' hp') 0 (hnonfull SQ hSQ p hp p' hp' hne)
  have hVfull : ∀ (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S) (a : Fin k)
      (t' : Ω' S) (b : Fin k'), Vp S.1 ⟨S, t, a⟩ ⟨S, t', b⟩ = fullVal S t a t' b :=
    fun S t a t' b => huniq S.1 S.2 _ _ (hautp S.1 S.2 _ (hself S t a))
      (hautp' S.1 S.2 _ (hself' S t' b)) _ (hfull S t a t' b)
  have hpair : ∀ SQ ∈ Δ0.powerset, ∀ p ∈ sp SQ, ∀ p' ∈ sp' SQ,
      HasRegularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φp SQ p) (ψp SQ p') 0
        (Vp SQ p p') := by
    intro SQ hSQ p hp p' hp'
    by_cases hfp : p.1.1 = SQ ∧ p'.1.1 = SQ
    · obtain ⟨S, t, a⟩ := p
      obtain ⟨S', t', b⟩ := p'
      obtain ⟨h1, h2⟩ := hfp
      have hS' : S' = S := Subtype.ext (h2.trans h1.symm)
      subst hS'
      subst h1
      rw [hVfull]
      exact hfull _ t a t' b
    · rw [hV0 SQ hSQ p hp p' hp' (not_and_or.mp hfp)]
      exact hnonfull SQ hSQ p hp p' hp' (not_and_or.mp hfp)
  refine ⟨fun SQ => ∑ p ∈ sp SQ, ∑ p' ∈ sp' SQ, coeff p.1 p.2.1 p.2.2 lam *
      (starRingEnd ℂ) (coeff' p'.1 p'.2.1 p'.2.2 lam') * Vp SQ p p', fun SQ hSQ => ?_, ?_⟩
  · rw [hφMeq SQ, hψMeq SQ]
    exact sesquilinear_finset_of_fin (𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ))
      (fun φ ψ v => HasRegularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp φ ψ 0 v)
      (fun m m' φs ψs hφs hψs c c' v hv =>
        (hc₀b SQ (Finset.mem_powerset.mp hSQ) Tp).2 hTb m m' φs ψs hφs hψs c c' 0 v hv)
      (sp SQ) (sp' SQ) (φp SQ) (ψp SQ) (hautp SQ hSQ) (hautp' SQ hSQ) _ _ (Vp SQ)
      (hpair SQ hSQ)
  · rw [← Finset.sum_coe_sort Δ0.powerset]
    show _ = ∑ S : ArthurTruncation.StandardIndex hG hi ν, _
    refine Finset.sum_congr rfl fun (S : ArthurTruncation.StandardIndex hG hi ν) _ => ?_
    have hvM : (∑ p ∈ sp S.1, ∑ p' ∈ sp' S.1, coeff p.1 p.2.1 p.2.2 lam *
          (starRingEnd ℂ) (coeff' p'.1 p'.2.1 p'.2.2 lam') * Vp S.1 p p') =
        ∑ x : Ω S × Fin k, ∑ x' : Ω' S × Fin k', coeff S x.1 x.2 lam *
          (starRingEnd ℂ) (coeff' S x'.1 x'.2 lam') * fullVal S x.1 x.2 x'.1 x'.2 := by
      rw [sum_eq_sum_sigma_fiber (sp S.1) S _ (fun x => hself S x.1 x.2) fun p hp hne =>
        Finset.sum_eq_zero fun p' hp' => by
          rw [hV0 S.1 S.2 p hp p' hp' (Or.inl fun h => hne (Subtype.ext h)), mul_zero]]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only
      rw [sum_eq_sum_sigma_fiber (sp' S.1) S _ (fun x' => hself' S x'.1 x'.2) fun p' hp' hne => by
        rw [hV0 S.1 S.2 _ (hself S x.1 x.2) p' hp' (Or.inr fun h => hne (Subtype.ext h)),
          mul_zero]]
      refine Finset.sum_congr rfl fun x' _ => ?_
      dsimp only
      rw [hVfull S x.1 x.2 x'.1 x'.2]
    have hcard : (Δ0 \ S.1).card = Δ0.card - S.1.card :=
      Finset.card_sdiff_of_subset (Finset.mem_powerset.mp S.2)
    have h1 : ((-1 : ℂ) ^ (Δ0.card - S.1.card)) * (-1) ^ (Δ0.card - S.1.card) = 1 := by
      rw [← mul_pow]; norm_num
    show (-1 : ℂ) ^ (Δ0.card - S.1.card) * (∑ p ∈ sp S.1, ∑ p' ∈ sp' S.1,
      coeff p.1 p.2.1 p.2.2 lam * (starRingEnd ℂ) (coeff' p'.1 p'.2.1 p'.2.2 lam') *
        Vp S.1 p p') = _
    rw [hvM]
    simp only [fullVal, hcard, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    linear_combination (coeff S t a lam * (starRingEnd ℂ) (coeff' S t' b lam') *
      ((corootCovolume hG hi ν D S (e S) c : ℂ) *
        Complex.exp (complexParameterPairing F _ (Λ S t t' lam lam')
          (toCharacterDual F i ν S.roots Tp)) *
        inducedInnerProduct K (hK S).isCompact (Standard.parabolicHom i ν S.roots)
          (Standard.leviToParabolic i ν S.roots) (μM S) (e S) (β S) (ψ S t a) (ψ' S t' b) /
        denom S t t' lam lam')) * h1

end Langlands.Global
