import Langlands.Covering.CentralCoverEisensteinAbsoluteConvergence
import Langlands.Covering.CentralCoverSliceLocality
import Langlands.Global.AdelicEisensteinFiniteCompactChangeProof
import Langlands.Global.AdelicMaximalCompactFactors

/-! # Finite change of compact for covering parameter twists -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator InfinitePlotSmoothFunctions)
open Langlands.Global.InfiniteAdelicGroupPoints (plotSmoothEnvelopingAction)

section Cutoff

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] {π : E →* AdelicGroupPoints F G}

private def finiteIndicator (S : Set (FiniteAdelicGroupPoints F G)) :
    (E → ℂ) →ₗ[ℂ] E → ℂ where
  toFun f := ((fun x => finite F G (π x)) ⁻¹' S).indicator f
  map_add' f g := by
    classical
    funext x
    by_cases hx : finite F G (π x) ∈ S <;> simp [Set.indicator, hx]
  map_smul' c f := by
    classical
    funext x
    by_cases hx : finite F G (π x) ∈ S <;> simp [Set.indicator, hx]

/-- A clopen cutoff on the finite adelic coordinates preserves covering automorphy
when the cutoff respects left invariance and is stable under an open finite level. -/
theorem IsCoverAutomorphicFunctionOn.indicator_finite
    {N d : ℕ} {rho : MatrixRepresentation G (Fin N)}
    {hsmooth : SmoothOfRelativeDimension d G.X.hom} {hcalc : AdelicDifferentialCommutator F G hsmooth}
    {Γ : Subgroup E} {Kinf : Subgroup (InfiniteAdelicGroupPoints F G)} {φ : E → ℂ}
    (hφ : IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ Kinf rho φ)
    (hπ : IsFiniteCentralCovering π) (S : Set (FiniteAdelicGroupPoints F G)) (hS : IsClopen S)
    (hLeft : ∀ x ∈ Γ, ∀ e : E, finite F G (π (x * e)) ∈ S ↔ finite F G (π e) ∈ S)
    (L : OpenSubgroup (FiniteAdelicGroupPoints F G))
    (hRight : ∀ k ∈ L, ∀ b : FiniteAdelicGroupPoints F G, b * k ∈ S ↔ b ∈ S) :
    IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ Kinf rho (finiteIndicator (π := π) S φ) := by
  classical
  let cut := finiteIndicator (π := π) S
  change IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ Kinf rho (cut φ)
  obtain ⟨hInv, hSmooth, hFinite, hCenter, hGrowth⟩ := hφ
  have hproj : Continuous (fun x : E => finite F G (π x)) :=
    (finite F G).continuous.comp hπ.isCoveringMap.continuous
  have hcut (f : E → ℂ) (e : E) : cut f e = if finite F G (π e) ∈ S then f e else 0 := rfl
  have hslice {e : E} (h : InfinitePlotSmoothFunctions F G) (hh : IsArchimedeanSlice π φ e h.val) :
      IsArchimedeanSlice π (cut φ) e
        (if finite F G (π e) ∈ S then h else 0 : InfinitePlotSmoothFunctions F G).val := by
    filter_upwards [hh] with y hy x hxy
    rw [hcut, map_mul, map_mul, hxy, finite_ofInfinite, mul_one]
    by_cases he : finite F G (π e) ∈ S
    · simp only [ite_eq_left he, hy x hxy]
    · simp only [ite_eq_right he, Submodule.coe_zero, Pi.zero_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx e
    simp only [hcut, hLeft x hx e, hInv x hx e]
  · obtain ⟨L₀, hL₀, hFixed⟩ := hSmooth.2.2
    let Lf := L.toSubgroup.comap ((finite F G).toMonoidHom.comp π)
    refine ⟨(hS.preimage hproj).continuous_indicator hSmooth.1, ?_, L₀ ⊓ Lf, ?_, ?_⟩
    · intro e
      obtain ⟨h, hh⟩ := hSmooth.2.1 e
      exact ⟨_, hslice h hh⟩
    · refine ⟨fun x hx => hL₀.1 x hx.1, ?_⟩
      obtain ⟨V, hV, hVL⟩ := hL₀.2
      have hLf : (Lf : Set E) ∈ 𝓝 1 :=
        (L.isOpen.preimage hproj).mem_nhds (Lf.one_mem)
      exact ⟨V ∩ Lf, inter_mem hV hLf, fun x hx hInf => ⟨hVL x hx.1 hInf, hx.2⟩⟩
    · intro y hy e
      have hyf : finite F G (π y) ∈ L := hy.2
      have hmem : finite F G (π (e * y)) ∈ S ↔ finite F G (π e) ∈ S := by
        rw [map_mul, map_mul]
        exact hRight _ hyf _
      simp only [hcut, hmem, hFixed y hy.1 e]
  · let orbitSpan (f : E → ℂ) :=
      Submodule.span ℂ (Set.range fun k : infiniteSubgroupPreimage π Kinf => fun e : E => f (e * k))
    let : FiniteDimensional ℂ (orbitSpan φ) := hFinite
    change FiniteDimensional ℂ (orbitSpan (cut φ))
    apply Submodule.finiteDimensional_of_le (S₂ := (orbitSpan φ).map cut)
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    refine ⟨_, Submodule.subset_span ⟨k, rfl⟩, ?_⟩
    have hk : finite F G (π k.val) = 1 := by
      obtain ⟨x, _, hx⟩ := k.property
      change ofInfinite F G x = π k.val at hx
      rw [← hx, finite_ofInfinite]
    funext e
    simp only [hcut, map_mul, hk, mul_one]
  · obtain ⟨J, hJ, hAnn⟩ := hCenter
    refine ⟨J, hJ, fun z hz e h hh => ?_⟩
    obtain ⟨f, hf⟩ := hSmooth.2.1 e
    change (plotSmoothEnvelopingAction F G hsmooth hcalc z.val h).val 1 = 0
    rw [plotSmoothEnvelopingAction_slice_eq hcalc hπ.isCoveringMap hh (hslice f hf) z.val]
    by_cases he : finite F G (π e) ∈ S
    · rw [ite_eq_left he]
      exact hAnn z hz e f hf
    · rw [ite_eq_right he, map_zero]
      rfl
  · obtain ⟨C, hC, R, hR⟩ := hGrowth
    refine ⟨C, hC, R, fun e => ?_⟩
    by_cases he : finite F G (π e) ∈ S
    · simpa only [hcut, ite_eq_left he] using hR e
    · rw [hcut, ite_eq_right he, norm_zero]
      exact (norm_nonneg _).trans (hR e)

end Cutoff

/-- For maximal compacts with common infinite projection, the covering parameter twist
is a finite sum of twists of fixed covering automorphic cutoffs, with entire
coefficients from the difference of the two Iwasawa heights. -/
def CoverEisensteinFiniteCompactCutoffsStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (K L : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) (hL : IsIwasawaCompact p L),
    IsMaximalCompactSubgroup F G K → IsMaximalCompactSubgroup F G L →
    K.map (infinite F G).toMonoidHom = L.map (infinite F G).toMonoidHom →
    ∀ (E : Type v) [Group E] [TopologicalSpace E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ → IsUnipotentLift π σ _ jU →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ : E → ℂ),
    let Γ := parabolicCoverSubgroup σ iU l jU
    let Kinf := K.comap (ofInfinite F G).toMonoidHom
    IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ Kinf rho φ →
    ∃ (S : Finset (RealCharacterDual F P)) (cut : RealCharacterDual F P → E → ℂ),
      (∀ v ∈ S, IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ (L.comap (ofInfinite F G).toMonoidHom)
        rho (cut v)) ∧
      ∀ (lam : ComplexCharacterParameter F P) (e : E),
        parameterTwist hK π φ lam e =
          ∑ v ∈ S, Complex.exp (complexParameterPairing F P lam v) * parameterTwist hL π (cut v) lam e

theorem coverEisensteinFiniteCompactCutoffs : CoverEisensteinFiniteCompactCutoffsStatement.{u, v} := by
  classical
  intro F _ _ G P M U _ _ _ p _ iU l K L hK hL hmaxK hmaxL hinf E _ _ π σ jU hπ hσ hjU
    N d rho hsmooth hcalc φ Γ Kinf hφ
  let Δ (g : AdelicGroupPoints F G) := hK.height g - hL.height g
  let δ (b : FiniteAdelicGroupPoints F G) := Δ (ofFinite F G b)
  let Lf : OpenSubgroup (FiniteAdelicGroupPoints F G) :=
    ⟨K.map (finite F G).toMonoidHom ⊓ L.map (finite F G).toMonoidHom,
      (IsMaximalCompactSubgroup.isOpen_finite F G K hmaxK).inter
        (IsMaximalCompactSubgroup.isOpen_finite F G L hmaxL)⟩
  have hOpen := IsMaximalCompactSubgroup.isOpen_intersection_of_infinite_eq F G K L hmaxL hinf
  obtain ⟨S, hFiber, hTwist⟩ := hK.exists_parameterTwist_clopen_decomposition hL hOpen
  have hΔ (g : AdelicGroupPoints F G) : Δ g = δ (finite F G g) := by
    simpa only [pair_projections] using hK.height_sub_pair_eq_of_infinite_eq hL hmaxK hmaxL hinf
      (infinite F G g) (finite F G g)
  have hParabolic : parabolicQuotientSubgroup F p iU l ≤ (map F P G p).toMonoidHom.range := by
    apply sup_le
    · rintro _ ⟨x, rfl⟩
      exact ⟨map F U P iU x, (map_comp_apply_of_hom iU x).symm⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨map F M P l (rational F M x), (map_comp_apply_of_hom l (rational F M x)).symm⟩
  have hfactor (H : Subgroup (AdelicGroupPoints F G)) (hH : IsMaximalCompactSubgroup F G H) :
      H.comap (ofInfinite F G).toMonoidHom = H.map (infinite F G).toMonoidHom := by
    ext k
    constructor
    · intro hk
      exact ⟨_, hk, infinite_ofInfinite F G k⟩
    · rintro ⟨x, hx, rfl⟩
      exact ((hH.mem_iff x).mp hx).1
  have hArch : Kinf = L.comap (ofInfinite F G).toMonoidHom := by
    change K.comap (ofInfinite F G).toMonoidHom = L.comap (ofInfinite F G).toMonoidHom
    rw [hfactor K hmaxK, hfactor L hmaxL, hinf]
  refine ⟨S, fun v e => if Δ (π e) = v then φ e else 0, ?_, ?_⟩
  · intro v _
    let T : Set (FiniteAdelicGroupPoints F G) := {b | δ b = v}
    have hT : IsClopen T := (hFiber v).preimage (ofFinite F G).continuous
    have hLeft (x : E) (hx : x ∈ Γ) (e : E) : finite F G (π (x * e)) ∈ T ↔ finite F G (π e) ∈ T := by
      have hproj : π x ∈ parabolicQuotientSubgroup F p iU l := by
        rw [← map_parabolicCoverSubgroup iU l hσ hjU]
        exact ⟨x, hx, rfl⟩
      obtain ⟨y, hy⟩ := hParabolic hproj
      change δ (finite F G (π (x * e))) = v ↔ δ (finite F G (π e)) = v
      rw [← hΔ, ← hΔ, map_mul, ← hy]
      have hshift : Δ (map F P G p y * π e) = Δ (π e) := by
        dsimp only [Δ]
        rw [hK.height_map_mul, hL.height_map_mul]
        abel
      change Δ (map F P G p y * π e) = v ↔ Δ (π e) = v
      rw [hshift]
    have ofFinite_mem {C : Subgroup (AdelicGroupPoints F G)}
        (hC : IsMaximalCompactSubgroup F G C) {k : FiniteAdelicGroupPoints F G}
        (hk : k ∈ C.map (finite F G).toMonoidHom) : ofFinite F G k ∈ C := by
      rw [IsMaximalCompactSubgroup.eq_comap_prod F G C hC]
      change infinite F G (ofFinite F G k) ∈ C.map (infinite F G).toMonoidHom ∧
        finite F G (ofFinite F G k) ∈ C.map (finite F G).toMonoidHom
      rw [infinite_ofFinite, finite_ofFinite]
      exact ⟨one_mem _, hk⟩
    have hRight (k : FiniteAdelicGroupPoints F G) (hk : k ∈ Lf)
        (b : FiniteAdelicGroupPoints F G) : b * k ∈ T ↔ b ∈ T := by
      have hkK := ofFinite_mem hmaxK (show k ∈ K.map (finite F G).toMonoidHom from hk.1)
      have hkL := ofFinite_mem hmaxL (show k ∈ L.map (finite F G).toMonoidHom from hk.2)
      change Δ (ofFinite F G (b * k)) = v ↔ Δ (ofFinite F G b) = v
      rw [map_mul]
      dsimp only [Δ]
      rw [hK.height_mul_right _ hkK, hL.height_mul_right _ hkL]
    rw [← hArch]
    convert hφ.indicator_finite hπ T hT hLeft Lf hRight using 1
    funext e
    change (if Δ (π e) = v then φ e else 0) = if δ (finite F G (π e)) = v then φ e else 0
    rw [hΔ]
  · intro lam e
    exact hTwist (fun _ => φ e) lam (π e)

end Langlands.Covering.CentralCover
