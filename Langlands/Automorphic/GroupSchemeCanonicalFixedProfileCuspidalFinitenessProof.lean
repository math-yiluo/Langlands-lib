import Langlands.Automorphic.GroupSchemeCanonicalFixedProfileCuspidalFinitenessStatement
import Langlands.Automorphic.GroupSchemeCanonicalFullAEL2ContinuousCuspidalityProof
import Langlands.Automorphic.GroupSchemeCuspidalConvolutionCompact
import Langlands.Automorphic.GroupSchemeCuspidalForms
import Langlands.Automorphic.GroupSchemeFixedProfileCuspidalFiniteness
import Langlands.Automorphic.GroupSchemeInvariantFormsComparison
import Langlands.Global.AdelicFiniteProjectionReduction

/-! # Fixed-profile cuspidal finiteness on the canonical adelic quotient -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RestrictionSplitCentre

open Langlands.Automorphic (rightCompactProfile)
open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
open AdelicGroupPoints InfiniteAdelicGroupPoints

/-- The finite-dimensional space of cusp forms bounds the space of represented classes. -/
theorem groupSchemeCanonicalFixedProfileCuspidalFiniteness :
    GroupSchemeCanonicalFixedProfileCuspidalFinitenessStatement := by
  classical
  intro F _ _ G _ _ _ hPD hG K hK N d rho hN hrho hsmooth hcalc J hJ L hL E hE
  let H := K.comap (ofInfinite F G).toMonoidHom
  have hH := hK.isMaximalCompact_comap_ofInfinite
  let A := AdelicGroupPoints F G
  let V := FinitePlotSmoothRationalFunctions F G
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  let ev := finitePlotSmoothEvaluation F G
  let C := adelicCuspidalSubrepresentation F G H rho hsmooth hcalc hPD hG hrho hH hN
  let profile (g : A) : V →ₗ[ℂ] (H → ℂ) :=
    (LinearMap.funLeft ℂ ℂ (fun k : H => g * ofInfinite F G k)).comp ev
  let R : Submodule ℂ V :=
    C.toSubmodule ⊓
      ((levelSubmodule F G L).comap (finitePlotSmoothRationalSubrepresentation F G).toSubmodule.subtype ⊓
        ((⨅ z : J, LinearMap.ker (adelicCenterAction F G hsmooth hcalc z.val)) ⊓
          (⨅ g : A, E.comap (profile g))))
  have hRmem (f : V) :
      f ∈ R ↔ f ∈ C ∧ f.val ∈ levelSubmodule F G L ∧
        (∀ z ∈ J, adelicCenterAction F G hsmooth hcalc z f = 0) ∧
        (∀ g : A, (fun k : H => ev f (g * ofInfinite F G k)) ∈ E) := by
    simp only [R, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap,
      LinearMap.mem_ker, Subtype.forall]
    rfl
  have hCusp (f : V) :
      f ∈ C ↔ IsAdelicAutomorphicForm F G H rho hsmooth hcalc f ∧
        f.val ∈ normalizedParabolicCuspidalSubrepresentation F G hPD hG := by
    simpa only [C, mem_normalizedParabolicCuspidalSubrepresentation_iff] using
      mem_adelicCuspidalSubrepresentation F G H rho hsmooth hcalc hPD hG hrho hH hN f
  have hProfile (f : V) (a : InfiniteAdelicGroupPoints F G) (b : FiniteAdelicGroupPoints F G) :
      rightCompactProfile H a (finitePlotSmoothSlice F G b f).val =
        (fun k : H => ev f (pair F G a b * ofInfinite F G k)) := by
    funext k
    change (finitePlotSmoothSlice F G b f).val (a * k.val) =
      ev f (pair F G a b * ofInfinite F G k)
    rw [finitePlotSmoothSlice_apply, ofInfinite_eq_pair, pair_mul, mul_one]
    rfl
  have hLevel (f : V) :
      f.val ∈ levelSubmodule F G L ↔
        ∀ b ∈ L, ∀ g : A, ev f (g * ofFinite F G b) = ev f g := by
    constructor
    · intro hf b hb g
      exact congrArg (fun x : ContinuousRationalFunctions F G => evaluate F G x g) (hf ⟨b, hb⟩)
    · intro hf b
      apply Subtype.ext
      apply Subtype.ext
      funext g
      exact hf b.val b.property g
  have hCenter (f : V) (z : AdelicEnvelopingCenter F G hsmooth) :
      adelicCenterAction F G hsmooth hcalc z f = 0 ↔
        ∀ b : FiniteAdelicGroupPoints F G,
          ∀ h : functionInfiniteSlice F G (ev f) b ∈ InfinitePlotSmoothFunctions F G,
            plotSmoothCenterAction F G hsmooth hcalc z ⟨functionInfiniteSlice F G (ev f) b, h⟩ = 0 := by
    constructor
    · intro hf b hb
      change plotSmoothCenterAction F G hsmooth hcalc z (finitePlotSmoothSlice F G b f) = 0
      rw [← finitePlotSmoothSlice_centerAction]
      change finitePlotSmoothSlice F G b (adelicCenterAction F G hsmooth hcalc z f) = 0
      rw [hf, map_zero]
    · intro hf
      apply finitePlotSmoothSlice_injective F G
      funext b
      change finitePlotSmoothSlice F G b (finitePlotSmoothCenterAction F G hsmooth hcalc z f) =
        finitePlotSmoothSlice F G b 0
      rw [finitePlotSmoothSlice_centerAction, map_zero]
      exact hf b (finitePlotSmoothSlice F G b f).property
  have hRfinite : FiniteDimensional ℂ R :=
    fixedProfileCuspidalFiniteness F G rho hN hrho hG hsmooth hcalc ⟨L, hL⟩ H hH J hJ E hE R
      (fun f hf => ((hRmem f).mp hf).2.1)
      (fun f hf => ((hRmem f).mp hf).2.2.1)
      (fun f hf b a => hProfile f a b ▸ ((hRmem f).mp hf).2.2.2 (pair F G a b))
      (fun f hf => ((hCusp f).mp ((hRmem f).mp hf).1).1.2.2)
      (fun f hf => hasZeroProperParabolicConstantTerms_of_normalized hPD hG f.val
        ((hCusp f).mp ((hRmem f).mp hf).1).2)
  let S := canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG
  let dq := canonicalMeasure F G
  let Q := CanonicalQuotient F G
  let W : Submodule ℂ (Lp ℂ 2 dq) :=
    { carrier := {v | v ∈ S ∧ ∃ f ∈ R,
        IsLeftInvariantUnder F G (canonicalSubgroup F G) (ev f) ∧
          (v : Q → ℂ) =ᵐ[dq] (fun y => ev f y.out)}
      zero_mem' := by
        refine ⟨S.zero_mem, 0, R.zero_mem, ?_, ?_⟩
        · rw [map_zero]; intro x hx g; rfl
        · rw [map_zero]
          exact Lp.coeFn_zero ℂ 2 dq
      add_mem' := by
        rintro v w ⟨hvS, f, hfR, hf, hv⟩ ⟨hwS, g, hgR, hg, hw⟩
        refine ⟨S.add_mem hvS hwS, f + g, R.add_mem hfR hgR, ?_, ?_⟩
        · rw [map_add]
          intro x hx a
          exact congrArg₂ (· + ·) (hf x hx a) (hg x hx a)
        · rw [map_add]
          exact (Lp.coeFn_add v w).trans (hv.add hw)
      smul_mem' := by
        rintro c v ⟨hvS, f, hfR, hf, hv⟩
        refine ⟨S.smul_mem c hvS, c • f, R.smul_mem c hfR, ?_, ?_⟩
        · rw [map_smul]
          intro x hx a
          exact congrArg (c • ·) (hf x hx a)
        · rw [map_smul]
          exact (Lp.coeFn_smul c v).trans (hv.const_smul c) }
  obtain ⟨D, hD, hDmem⟩ := exists_finiteDimensional_of_ae_eq dq (fun y : Q => y.out)
    (S := R.map ev) (by infer_instance)
  have hWD : W ≤ D := by
    rintro v ⟨_, f, hf, _, hv⟩
    exact hDmem v (ev f) (Submodule.mem_map.mpr ⟨f, hf, rfl⟩) hv
  refine ⟨W, Submodule.finiteDimensional_of_le hWD, fun v => ?_⟩
  constructor
  · rintro ⟨hvS, f, hf, hcent, hv⟩
    obtain ⟨hfc, hfl, hfj, hfe⟩ := (hRmem f).mp hf
    exact ⟨hvS, ev f, (isAutomorphicFunctionOn_evaluate_iff F G hsmooth hcalc rho H f).mpr
      ((hCusp f).mp hfc).1, hcent, (hLevel f).mp hfl,
      fun z hz => (hCenter f z).mp (hfj z hz), hfe, hv⟩
  · rintro ⟨hvS, φ, hφ, hcent, hφl, hφj, hφe, hv⟩
    let f := ofRationalSmoothFunction F G φ hφ.1 hφ.2.1
    have hfc :=
      (groupSchemeCanonicalFullAEL2ContinuousCuspidality F G hPD hG f.val hcent v hv).mp hvS
    have hfa := (isAutomorphicFunctionOn_evaluate_iff F G hsmooth hcalc rho H f).mp hφ
    have hf : f ∈ R :=
      (hRmem f).mpr ⟨(hCusp f).mpr ⟨hfa, hfc⟩, (hLevel f).mpr hφl,
        fun z hz => (hCenter f z).mpr (hφj z hz), hφe⟩
    exact ⟨hvS, f, hf, hcent, hv⟩

end Langlands.Global.RestrictionSplitCentre
