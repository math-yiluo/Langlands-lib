import Langlands.Covering.CentralCoverEisensteinAnalyticSystemStatement
import Langlands.Covering.CentralCoverEisensteinSystemDominationStatement

/-! # Local finiteness of the characterizing system on a covering

The covering analogues of Bernstein–Lapid's Theorem 7.2 and the domination conclusion
of Proposition 8.4 imply the analytic-system statement for Eisenstein series.
Compactness of the closure of a bounded coordinate domain gives a single growth exponent.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Global Langlands.Analysis.Meromorphic

/-- The covering analytic system follows from covering local finiteness and domination. -/
theorem coverEisensteinAnalyticSystem_of_localFiniteness_of_domination
    (hLF : CoverLocalFinitenessStatement.{u, v})
    (hD : CoverEisensteinSystemDominationStatement.{u, v}) :
    CoverEisensteinAnalyticSystemStatement.{u, v} := by
  intro F _ _ G P M U A _ _ _ p _ iU l a r _ _ _ hA hT hG hU
    E _ _ _ π σ jU hπ hσ hjU K hK N d rho hN hrho hsmooth hcalc φ hKmax hφ
  have : Smooth G.X.hom := SmoothOfRelativeDimension.smooth (n := d) (f := G.X.hom)
  obtain ⟨R₀, hR₀⟩ := hD F G P M U A p iU l a r hA hT hG hU E π σ jU hπ hσ hjU K hK rho
    hN hrho hsmooth hcalc φ hKmax hφ
  refine ⟨R₀, fun n e W hW => ?_⟩
  obtain ⟨T, iT, ν, hmax, hgen, Ua, instA, u, instC, t, nZ, z, D, X, hX, L, hL, hLc,
    R₁, hR⟩ := hR₀ n e W hW
  have hloc := fun s₀ : (⊤ : TopologicalSpace.Opens (Fin n → ℂ)) =>
    hLF F G T iT ν hG hmax hgen E π σ hπ hσ Ua u t nZ z D rho hN hrho hsmooth hcalc n ⊤ X hX
      L hL hLc s₀
  choose V hV using hloc
  have hVo : ∀ i, IsOpen (V i) := fun i => (hV i).1
  have hVmem : ∀ i, i ∈ V i := fun i => (hV i).2.1
  choose R' hR' using fun i => (hV i).2.2
  have hKc : IsCompact (closure (W : Set (Fin n → ℂ))) := hW.isCompact_closure
  have hopen : ∀ i, IsOpen (Subtype.val '' V i) := fun i =>
    (⊤ : TopologicalSpace.Opens (Fin n → ℂ)).isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
      (hVo i)
  have hcover : closure (W : Set (Fin n → ℂ)) ⊆ ⋃ i, Subtype.val '' V i := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨⟨x, trivial⟩, ⟨x, trivial⟩, hVmem _, rfl⟩
  obtain ⟨fin, hfin⟩ := hKc.elim_finite_subcover (fun i => Subtype.val '' V i) hopen hcover
  let R : ℝ := |R₁| + ∑ i ∈ fin, |R' i|
  have hsum_nonneg : 0 ≤ ∑ i ∈ fin, |R' i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hR₁ : R₁ ≤ R := (le_abs_self R₁).trans (le_add_of_nonneg_right hsum_nonneg)
  have hR'le : ∀ i ∈ fin, R' i ≤ R := fun i hi =>
    (le_abs_self _).trans ((Finset.single_le_sum (fun j _ => abs_nonneg (R' j)) hi).trans
      (le_add_of_nonneg_left (abs_nonneg R₁)))
  obtain ⟨Idx, eqn, c, hAn, hdom, huniq, haut⟩ := hR R hR₁
  refine ⟨R, L, hL, Idx, eqn, c, hAn, ?_, huniq, haut⟩
  intro s₀
  have hs₀ : (s₀ : Fin n → ℂ) ∈ closure (W : Set (Fin n → ℂ)) := subset_closure s₀.2
  obtain ⟨i, hi, y, hy, hys⟩ := Set.mem_iUnion₂.mp (hfin hs₀)
  let incl : W → (⊤ : TopologicalSpace.Opens (Fin n → ℂ)) :=
    TopologicalSpace.Opens.inclusion (le_top : W ≤ ⊤)
  have hincl : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) 1 incl :=
    contMDiff_inclusion le_top
  refine ⟨incl ⁻¹' V i, (hVo i).preimage hincl.continuous, ?_, ?_⟩
  · have : incl s₀ = y := Subtype.ext hys.symm
    show incl s₀ ∈ V i
    rw [this]
    exact hy
  · obtain ⟨m, ℓ, hhol, hinj, hsub⟩ := hR' i R (hR'le i hi)
    refine ⟨m, fun s => ℓ (incl s), fun v lf => ?_, fun s hs => hinj _ hs,
      fun s hs => (hdom s).trans (hsub _ hs)⟩
    exact (hhol v lf).comp (hincl.mdifferentiable one_ne_zero).mdifferentiableOn
      (fun s hs => hs)

end Langlands.Covering.CentralCover
