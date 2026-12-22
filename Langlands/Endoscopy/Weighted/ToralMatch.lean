import Langlands.Endoscopy.Weighted.RootJetDepth
import Langlands.Endoscopy.Weighted.ToralJet
import Langlands.Endoscopy.Weighted.ToralDescent

/-! # Matching toral vectors and Galois actions under perturbation -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.PrimeDescent.UnramifiedStage
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Nonstandard Langlands.Ngo.Nonstandard LocalField toralCoordinate

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {D H : BasedDatum} {Γ : Type v} [Group Γ]
  {ρ : Γ →* D.datum.Aut} {η : Γ →* H.datum.Aut} {S : Set D.I} {U : Set H.I}
  (P : UnramifiedStage F)
  [Algebra F (SeparableClosure P.K)] [IsScalarTower F P.K (SeparableClosure P.K)]

local notation "Ω" => SeparableClosure F
local notation "L" => SeparableClosure P.K
local notation "ν" => algebraicExtensionAddValuation F Ω

/-- A common lower depth for comparing an original vector and a perturbed upper vector. -/
structure ToralMatch (n : ℕ) (X : ToralPoint D Ω) (Y : ToralPoint D L) : Prop where
  roots : RootJetDepth ν X n
  jet : ToralJet F n (pullValues P.closureEquiv Y - X)

namespace ToralMatch
variable {P} {n : ℕ} {X : ToralPoint D (SeparableClosure F)}
  {Y : ToralPoint D (SeparableClosure P.K)}

theorem lower (h : P.ToralMatch n X Y) {m : ℕ} (hm : m ≤ n) :
    ToralJet F m (pullValues P.closureEquiv Y - X) := by
  intro χ
  exact le_trans (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hm)) (h.jet χ)

theorem root_eq (h : P.ToralMatch n X Y) (i : D.I) :
    ν (pullValues P.closureEquiv Y (D.datum.root i)) = ν (X (D.datum.root i)) :=
  h.roots.root_eq (Y := pullValues P.closureEquiv Y) h.jet i

theorem regular (h : P.ToralMatch n X Y) : ToralRegular Y := by
  intro i hi
  apply h.roots.regular (Y := pullValues P.closureEquiv Y) h.jet i
  apply P.closureEquiv.injective
  rw [pullValues_apply, hi, map_zero]

theorem restrict (h : P.ToralMatch n X Y) (R : ParameterRestriction ρ η S U) :
    P.ToralMatch n (X.comp R.e.toLinearMap) (Y.comp R.e.toLinearMap) := by
  refine ⟨?_, fun χ => h.jet (R.e χ)⟩
  intro i
  obtain ⟨j, hj⟩ := R.root i
  change ν (X (R.e (H.datum.root i))) < _
  rw [hj]
  exact h.roots j

variable [Finite Γ] {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient P.K Γ}

omit [Algebra F (SeparableClosure P.K)] [IsScalarTower F P.K (SeparableClosure P.K)] in
private theorem correction (b : RegularParameter π' ρ S) (hy : toralOrbit S Y = b.val)
    (τ : Gal(L/P.K)) :
    ∃ w ∈ leviWeyl D S, ∀ χ, Y ((w * (ρ (π'.proj τ)).weightEquiv) χ) = τ (Y χ) := by
  obtain ⟨w, hw, he⟩ := toralOrbit_eq_iff.mp ((b.property.2 τ Y hy).trans hy.symm)
  refine ⟨w, hw, fun χ => ?_⟩
  let r := (ρ (π'.proj τ)).weightEquiv
  have ht := LinearMap.congr_fun he ((w * r) χ)
  change τ (Y (r.symm (w.symm ((w * r) χ)))) = Y ((w * r) χ) at ht
  rw [LinearEquiv.mul_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at ht
  exact ht.symm

private theorem action_eq (h : P.ToralMatch n X Y)
    (hv : ∀ d : ℕ, d ∣ Nat.card D.datum.weylGroup → ν (d : Ω) = 0)
    (hπ : ∀ τ, π.proj (scalarRestriction P.closureEquiv τ) = π'.proj τ)
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {e : D.X ≃ₗ[ℤ] geometricCharacters T} (he : ToralChart S ρ π.proj X e)
    (τ : Gal(L/P.K)) {w : D.X ≃ₗ[ℤ] D.X} (hw : w ∈ leviWeyl D S)
    (hwY : ∀ χ, Y ((w * (ρ (π'.proj τ)).weightEquiv) χ) = τ (Y χ)) :
    latticeAction e (scalarRestriction P.closureEquiv τ) =
      (w * (ρ (π'.proj τ)).weightEquiv).toLinearMap := by
  obtain ⟨⟨a, ha, heq⟩, hx⟩ := he (scalarRestriction P.closureEquiv τ)
  rw [hπ] at heq
  rw [heq] at hx ⊢
  let σ := scalarRestriction P.closureEquiv τ
  have haw : a = w := by
    refine h.roots.twist hv (Y := pullValues P.closureEquiv Y) h.jet (S := S) ha hw
      (ρ (π'.proj τ)).weightEquiv (galoisValues σ)
      (algebraicExtensionAddValuation_invariant F Ω σ) hx ?_
    intro z
    apply P.closureEquiv.injective
    change P.closureEquiv _ = P.closureEquiv (scalarRestriction P.closureEquiv τ _)
    rw [pullValues_apply, scalarRestriction_apply, pullValues_apply, hwY]
  rw [haw]

/-- Every chart at the original vector works for the perturbed upper vector
with the restricted Galois action. -/
theorem action (h : P.ToralMatch n X Y)
    (hv : ∀ d : ℕ, d ∣ Nat.card D.datum.weylGroup → ν (d : Ω) = 0)
    (hπ : ∀ τ, π.proj (scalarRestriction P.closureEquiv τ) = π'.proj τ)
    (b : RegularParameter π' ρ S) (hy : toralOrbit S Y = b.val)
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {e : D.X ≃ₗ[ℤ] geometricCharacters T} (he : ToralChart S ρ π.proj X e)
    (τ : Gal(L/P.K)) (χ : D.X) :
    Y (latticeAction e (scalarRestriction P.closureEquiv τ) χ) = τ (Y χ) := by
  obtain ⟨w, hw, hwY⟩ := correction b hy τ
  rw [h.action_eq hv hπ he τ hw hwY]
  exact hwY χ

/-- The two character actions agree even though the toral values have changed. -/
theorem chart_eq (h : P.ToralMatch n X Y)
    (hv : ∀ d : ℕ, d ∣ Nat.card D.datum.weylGroup → ν (d : Ω) = 0)
    (hπ : ∀ τ, π.proj (scalarRestriction P.closureEquiv τ) = π'.proj τ)
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {T' : CommGroupScheme (Spec (CommRingCat.of P.K))}
    {e : D.X ≃ₗ[ℤ] geometricCharacters T} {d : D.X ≃ₗ[ℤ] geometricCharacters T'}
    (he : ToralChart S ρ π.proj X e) (hd : ToralChart S ρ π'.proj Y d)
    (τ : Gal(L/P.K)) : latticeAction e (scalarRestriction P.closureEquiv τ) = latticeAction d τ := by
  obtain ⟨⟨w, hw, hdq⟩, hy⟩ := hd τ
  rw [hdq] at hy ⊢
  exact h.action_eq hv hπ he τ hw hy

end ToralMatch
end Langlands.Endoscopy.Weighted.PrimeDescent.UnramifiedStage
