import Langlands.Endoscopy.Weighted.FacetTameSplitPoint
import Langlands.Endoscopy.Weighted.FacetWeightDetection
import Langlands.Endoscopy.Weighted.FacetTransportProof

/-! # Triviality of the character action over the field of a rational chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GradedNilpotent
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {t : Transport R k} {N : ℕ}

local notation "K" => SeparableClosure F

/-- A character annihilated by all tangent vectors in the separable closure is
divisible by the residue characteristic, also in mixed characteristic. -/
private theorem residue_dvd_of_tangent_zero (A : FieldFrame k F) (χ : D.X)
    (hχ : ∀ X : ToralPoint D K, X χ = 0) :
    ∃ ψ : D.X, χ = ringChar k • ψ := by
  have hd : ringChar k ∣ ringChar K := by
    rw [← Algebra.ringChar_eq F K]
    exact ringChar_dvd_of_natCast A ((ringChar.spec F _).mpr dvd_rfl)
  let e := (Module.finBasis ℤ D.X).equivFun
  have : CharP K (ringChar K) := ringChar.charP K
  have h (i : Fin (Module.finrank ℤ D.X)) : (ringChar k : ℤ) ∣ e χ i := by
    apply dvd_trans (Int.natCast_dvd_natCast.mpr hd)
    apply (CharP.intCast_eq_zero_iff K (ringChar K) _).mp
    exact hχ ((Algebra.linearMap ℤ K).comp ((LinearMap.proj i).comp e.toLinearMap))
  choose z hz using h
  refine ⟨e.symm z, e.injective ?_⟩
  rw [map_nsmul, LinearEquiv.apply_symm_apply]
  funext i
  change e χ i = ringChar k • z i
  rw [nsmul_eq_mul, hz]

variable {l : Type u} [Field l] [Algebra F l] {j : l →ₐ[F] SeparableClosure F}

/-- The action on the character lattice of any realized operator fixing the
field of definition pointwise is trivial. -/
theorem Chart.RationalOver.weight_eq_one (hr : C.RationalOver j)
    (hg : WaldspurgerGood N (ringChar k)) (hrank : Module.finrank ℤ D.X ≤ N)
    (ht : C.Realizes t) {σ : K ≃ₐ[F] K} {τ : TameOperator k}
    (hσ : ∀ a : l, σ (j a) = j a) (hτ : τ.RealizedBy B σ) :
    t.weight τ = 1 := by
  by_cases h0 : Module.finrank ℤ D.X = 0
  · have : Subsingleton D.X := Module.finrank_zero_iff.mp h0
    exact LinearEquiv.ext fun _ => Subsingleton.elim _ _
  have hp : 3 ≤ ringChar k := by
    have := hg.2.1
    omega
  have hχ (χ : D.X) (X : ToralPoint D K) : X ((t.weight τ).symm χ - χ) = 0 := by
    have heq := C.expand.injective ((ht.tangent τ σ hτ X).symm.trans (hr.tangent σ hσ X))
    rw [map_sub, sub_eq_zero]
    exact σ.injective (LinearMap.congr_fun (congrArg Prod.fst heq) χ)
  obtain ⟨H, hH, hfin⟩ := weightImageStatement ht
  have hw : t.weight τ ∈ H := by
    rw [← SetLike.mem_coe, hH]
    exact ⟨τ, rfl⟩
  suffices (⟨t.weight τ, hw⟩ : H) = 1 from congrArg Subtype.val this
  apply toralRepresentation_injective k hp H
  apply LinearEquiv.ext
  intro X
  apply LinearMap.ext
  intro χ
  change X ((t.weight τ).symm χ) = X χ
  obtain ⟨ψ, hψ⟩ := residue_dvd_of_tangent_zero A _ (hχ χ)
  rw [← sub_eq_zero, ← map_sub, hψ, map_nsmul, nsmul_eq_mul, ringChar.Nat.cast_ringChar, zero_mul]

/-- The Galois action on the chart torus over `j(l)` is componentwise in all
of its character values. -/
theorem Chart.RationalOver.torus (hr : C.RationalOver j)
    (hg : WaldspurgerGood N (ringChar k)) (hrank : Module.finrank ℤ D.X ≤ N)
    (ht : C.Realizes t) (σ : K ≃ₐ[F] K) (hσ : ∀ a : l, σ (j a) = j a)
    (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    ∃ h', σ • C.point h = C.point h' ∧ ∀ χ : D.X,
      σ (Lie.characterValue (C.L.weight χ) h : K) =
        (Lie.characterValue (C.L.weight χ) h' : K) := by
  obtain ⟨τ, hτ⟩ := WeightImage.exists_realizedBy B σ
  obtain ⟨h', hh', hv⟩ := ht.torus τ σ hτ h
  rw [hr.weight_eq_one hg hrank ht hσ hτ] at hv
  exact ⟨h', hh', hv⟩

end Langlands.Endoscopy.Weighted.Facet
