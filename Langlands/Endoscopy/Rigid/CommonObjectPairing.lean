import Langlands.Endoscopy.Rigid.QuotientTorusPairing
import Langlands.Endoscopy.Rigid.InflationPairing

/-! # Two torus pairings differing by a Tate–Nakayama value

Let `(fᵢ, f̄ᵢ, gᵢ) : Xᵢ → X'` be morphisms of Kaletha's category `𝒯` and let the dual elements
`ṡᵢ` on `Xᵢ` be pulled back from `ṡ'` on `X'`. If the images of rigid cocycles `C₁`, `C₂` in
`S'(K)` differ by a locally constant Galois cocycle `e` up to a coboundary, then the pairings
`⟨[C₂], ṡ₂⟩` and `⟨[C₁], ṡ₁⟩` differ by the Tate–Nakayama value of `[e]` at the restriction of
`ṡ'` to `X_*(S')` (Kaletha 2016, proof of Proposition 5.6).
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj
open LocalDuality Multiplicative

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [IsSepClosure F K] [IsGalois F K]

/-- **Two pairings differing by a Tate–Nakayama value.** Let `(fᵢ, f̄ᵢ, gᵢ) : Xᵢ → X'` be
morphisms of `𝒯` and `ṡᵢ = ṡ' ∘ (f̄ᵢ)_*`. Let `C₁`, `C₂` be rigid cocycles with
`f₂(C₂(w)) = t⁻¹ f₁(C₁(w)) e(σ_w) σ_w(t)` for a locally constant Galois cocycle `e` of `S'` and
`t ∈ S'(K)`, and let `v` be the Tate–Nakayama value of `[e]` at a fixed `κ ∈ \hat{S'}` with
`κ(λ) = ṡ'(q'_* λ)`. Then `⟨[C₂], ṡ₂⟩ = ⟨[C₁], ṡ₁⟩ v`. -/
theorem torusPairing_eq_mul_of_cocycle_comparison
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : ∀ y, inv y = GaloisCohomology.Local.invariant F K y)
    {W : UExtension F K} {iotaT : TorusFamily W} (hiota : IsKalethaTorusFamily inv W iotaT)
    {X₁ X₂ X' : TorusObject F} (hX₁ : X₁.IsValid K) (hX₂ : X₂.IsValid K) (hX' : X'.IsValid K)
    (f₁ : X₁.S ⟶ X'.S) (fbar₁ : X₁.Sbar ⟶ X'.Sbar) (g₁ : X₁.Z ⟶ X'.Z)
    (hz₁ : X₁.z ≫ CommGroupScheme.groupHom f₁ = g₁ ≫ X'.z) (hq₁ : X₁.q ≫ fbar₁ = f₁ ≫ X'.q)
    (f₂ : X₂.S ⟶ X'.S) (fbar₂ : X₂.Sbar ⟶ X'.Sbar) (g₂ : X₂.Z ⟶ X'.Z)
    (hz₂ : X₂.z ≫ CommGroupScheme.groupHom f₂ = g₂ ≫ X'.z) (hq₂ : X₂.q ≫ fbar₂ = f₂ ≫ X'.q)
    (s₁ : TorusDualPlus (K := K) X₁) (s₂ : TorusDualPlus (K := K) X₂)
    (s' : TorusDualPlus (K := K) X')
    (hs₁ : ∀ ybar : Ylat F K X₁.Sbar, s₁ (ofAdd (YbarPlus.mk X₁.q ybar)) =
      s' (ofAdd (YbarPlus.mk X'.q (latticeMap fbar₁ ybar))))
    (hs₂ : ∀ ybar : Ylat F K X₂.Sbar, s₂ (ofAdd (YbarPlus.mk X₂.q ybar)) =
      s' (ofAdd (YbarPlus.mk X'.q (latticeMap fbar₂ ybar))))
    (C₁ : RigidCocycle W (affinePoints X₁.S.toGrp (CommAlgCat.of F K)) (pointSubgroup K X₁.z))
    (C₂ : RigidCocycle W (affinePoints X₂.S.toGrp (CommAlgCat.of F K)) (pointSubgroup K X₂.z))
    (e : Cocycle (K ≃ₐ[F] K) (affinePoints X'.S.toGrp (CommAlgCat.of F K)))
    (he : IsLocallyConstant e.val) (t : affinePoints X'.S.toGrp (CommAlgCat.of F K))
    (h : ∀ w : W.carrier,
      affinePointsTarget X₂.S.toGrp (CommGroupScheme.groupHom f₂) (CommAlgCat.of F K)
          (C₂.val.val w) =
        t⁻¹ * (affinePointsTarget X₁.S.toGrp (CommGroupScheme.groupHom f₁) (CommAlgCat.of F K)
          (C₁.val.val w) * e.val (W.proj w)) * W.proj w • t)
    (κ : fixedDual (torusAction F K X'.S))
    (hκ : ∀ lam : Ylat F K X'.S,
      κ.val (ofAdd lam) = s' (ofAdd (YbarPlus.mk X'.q (latticeMap X'.q lam))))
    {v : ℂˣ} (hv : HasTorusValue F K X'.S κ (lcClass e he) v) :
    torusPairing iotaT X₂ hX₂ (RigidH1.mk W C₂) s₂ =
      torusPairing iotaT X₁ hX₁ (RigidH1.mk W C₁) s₁ * v := by
  rw [torusPairing_eq_mul_of_schemeMap_eq hiota hX₁ hX₂ hX' f₁ fbar₁ g₁ hz₁ hq₁ f₂ fbar₂ g₂ hz₂
    hq₂ s₁ s₂ s' hs₁ hs₂ _ _ _
    (schemeMap_mk_eq_mul_schemeInflation f₁ g₁ hz₁ f₂ g₂ hz₂ C₁ C₂ e he t h)]
  exact congrArg (torusPairing iotaT X₁ hX₁ (RigidH1.mk W C₁) s₁ * ·)
    (torusPairing_schemeInflation hinv hiota X' hX' (lcClass e he) s' κ hκ hv)

end Langlands.Endoscopy.Rigid
