import Langlands.AlgebraicGeometry.Picard.FieldExtensionLineBundlePowers
import WeilConjectures.AlgebraicGeometry.SchemeFrobenius

/-! # Pulling back a line bundle along the absolute Frobenius -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.Scheme.Modules Langlands.AlgebraicGeometry.Picard

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianVariety.FrobeniusLineBundle

open CocycleGluing

/-- **Frobenius pullback of a line bundle.** On a scheme in which the prime `p` vanishes, the
pullback of a line bundle `L` along the `p ^ n`-power absolute Frobenius is isomorphic to the
tensor power `L ^ (p ^ n)`. -/
theorem nonempty_pullback_iterateFrobenius_iso (X : Scheme.{u}) {p : ℕ} (hp : p.Prime)
    (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ) (L : LineBundle X) :
    Nonempty ((Scheme.Modules.pullback (X.iterateFrobenius hp hX n)).obj L.obj ≅
      tensorPow L.obj (p ^ n)) := by
  let F := X.iterateFrobenius hp hX n
  have hframes : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      ∃ e : Γ(L.obj, U), Scheme.Modules.IsFrameOn e U := fun x => by
    obtain ⟨U, hxU, e, he⟩ :=
      OpenImmersionIdeal.exists_isFrameOn_of_isLocallyFreeRankOne L.property x
    exact ⟨U, hxU, e, he⟩
  choose T hT e he using hframes
  have hcov : (⨆ i, T i) = ⊤ := top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hT x⟩
  let g := frameCocycle e he
  have hg : IsCocycle g := isCocycle_of_isTransition he (isTransition_frameCocycle he)
  let φ := frameIso he (isTransition_frameCocycle he) hcov
  have hpc : pullbackCocycle F g = g ^ (p ^ n) := by
    funext i j
    apply Units.ext
    refine ((pullbackCocycle_val F g i j).trans
      (congrArg (fun f : Γ(X, T i ⊓ T j) ⟶ Γ(X, F ⁻¹ᵁ (T i ⊓ T j)) ↦
        f (g i j : Γ(X, T i ⊓ T j))) F.appLE_eq_app)).trans ?_
    simp only [Pi.pow_apply, Units.val_pow_eq_pow_val]
    exact Scheme.iterateFrobenius_app_apply X hp hX n _ _
  exact ⟨(Scheme.Modules.pullback F).mapIso φ ≪≫ pullbackIso F g hcov hg ≪≫
    eqToIso (congrArg glued hpc) ≪≫ (powerIso g hg hcov (p ^ n)).symm ≪≫
    (tensorPowIso φ (p ^ n)).symm⟩

end Langlands.AbelianVariety.FrobeniusLineBundle
