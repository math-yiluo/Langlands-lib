import Langlands.Ngo.Local.CoinvariantDual
import Langlands.GroupScheme.Torus.DiagonalizablePower

/-! # The fixed subgroup as a diagonalizable closed immersion -/

noncomputable section
namespace Langlands.Ngo.Local

open CategoryTheory _root_.AlgebraicGeometry Representation Multiplicative
open Langlands.GroupScheme.Diagonalizable

open scoped CategoryTheory.MonObj

universe u v

private theorem restrict_eval (A : CommRingCat.{v}) {M N : Type v}
    [AddCommGroup M] [AddCommGroup N] (f : M →+ N) (U : Over (Spec A))
    (x : U ⟶ (groupScheme A N).X) (m : M) :
    characterPointsEquiv A M U (x ≫ (restrictMap A f).hom.hom) (ofAdd m) =
      characterPointsEquiv A N U x (ofAdd (f m)) :=
  pointsEquiv_restrictMap A f x m

/-- The inertia-fixed functor is represented by the diagonalizable group of
integral coinvariants, compatibly with equivariant maps and ambient actions. -/
theorem coinvariantDual : CoinvariantDualStatement.{u,v} := by
  intro I _ M _ ρ A j
  have hj : IsClosedImmersion j.hom.hom.left :=
    isClosedImmersion_restrictMap A _ (Coinvariants.mk_surjective ρ)
  refine ⟨hj, ?_, ?_, ?_⟩
  · intro U x
    constructor
    · intro hx
      let κ : fixedDualPoints ρ (Γ(U.left, ⊤)) :=
        ⟨characterPointsEquiv A M U x, fun σ m => by
          exact (restrict_eval A (ρ σ).toAddMonoidHom U x m).symm.trans
            (congrArg (fun z => characterPointsEquiv A M U z (ofAdd m)) (hx σ))⟩
      let κ' := (coinvariantDualEquiv ρ _).symm κ
      let y := (characterPointsEquiv A (Coinvariants ρ) U).symm κ'
      have hy : y ≫ j.hom.hom = x := by
        apply (characterPointsEquiv A M U).injective
        apply MonoidHom.ext
        intro m
        refine (restrict_eval A (Coinvariants.mk ρ).toAddMonoidHom U y m.toAdd).trans ?_
        dsimp only [y]
        rw [MulEquiv.apply_symm_apply]
        exact congrArg (fun point : fixedDualPoints ρ (Γ(U.left, ⊤)) => point.val m)
          ((coinvariantDualEquiv ρ _).apply_symm_apply κ)
      have : Mono j.hom.hom := Over.mono_of_mono_left _
      exact ⟨y, hy, fun z hz => (cancel_mono j.hom.hom).mp (hz.trans hy.symm)⟩
    · rintro ⟨y, rfl, _⟩ σ
      have h : j ≫ restrictMap A (ρ σ).toAddMonoidHom = j := by
        dsimp only [j]
        rw [restrictMap_comp]
        congr 1
        exact AddMonoidHom.ext (Coinvariants.mk_self_apply ρ σ)
      rw [Category.assoc]
      exact congrArg (fun f => y ≫ f.hom.hom) h
  · intro N _ τ f
    dsimp only [j]
    rw [restrictMap_comp, restrictMap_comp]
    rfl
  · intro S _ g i
    dsimp only [i]
    rw [restrictMap_comp, restrictMap_comp]
    rfl

end Langlands.Ngo.Local
