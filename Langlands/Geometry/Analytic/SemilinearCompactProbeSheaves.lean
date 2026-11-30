import Langlands.Geometry.Analytic.GroundFieldChangingQuasiEtaleSite
import Langlands.Geometry.Analytic.SemilinearActionLifts
import Langlands.Sheaf.Equivariant.LocalActionDiscretePart

/-! # Quasi-étale sheaves with smooth semilinear actions -/

noncomputable section

open CategoryTheory
open Langlands.Sheaf.Equivariant TwistedOver

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v z

namespace Langlands.Analytic.SpaceOverField

variable {X Y : SpaceOverField.{u, v}}

/-- Postcompose the structural arrows by a varying-field isomorphism. -/
def varyingFieldQuasiEtaleTranslate (e : X ≅ Y) :
    VaryingFieldQuasiEtaleSite X ≌ VaryingFieldQuasiEtaleSite Y :=
  MorphismProperty.Comma.mapRightIso (𝟭 _) (Discrete.natIso fun _ => e)

/-- Translation preserves the compact-probe covering test because the
underlying domains and maps of the comparison families stay the same. -/
theorem varyingFieldQuasiEtaleTranslate_isCocontinuous (e : X ≅ Y) :
    (varyingFieldQuasiEtaleTranslate e).functor.IsCocontinuous
      (varyingFieldQuasiEtaleTopology X) (varyingFieldQuasiEtaleTopology Y) where
  cover_lift {U S} hS := by
    let E := varyingFieldQuasiEtaleTranslate e
    intro C g hC
    obtain ⟨n, V, f, hV, hfS, hf⟩ := hS (E.functor.map g) hC
    let W i := E.inverse.obj (V i)
    let p (i : Fin n) : W i ⟶ C := MorphismProperty.Over.homMk (f i).left (by
      let a : (V i).left ⟶ C.left := (f i).left
      change a ≫ C.hom = (V i).hom ≫ e.inv
      have w : a ≫ (C.hom ≫ e.hom) = (V i).hom := MorphismProperty.Over.w (f i)
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
        congrArg (fun b => b ≫ e.inv) w)
    refine ⟨n, W, p, hV, ?_, hf⟩
    intro i
    change S (E.functor.map (p i ≫ g))
    have h : E.functor.map (p i) = E.counit.app (V i) ≫ f i := by
      apply MorphismProperty.Over.Hom.ext
      rw [MorphismProperty.Comma.comp_left]
      simp [E, varyingFieldQuasiEtaleTranslate, p]
      exact (Category.id_comp (f i).left).symm
    rw [Functor.map_comp, h, Category.assoc]
    exact S.downward_closed (hfS i) (E.counit.app (V i))

variable {G : Type z} [Group G] (ρ : G →* Aut X)

/-- The compact-probe topology is invariant under semilinear translations. -/
instance varyingFieldQuasiEtale_isTranslationInvariant :
    IsTranslationInvariant (P := varyingFieldQuasiEtale) (ρ := ρ)
      (varyingFieldQuasiEtaleTopology X) where
  isCocontinuous g := varyingFieldQuasiEtaleTranslate_isCocontinuous (ρ g).asIso

/-- The topology on the twisted category tests sieves on their ordinary arrows. -/
def varyingFieldTwistedQuasiEtaleTopology :
    GrothendieckTopology (TwistedOver varyingFieldQuasiEtale ρ) :=
  twistedTopology ρ (varyingFieldQuasiEtaleTopology X)

variable [TopologicalSpace G]

/-- The action lifts used to test sections on compact Hausdorff quasi-étale objects. -/
abbrev semilinearCompactLiftSystem :
    LocalActionSystem (TwistedOver varyingFieldQuasiEtale ρ) G :=
  semilinearLiftSystem varyingFieldQuasiEtale ρ (fun U => IsCompactHausdorff U.left)

/-- A quasi-étale sheaf with semilinear action is smooth if, for each admissible lift
on a compact Hausdorff test object, every section is fixed by some open subgroup of `G`
contained in the acting subgroup. For a topological group `G` this says that the
stabilizer of the section in the acting subgroup is open. -/
abbrev SemilinearQuasiEtaleGSheaf (A : Type*) [Category A] {FA : A → A → Type*}
    {CA : A → Type*} [∀ M N, FunLike (FA M N) (CA M) (CA N)] [ConcreteCategory A FA] :=
  (semilinearCompactLiftSystem ρ).DiscreteSheaf A (varyingFieldTwistedQuasiEtaleTopology ρ)

end Langlands.Analytic.SpaceOverField
