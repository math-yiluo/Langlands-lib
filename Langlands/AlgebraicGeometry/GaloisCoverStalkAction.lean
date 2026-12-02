import Langlands.MathlibBase
import Langlands.AlgebraicGeometry.GaloisCoverModuleFiber
import Langlands.Correspondence.Laumon.GenericStalkGaloisAction

/-!
# The fundamental group action on the stalk of the sheaf of a Galois-cover representation

Let `c` be a Galois cover `π : P ⟶ V` with finite group `P` (weil-conjectures'
`AlgebraicGeometry.Scheme.GaloisCover`), `Λ` a commutative ring and `N` a `Λ`-linear
representation of `P` with finite underlying set; `(c.associatedModuleFunctorOver Λ).obj N` is
the associated étale sheaf of `Λ`-modules on `V`. Let `s : Spec Ω ⟶ V` be a geometric point
(`Ω` separably closed) and `p₀ : Spec Ω ⟶ P` a point above it.

This module identifies the stalk of the associated sheaf at `s` with `N`, by evaluation of germs
at `p₀`, and computes the action on it of a group `G` acting naturally on the geometric fibres at
`s` of finite étale `V`-schemes, such as the étale fundamental group: if `g ∈ G` moves the point
`p₀` of the fibre of `P` to `p₀ ≫ γ` (with `γ ∈ P` acting on `P`), then `g` acts on the stalk
as `ρ(γ⁻¹)`.

## Main results

* `IsFiniteLocallyConstantSheaf.galoisAct_toPresheafFiber`: on the stalk of a finite locally
  constant sheaf of `Λ`-modules, `g ∈ G` sends the germ of a section `z` at a finite étale
  neighbourhood `(W, w)` to the germ of `z` at `(W, g • w)`.
* `GaloisCover.sectionEval_sigmaSection`: the value at `(w, p₀)` of the equivariant section of
  the associated module over `P` given by `m ∈ N`, when `w = p₀ ≫ γ`, is `ρ(γ⁻¹) m`.
* `GaloisCover.stalkEquiv`, `GaloisCover.stalkEquiv_toPresheafFiber`: the stalk at `s` of the
  associated sheaf is `N`, the germ of the sheafification of a section `z` at `(W, w)`
  corresponding to the value of `z` at `(w, p₀)`.
* `GaloisCover.stalkEquiv_galoisAct`: the action of `G` on the stalk, as above.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

section GermAction

variable {Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y)
  (G : Type u) [Group G] [∀ P, MulAction G ((FiniteEtale.fiber s).obj P)]
  [PreGaloisCategory.IsNaturalSMul (FiniteEtale.fiber s) G]
  {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ]
  {F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)}

/-- **The action on germs at finite étale neighbourhoods.** For a finite locally constant sheaf
`F` of `Λ`-modules on `Y` and a group `G` acting naturally on the geometric fibres at `s` of
finite étale `Y`-schemes, `g ∈ G` sends the germ of a section `z ∈ F(W)` at a finite étale
neighbourhood `(W, w)` of `s` to the germ of `z` at `(W, g • w)`. -/
lemma IsFiniteLocallyConstantSheaf.galoisAct_toPresheafFiber
    (hF : IsFiniteLocallyConstantSheaf F) (g : G) (W : Y.FiniteEtale)
    (w : (FiniteEtale.fiber s).obj W) (z : F.obj.obj (op W.obj)) :
    hF.galoisAct s G g ((pointSmallEtale s).toPresheafFiber W.obj w F.obj z) =
      (pointSmallEtale s).toPresheafFiber W.obj (g • w) F.obj z := by
  apply (hF.fiberEquiv s).injective
  rw [galoisAct_eq_fiberEquiv, Equiv.apply_symm_apply, fiberEquiv_toPresheafFiber,
    fiberEquiv_toPresheafFiber]
  let f : W ⟶ (FiniteEtale.equivalenceFiniteLocallyConstant Y).inverse.obj hF.toFLC :=
    ObjectProperty.homMk
      (((FiniteEtale.equivalenceFiniteLocallyConstant Y).counitIso.inv.app hF.toFLC).hom.hom.app
        (op W.obj) z).down
  exact (PreGaloisCategory.IsNaturalSMul.naturality g f w).symm

end GermAction

namespace GaloisCover

variable {V : Scheme.{u}} {P : Type u} [Group P] [Finite P]
  (c : Scheme.GaloisCover (ULift.{u + 1} P) V)
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] {s : Spec (.of Ω) ⟶ V}
  (p₀ : Spec (.of Ω) ⟶ c.P) (hp₀ : p₀ ≫ c.π = s)
  (Λ : Type (u + 1)) [CommRing Λ] (N : Rep.{u + 1} Λ P)

local instance : PreservesFilteredColimitsOfSize.{u, u}
    (CategoryTheory.forget (ModuleCat.{u + 1} Λ)) :=
  preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _

/-- If the point `w` of the fibre of the total space `P` at `s` is `p₀ ≫ γ`, then the point
`(w, p₀)` of `P ×_V P` is the image of `p₀` in the `γ`-th component `x ↦ (γ • x, x)` of
`P ×_V P ≅ ∐_{γ ∈ P} P`. -/
lemma sectionPoint_eq_of_left_eq (w : (pointSmallEtale s).fiber.obj c.etaleTotal) (γ : P)
    (hw : w.left = p₀ ≫ c.smul ⟨γ⟩) :
    c.sectionPoint p₀ hp₀ c.etaleTotal w = p₀ ≫ Sigma.ι c.sigmaFamily γ ≫ c.sigmaIso.hom := by
  apply pullback.hom_ext
  · simp only [sectionPoint_fst, Category.assoc, ι_sigmaIso_hom_fst]
    exact hw
  · simp

/-- The equivariant section of the associated module over `P` given by `m ∈ N` takes the value
`ρ(γ⁻¹) m` at the point `(w, p₀)` of `P ×_V P` when `w = p₀ ≫ γ`. -/
lemma sectionEval_sigmaSection (w : (pointSmallEtale s).fiber.obj c.etaleTotal) (γ : P)
    (hw : w.left = p₀ ≫ c.smul ⟨γ⟩) (m : N.V) :
    c.sectionEval p₀ hp₀ Λ N c.etaleTotal w (c.sigmaSection Λ N m) = N.ρ γ⁻¹ m := by
  change N.ρ (c.sigmaIndex (c.sectionPoint p₀ hp₀ c.etaleTotal w default))⁻¹ m = _
  rw [c.sectionPoint_eq_of_left_eq p₀ hp₀ w γ hw, Scheme.Hom.comp_apply, sigmaIndex_apply]

/-- The stalk at `s` of the associated module sheaf of a finite representation `N`, identified
with `N`: the inverse of the isomorphism of stalks induced by sheafification, followed by
evaluation of germs at `p₀` (`GaloisCover.fiberEvalEquiv`). -/
def stalkEquiv [Finite N.V] :
    ((pointSmallEtale s).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj
      ((c.associatedModuleFunctorOver Λ).obj N) ≃ₗ[Λ] N.V :=
  (asIso (((pointSmallEtale s).presheafFiber (A := ModuleCat.{u + 1} Λ)).map
      (toSheafify V.smallEtaleTopology
        (c.equivariantModulePresheafOver Λ N)))).symm.toLinearEquiv ≪≫ₗ
    c.fiberEvalEquiv p₀ hp₀ Λ N

/-- `GaloisCover.stalkEquiv` on germs: the germ at `(W, w)` of the sheafification of an
equivariant section `z` over `W` is sent to the value of `z` at the point `(w, p₀)` of
`W ×_V P`. -/
lemma stalkEquiv_toPresheafFiber [Finite N.V] (W : V.Etale)
    (w : (pointSmallEtale s).fiber.obj W)
    (z : (c.equivariantModulePresheafOver Λ N).obj (op W)) :
    c.stalkEquiv p₀ hp₀ Λ N ((pointSmallEtale s).toPresheafFiber W w
        ((c.associatedModuleFunctorOver Λ).obj N).obj
        ((toSheafify V.smallEtaleTopology (c.equivariantModulePresheafOver Λ N)).app (op W) z)) =
      c.sectionEval p₀ hp₀ Λ N W w z := by
  have h₃ : (toSheafify V.smallEtaleTopology (c.equivariantModulePresheafOver Λ N)).app (op W) ≫
      (pointSmallEtale s).toPresheafFiber W w
        (sheafify V.smallEtaleTopology (c.equivariantModulePresheafOver Λ N)) ≫
      inv (((pointSmallEtale s).presheafFiber (A := ModuleCat.{u + 1} Λ)).map
          (toSheafify V.smallEtaleTopology (c.equivariantModulePresheafOver Λ N))) =
      (pointSmallEtale s).toPresheafFiber W w (c.equivariantModulePresheafOver Λ N) := by
    rw [← GrothendieckTopology.Point.toPresheafFiber_naturality_assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have h := ConcreteCategory.congr_hom h₃ z
  simp only [ConcreteCategory.comp_apply] at h
  change c.fiberEval p₀ hp₀ Λ N (inv (((pointSmallEtale s).presheafFiber
    (A := ModuleCat.{u + 1} Λ)).map (toSheafify V.smallEtaleTopology
      (c.equivariantModulePresheafOver Λ N))) _) = _
  exact (congrArg (c.fiberEval p₀ hp₀ Λ N) h).trans
    (ConcreteCategory.congr_hom (c.toPresheafFiber_fiberEval p₀ hp₀ Λ N W w) z)

variable [Finite Λ] {G : Type u} [Group G] [∀ Q, MulAction G ((FiniteEtale.fiber s).obj Q)]
  [PreGaloisCategory.IsNaturalSMul (FiniteEtale.fiber s) G]

/-- **The action of the fundamental group on the stalk.** Let `G` act naturally on the
geometric fibres at `s` of finite étale `V`-schemes and let the associated sheaf of `N` be
finite locally constant. If `x` is the point `p₀` of the fibre at `s` of the finite étale
`V`-scheme `P` and `g ∈ G` moves it to `p₀ ≫ γ`, then, under `GaloisCover.stalkEquiv`, `g` acts
on the stalk as `ρ(γ⁻¹)`. -/
lemma stalkEquiv_galoisAct [Finite N.V]
    (hF : IsFiniteLocallyConstantSheaf ((c.associatedModuleFunctorOver Λ).obj N))
    (x : (FiniteEtale.fiber s).obj c.toFiniteEtale) (hx : x.left = p₀) (g : G) (γ : P)
    (hγ : (g • x).left = x.left ≫ c.smul ⟨γ⟩) (m : N.V) :
    c.stalkEquiv p₀ hp₀ Λ N (hF.galoisAct s G g ((c.stalkEquiv p₀ hp₀ Λ N).symm m)) =
      N.ρ γ⁻¹ m := by
  let z : (c.equivariantModulePresheafOver Λ N).obj (op c.etaleTotal) := c.sigmaSection Λ N m
  have h1 : (c.stalkEquiv p₀ hp₀ Λ N).symm m = (pointSmallEtale s).toPresheafFiber
      c.toFiniteEtale.obj x ((c.associatedModuleFunctorOver Λ).obj N).obj
      ((toSheafify V.smallEtaleTopology (c.equivariantModulePresheafOver Λ N)).app
        (op c.etaleTotal) z) := by
    rw [LinearEquiv.symm_apply_eq]
    symm
    refine (c.stalkEquiv_toPresheafFiber p₀ hp₀ Λ N c.etaleTotal x z).trans ?_
    refine (c.sectionEval_sigmaSection p₀ hp₀ Λ N x 1 ?_ m).trans ?_
    · rw [hx]
      erw [c.one_smul]
      exact (Category.comp_id _).symm
    · simp
  rw [h1, IsFiniteLocallyConstantSheaf.galoisAct_toPresheafFiber]
  refine (c.stalkEquiv_toPresheafFiber p₀ hp₀ Λ N c.etaleTotal (g • x) z).trans ?_
  exact c.sectionEval_sigmaSection p₀ hp₀ Λ N (g • x) γ (hγ.trans (by rw [hx])) m

end GaloisCover

end AlgebraicGeometry.Scheme
