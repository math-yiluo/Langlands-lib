import Langlands.MathlibBase
import WeilConjectures.AlgebraicGeometry.Morphisms.FiniteRingTorsorModuleComparisons
import WeilConjectures.ConstructibleSheaf.EtaleDescent
import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Stalk
import WeilConjectures.Mathlib.CategoryTheory.Sites.Point.ConstantSheaf
import WeilConjectures.SixFunctors.Etale.Derived.InvertibleRestriction

/-!
# Fibres of the étale sheaf associated with a representation of a Galois group

Let `c` be a Galois cover `π : P ⟶ V` of a scheme `V` with finite group `P`
(weil-conjectures' `AlgebraicGeometry.Scheme.GaloisCover`, indexed by `ULift P`), `Λ` a
commutative ring and `N` a `Λ`-linear representation of `P`. Over an étale `V`-scheme `W`, the
presheaf `c.equivariantModulePresheafOver Λ N` of weil-conjectures has as sections the locally
constant maps `z : W ×_V P → N` with `z (g • y) = ρ g (z y)`; its sheafification is the
associated module sheaf `(c.associatedModuleFunctorOver Λ).obj N`.

This module describes the fibre of that presheaf at a geometric point `s : Spec Ω ⟶ V`, `Ω`
separably closed, by evaluating germs at a geometric point `p₀ : Spec Ω ⟶ P` above `s`.

## Main definitions and results

* `sectionEval`, `fiberEval`: evaluation of an equivariant section over `W` at the point
  `(w, p₀)` of `W ×_V P` (`sectionPoint`), and the induced map from the fibre at `s` to `N`.
* `sectionEval_comp`: if an endomorphism `a` of `Spec Ω` satisfies `a ≫ p₀ = p₀ ≫ γ` for a
  deck transformation `γ`, evaluation at `(a ≫ w, p₀)` is `ρ(γ⁻¹)` applied to evaluation at
  `(w, p₀)`.
* `fiberEval_surjective`: evaluation of germs is surjective. Over the étale `V`-scheme `P`
  (`etaleTotal`), `P ×_V P` is the disjoint union of the graphs `{(g • x, x)}`, `g ∈ P`
  (`sigmaIso`, from weil-conjectures' `GaloisCover.isIso_sigmaDesc`), and the section equal to
  `ρ(g⁻¹) m` on the `g`-th graph (`sigmaSection`) has value `m` at `(p₀, p₀)`.
* `fiberEval_bijective`, `fiberEvalEquiv`: for finite `N`, evaluation of germs is a `Λ`-linear
  bijection. The fibre of the presheaf at `s` is isomorphic to `N`
  (`nonempty_presheafFiber_linearEquiv`: the pullback of the associated sheaf to `P` is the
  constant sheaf `N`, weil-conjectures' `associatedModuleFunctorOver_comparisons`), so the
  surjection between finite sets of equal cardinality is bijective.
* `isFiniteLocallyConstantSheaf_associatedModuleFunctorOver`: for `N` finitely generated over
  `Λ`, the associated module sheaf is finite locally constant: its pullback along the surjective
  étale morphism `π` is constant, and finite local constancy descends
  (weil-conjectures' `IsFiniteLocallyConstantSheaf.of_upperStar_of_etale`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme.GaloisCover

variable {V : Scheme.{u}} {P : Type u} [Group P] [Finite P]
  (c : Scheme.GaloisCover (ULift.{u + 1} P) V)

/-- The action on the total space above `W` is a left action. -/
lemma sectionAction_mul' (W : V.Etale) (g h : P) :
    c.sectionAction W (g * h) = c.sectionAction W h ≫ c.sectionAction W g := by
  apply pullback.hom_ext
  · simp [sectionAction]
  · simp only [sectionAction, pullback.map, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc, ← c.mul_smul]
    rfl

lemma sectionAction_one' (W : V.Etale) : c.sectionAction W 1 = 𝟙 _ := by
  apply pullback.hom_ext
  · simp [sectionAction]
  · simp only [sectionAction, pullback.map, pullback.lift_snd, Category.id_comp]
    change _ ≫ c.smul (1 : ULift.{u + 1} P) = _
    rw [c.one_smul, Category.comp_id]

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {s : Spec (.of Ω) ⟶ V}
  (p₀ : Spec (.of Ω) ⟶ c.P) (hp₀ : p₀ ≫ c.π = s)

/-- The geometric point `(w, p₀)` of the total space `W ×_V P` above an étale `V`-scheme `W`,
for a point `w` of `W` over `s`. -/
def sectionPoint (W : V.Etale) (w : (pointSmallEtale s).fiber.obj W) :
    Spec (.of Ω) ⟶ c.sectionSpace W :=
  pullback.lift w.left p₀ ((Over.w w).trans hp₀.symm)

@[reassoc (attr := simp)]
lemma sectionPoint_fst (W : V.Etale) (w : (pointSmallEtale s).fiber.obj W) :
    c.sectionPoint p₀ hp₀ W w ≫ pullback.fst _ _ = w.left :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma sectionPoint_snd (W : V.Etale) (w : (pointSmallEtale s).fiber.obj W) :
    c.sectionPoint p₀ hp₀ W w ≫ pullback.snd _ _ = p₀ :=
  pullback.lift_snd _ _ _

variable (Λ : Type (u + 1)) [CommRing Λ] (N : Rep.{u + 1} Λ P)

/-- Evaluation of an equivariant section over `W` at the point `(w, p₀)` of `W ×_V P`. -/
def sectionEval (W : V.Etale) (w : (pointSmallEtale s).fiber.obj W) :
    (c.equivariantModulePresheafOver Λ N).obj (op W) ⟶ ModuleCat.of Λ N.V :=
  ModuleCat.ofHom
    { toFun z := z.val (c.sectionPoint p₀ hp₀ W w default)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

lemma sectionEval_apply (W : V.Etale) (w : (pointSmallEtale s).fiber.obj W)
    (z : c.equivariantSectionsOver Λ N W) :
    c.sectionEval p₀ hp₀ Λ N W w z = z.val (c.sectionPoint p₀ hp₀ W w default) :=
  rfl

lemma sectionEval_naturality {W W' : V.Etale} (f : W ⟶ W')
    (w : (pointSmallEtale s).fiber.obj W) :
    (c.equivariantModulePresheafOver Λ N).map f.op ≫ c.sectionEval p₀ hp₀ Λ N W w =
      c.sectionEval p₀ hp₀ Λ N W' ((pointSmallEtale s).fiber.map f w) := by
  ext z
  change z.val (c.sectionRestriction f (c.sectionPoint p₀ hp₀ W w default)) =
    z.val (c.sectionPoint p₀ hp₀ W' ((pointSmallEtale s).fiber.map f w) default)
  have h : c.sectionPoint p₀ hp₀ W w ≫ c.sectionRestriction f =
      c.sectionPoint p₀ hp₀ W' ((pointSmallEtale s).fiber.map f w) := by
    apply pullback.hom_ext
    · simp only [sectionRestriction, pullback.map, Category.assoc, pullback.lift_fst,
        sectionPoint_fst_assoc, sectionPoint_fst]
      rfl
    · simp [sectionRestriction]
  rw [← Scheme.Hom.comp_apply, h]

/-- **Evaluation of germs at `p₀`.** The map from the fibre at `s` of the presheaf of equivariant
locally constant sections to `N`, sending the germ of `z` at a pointed étale neighbourhood
`(W, w)` to the value of `z` at the point `(w, p₀)` of `W ×_V P`. -/
def fiberEval :
    (pointSmallEtale s).presheafFiber.obj (c.equivariantModulePresheafOver Λ N) ⟶
      ModuleCat.of Λ N.V :=
  (pointSmallEtale s).presheafFiberDesc (c.sectionEval p₀ hp₀ Λ N)
    (fun _ _ f w ↦ c.sectionEval_naturality p₀ hp₀ Λ N f w)

@[reassoc (attr := simp)]
lemma toPresheafFiber_fiberEval (W : V.Etale) (w : (pointSmallEtale s).fiber.obj W) :
    (pointSmallEtale s).toPresheafFiber W w (c.equivariantModulePresheafOver Λ N) ≫
        c.fiberEval p₀ hp₀ Λ N =
      c.sectionEval p₀ hp₀ Λ N W w :=
  (pointSmallEtale s).toPresheafFiber_presheafFiberDesc _ _ W w

/-- **Changing the geometric point by an automorphism.** Let `a` be an endomorphism of
`Spec Ω` with `a ≫ p₀ = p₀ ≫ γ` for a deck transformation `γ`. If `w'` is the point `a ≫ w` of
an étale neighbourhood, the value of an equivariant section at `(w', p₀)` is `γ⁻¹` applied to
its value at `(w, p₀)`. -/
lemma sectionEval_comp (a : Spec (.of Ω) ⟶ Spec (.of Ω)) (γ : P)
    (hγ : a ≫ p₀ = p₀ ≫ c.smul ⟨γ⟩) (W : V.Etale) (w w' : (pointSmallEtale s).fiber.obj W)
    (hw : w'.left = a ≫ w.left) (z : c.equivariantSectionsOver Λ N W) :
    c.sectionEval p₀ hp₀ Λ N W w' z = N.ρ γ⁻¹ (c.sectionEval p₀ hp₀ Λ N W w z) := by
  rw [sectionEval_apply, sectionEval_apply]
  have h : c.sectionPoint p₀ hp₀ W w' ≫ c.sectionAction W γ = a ≫ c.sectionPoint p₀ hp₀ W w := by
    apply pullback.hom_ext
    · simp [sectionAction, hw]
    · simp only [sectionAction, pullback.map, Category.assoc, pullback.lift_snd,
        sectionPoint_snd_assoc, sectionPoint_snd, hγ]
  have h' : c.sectionAction W γ (c.sectionPoint p₀ hp₀ W w' default) =
      c.sectionPoint p₀ hp₀ W w default := by
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
    congr 1
    exact Subsingleton.elim _ _
  have hz := z.property γ (c.sectionPoint p₀ hp₀ W w' default)
  rw [h'] at hz
  rw [hz, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

@[reassoc (attr := simp)]
lemma sectionAction_fst (W : V.Etale) (g : P) :
    c.sectionAction W g ≫ pullback.fst _ _ = pullback.fst _ _ := by
  simp [sectionAction]

@[reassoc (attr := simp)]
lemma sectionAction_snd (W : V.Etale) (g : P) :
    c.sectionAction W g ≫ pullback.snd _ _ = pullback.snd _ _ ≫ c.smul ⟨g⟩ := by
  simp [sectionAction]

/-- The étale `V`-scheme `P` of a Galois cover. -/
def etaleTotal : V.Etale := MorphismProperty.Over.mk ⊤ c.π c.etale

/-- The constant family `g ↦ P` indexed by the group `P` (not its universe lift). -/
abbrev sigmaFamily : P → Scheme.{u} := fun _ ↦ c.P

/-- The decomposition `∐_{g ∈ G} P ≅ P ×_V P` of a Galois cover, whose `g`-th component is
`x ↦ (g • x, x)`. -/
def sigmaIso : ∐ c.sigmaFamily ≅ c.sectionSpace c.etaleTotal :=
  Sigma.reindex (Equiv.ulift.{u + 1}.symm) (fun _ : ULift.{u + 1} P ↦ c.P) ≪≫
    @asIso _ _ _ _ _ c.isIso_sigmaDesc

lemma ι_sigmaIso_hom (g : P) :
    Sigma.ι c.sigmaFamily g ≫ c.sigmaIso.hom =
      Sigma.ι (fun _ : ULift.{u + 1} P ↦ c.P) ⟨g⟩ ≫
        (@asIso _ _ _ _ _ c.isIso_sigmaDesc).hom := by
  rw [sigmaIso, Iso.trans_hom, ← Category.assoc]
  congr 1
  exact Sigma.ι_reindex_hom (Equiv.ulift.{u + 1}.symm) (fun _ : ULift.{u + 1} P ↦ c.P) g

@[reassoc (attr := simp)]
lemma ι_sigmaIso_hom_fst (g : P) :
    Sigma.ι c.sigmaFamily g ≫ c.sigmaIso.hom ≫ pullback.fst c.etaleTotal.hom c.π =
      c.smul ⟨g⟩ := by
  have h : Sigma.ι (fun _ : ULift.{u + 1} P ↦ c.P) ⟨g⟩ ≫
      (@asIso _ _ _ _ _ c.isIso_sigmaDesc).hom ≫ pullback.fst c.π c.π = c.smul ⟨g⟩ := by
    rw [asIso_hom, Sigma.ι_comp_desc_assoc, pullback.lift_fst]
  rw [reassoc_of% c.ι_sigmaIso_hom g]
  exact h

@[reassoc (attr := simp)]
lemma ι_sigmaIso_hom_snd (g : P) :
    Sigma.ι c.sigmaFamily g ≫ c.sigmaIso.hom ≫ pullback.snd c.etaleTotal.hom c.π = 𝟙 c.P := by
  have h : Sigma.ι (fun _ : ULift.{u + 1} P ↦ c.P) ⟨g⟩ ≫
      (@asIso _ _ _ _ _ c.isIso_sigmaDesc).hom ≫ pullback.snd c.π c.π = 𝟙 c.P := by
    rw [asIso_hom, Sigma.ι_comp_desc_assoc, pullback.lift_snd]
  rw [reassoc_of% c.ι_sigmaIso_hom g]
  exact h

/-- The component index of a point of `P ×_V P`: the `g` with the point in the image of the
`g`-th component `x ↦ (g • x, x)` of `sigmaIso`. -/
def sigmaIndex (y : ↥(c.sectionSpace c.etaleTotal)) : P :=
  ((sigmaMk c.sigmaFamily).symm (c.sigmaIso.inv y)).1

lemma sigmaIndex_apply (g : P) (x : c.P) :
    c.sigmaIndex ((Sigma.ι c.sigmaFamily g ≫ c.sigmaIso.hom) x) = g := by
  rw [sigmaIndex, ← Scheme.Hom.comp_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    ← sigmaMk_mk, Homeomorph.symm_apply_apply]

lemma exists_sigmaIso_hom_apply (y : ↥(c.sectionSpace c.etaleTotal)) :
    ∃ (g : P) (x : c.P), (Sigma.ι c.sigmaFamily g ≫ c.sigmaIso.hom) x = y := by
  obtain ⟨⟨g, x⟩, hx⟩ := (sigmaMk c.sigmaFamily).surjective (c.sigmaIso.inv y)
  refine ⟨g, x, ?_⟩
  rw [Scheme.Hom.comp_apply, ← sigmaMk_mk, hx, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]
  rfl

lemma isLocallyConstant_sigmaIndex : IsLocallyConstant c.sigmaIndex := by
  have h : IsLocallyConstant fun σ : (Σ g : P, c.sigmaFamily g) ↦ σ.1 := fun S ↦
    isOpen_sigma_iff.2 fun i ↦ (isOpen_const : IsOpen {_x : c.P | i ∈ S})
  exact h.comp_continuous ((sigmaMk c.sigmaFamily).symm.continuous.comp
    c.sigmaIso.inv.continuous)

/-- The deck transformation `h` moves the `g`-th component of `P ×_V P` to the `g h⁻¹`-th one:
`(g • x, h • x) = ((g h⁻¹) • (h • x), h • x)`. -/
lemma ι_sigmaIso_hom_sectionAction (g h : P) :
    Sigma.ι c.sigmaFamily g ≫ c.sigmaIso.hom ≫ c.sectionAction c.etaleTotal h =
      c.smul ⟨h⟩ ≫ Sigma.ι c.sigmaFamily (g * h⁻¹) ≫ c.sigmaIso.hom := by
  have e : c.smul ⟨h⟩ ≫ c.smul ⟨g * h⁻¹⟩ = c.smul ⟨g⟩ := by
    rw [← c.mul_smul]
    congr 1
    exact ULift.ext (inv_mul_cancel_right g h)
  apply pullback.hom_ext
  · simp only [Category.assoc, sectionAction_fst, ι_sigmaIso_hom_fst]
    exact e.symm
  · simp only [Category.assoc, sectionAction_snd, ι_sigmaIso_hom_snd_assoc, ι_sigmaIso_hom_snd,
      Category.comp_id]

lemma sigmaIndex_sectionAction (h : P) (y : ↥(c.sectionSpace c.etaleTotal)) :
    c.sigmaIndex (c.sectionAction c.etaleTotal h y) = c.sigmaIndex y * h⁻¹ := by
  obtain ⟨g, x, rfl⟩ := c.exists_sigmaIso_hom_apply y
  rw [← Scheme.Hom.comp_apply, Category.assoc, ι_sigmaIso_hom_sectionAction,
    Scheme.Hom.comp_apply, sigmaIndex_apply, sigmaIndex_apply]

/-- The equivariant section of the associated module over the étale `V`-scheme `P` given by
`m ∈ N`: on the `g`-th component `{(g • x, x)}` of `P ×_V P` it takes the value `ρ(g⁻¹) m`. On
the component `g = 1`, the diagonal, and in particular at `(p₀, p₀)`, its value is `m`. -/
def sigmaSection (m : N.V) : c.equivariantSectionsOver Λ N c.etaleTotal :=
  ⟨⟨fun y ↦ N.ρ (c.sigmaIndex y)⁻¹ m,
      (c.isLocallyConstant_sigmaIndex).comp fun g : P ↦ N.ρ g⁻¹ m⟩,
    fun h y ↦ by
      change N.ρ (c.sigmaIndex (c.sectionAction c.etaleTotal h y))⁻¹ m =
        N.ρ h (N.ρ (c.sigmaIndex y)⁻¹ m)
      rw [sigmaIndex_sectionAction, ← Module.End.mul_apply, ← map_mul, mul_inv_rev, inv_inv]⟩

/-- The point `p₀` of `P`, over `s`, as a point of the étale `V`-scheme `P`. -/
def totalPoint : (pointSmallEtale s).fiber.obj c.etaleTotal :=
  Over.homMk p₀ hp₀

lemma sectionPoint_totalPoint :
    c.sectionPoint p₀ hp₀ c.etaleTotal (c.totalPoint p₀ hp₀) =
      p₀ ≫ Sigma.ι c.sigmaFamily 1 ≫ c.sigmaIso.hom := by
  apply pullback.hom_ext
  · simp only [sectionPoint_fst, Category.assoc, ι_sigmaIso_hom_fst]
    erw [c.one_smul]
    rfl
  · simp

/-- **Evaluation of germs is surjective**: the germ at `(P, p₀)` of `sigmaSection m` evaluates
to `m`. -/
lemma fiberEval_surjective : Function.Surjective (c.fiberEval p₀ hp₀ Λ N) := by
  intro m
  let z : (c.equivariantModulePresheafOver Λ N).obj (op c.etaleTotal) := c.sigmaSection Λ N m
  refine ⟨(pointSmallEtale s).toPresheafFiber c.etaleTotal (c.totalPoint p₀ hp₀)
    (c.equivariantModulePresheafOver Λ N) z, ?_⟩
  refine (congrArg (fun f ↦ f.hom z)
    (c.toPresheafFiber_fiberEval p₀ hp₀ Λ N c.etaleTotal (c.totalPoint p₀ hp₀))).trans ?_
  change N.ρ (c.sigmaIndex
    (c.sectionPoint p₀ hp₀ c.etaleTotal (c.totalPoint p₀ hp₀) default))⁻¹ m = m
  rw [sectionPoint_totalPoint, Scheme.Hom.comp_apply, sigmaIndex_apply]
  simp

/-- The fibre of the presheaf of equivariant sections at `p₀ ≫ π` is isomorphic to `N`: the
sheafification map induces an isomorphism on fibres, the pullback of the associated sheaf to `P`
is the constant sheaf `N` (`associatedModuleFunctorOver_comparisons`), and the fibre of a
pullback at `p₀` is the fibre at `p₀ ≫ π`. -/
lemma nonempty_presheafFiber_linearEquiv :
    Nonempty (((pointSmallEtale (p₀ ≫ c.π)).presheafFiber (A := ModuleCat.{u + 1} Λ)).obj
      (c.equivariantModulePresheafOver Λ N) ≃ₗ[Λ] N.V) := by
  obtain ⟨⟨e⟩, -⟩ := c.associatedModuleFunctorOver_comparisons Λ
  have : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u + 1} Λ)) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  let ψ := asIso (((pointSmallEtale (p₀ ≫ c.π)).presheafFiber (A := ModuleCat.{u + 1} Λ)).map
    (toSheafify V.smallEtaleTopology (c.equivariantModulePresheafOver Λ N)))
  exact ⟨(ψ ≪≫ ((Etale.upperStarCompSheafFiberIso (ModuleCat.{u + 1} Λ) c.π p₀).app
      ((c.associatedModuleFunctorOver Λ).obj N)).symm ≪≫
    (pointSmallEtale p₀).sheafFiber.mapIso (e.app N) ≪≫
    (pointSmallEtale p₀).sheafFiberConstantSheafIso _).toLinearEquiv⟩

/-- **Evaluation of germs is bijective** for a finite representation `N`: it is surjective
(`fiberEval_surjective`) between finite sets of the same cardinality
(`nonempty_presheafFiber_linearEquiv`). -/
lemma fiberEval_bijective [Finite N.V] : Function.Bijective (c.fiberEval p₀ hp₀ Λ N) := by
  subst hp₀
  obtain ⟨e⟩ := c.nonempty_presheafFiber_linearEquiv p₀ Λ N
  have : Finite (((pointSmallEtale (p₀ ≫ c.π)).presheafFiber (A := ModuleCat.{u + 1} Λ)).obj
      (c.equivariantModulePresheafOver Λ N)) := Finite.of_equiv _ e.toEquiv.symm
  exact (c.fiberEval_surjective p₀ rfl Λ N).bijective_of_nat_card_le (Nat.card_congr e.toEquiv).le

/-- Evaluation of germs at `p₀`, as a linear equivalence, for a finite representation `N`. -/
def fiberEvalEquiv [Finite N.V] :
    ((pointSmallEtale s).presheafFiber (A := ModuleCat.{u + 1} Λ)).obj
      (c.equivariantModulePresheafOver Λ N) ≃ₗ[Λ] N.V :=
  LinearEquiv.ofBijective (c.fiberEval p₀ hp₀ Λ N).hom (c.fiberEval_bijective p₀ hp₀ Λ N)

/-- **The associated module sheaf of a finitely generated representation is finite locally
constant**: its pullback to `P` is the constant sheaf `N`
(`associatedModuleFunctorOver_comparisons`), and finite local constancy descends along the
surjective étale morphism `π`. -/
lemma isFiniteLocallyConstantSheaf_associatedModuleFunctorOver [Module.Finite Λ N.V] :
    IsFiniteLocallyConstantSheaf (FA := fun M N : ModuleCat.{u + 1} Λ ↦ M →ₗ[Λ] N)
      (CA := fun M : ModuleCat.{u + 1} Λ ↦ M) ((c.associatedModuleFunctorOver Λ).obj N) := by
  obtain ⟨⟨e⟩, -⟩ := c.associatedModuleFunctorOver_comparisons Λ
  have := c.etale
  have := c.surjective
  have : Module.Finite Λ ((forget₂ (Rep.{u + 1} Λ P) (ModuleCat.{u + 1} Λ)).obj N) :=
    ‹Module.Finite Λ N.V›
  have : IsFiniteLocallyConstantSheaf (FA := fun M N : ModuleCat.{u + 1} Λ ↦ M →ₗ[Λ] N)
      (CA := fun M : ModuleCat.{u + 1} Λ ↦ M)
      ((forget₂ (Rep.{u + 1} Λ P) (ModuleCat.{u + 1} Λ) ⋙
        constantSheaf c.P.smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj N) :=
    Etale.isFiniteLocallyConstantSheaf_constantSheaf (X := c.P)
      ((forget₂ (Rep.{u + 1} Λ P) (ModuleCat.{u + 1} Λ)).obj N)
  have : IsFiniteLocallyConstantSheaf (FA := fun M N : ModuleCat.{u + 1} Λ ↦ M →ₗ[Λ] N)
      (CA := fun M : ModuleCat.{u + 1} Λ ↦ M)
      ((Etale.upperStar (ModuleCat.{u + 1} Λ) c.π).obj ((c.associatedModuleFunctorOver Λ).obj N)) :=
    IsFiniteLocallyConstantSheaf.of_iso (e.app N).symm
  exact IsFiniteLocallyConstantSheaf.of_upperStar_of_etale c.π _

end AlgebraicGeometry.Scheme.GaloisCover
