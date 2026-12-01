/-
The lemma `sectionAction_comp_sectionRestriction` and the section `Sheaf` are adapted from
weil-conjectures (https://github.com/formal-arithmetic-geometry/weil-conjectures) at commit
a25955cde4f85f67bef3149a6efc3efe20c22132, file
`WeilConjectures/ConstructibleSheaf/TorsorEquivariantModuleIsSheaf.lean`,
Copyright (c) 2026 Bin Wu, Apache License 2.0. See licenses/WeilConjectures/LICENSE.
Modified in Langlands-lib, 30 November 2026: the private declarations `restriction_action`,
`functionPresheaf`, `functionPresheaf_isSheaf`, `equivarianceSubfunctor` and
`equivarianceSubfunctor_isSheaf` become the public declarations
`sectionAction_comp_sectionRestriction`, `continuousFunctionPresheaf`,
`continuousFunctionPresheaf_isSheaf`, `equivarianceSubfunctorOver` and
`equivarianceSubfunctorOver_isSheaf` of the namespace `AlgebraicGeometry.Scheme.GaloisCover`,
and `Scheme.GaloisCover.equivariantModulePresheaf_isSheaf` becomes
`equivariantModulePresheafOver_isSheaf`; the coefficients `ZMod ℓ`, with scalars restricted along
`ULift.ringEquiv`, are replaced by an arbitrary commutative ring `R : Type (u + 1)` and the
presheaf `equivariantModulePresheafOver R N` of weil-conjectures'
`FiniteRingTorsorAssociatedModule`; the sheaf obtained is identified with the associated sheaf
(`associatedModuleFunctorOverObjIso`).
-/
import Langlands.MathlibBase
import Mathlib.RepresentationTheory.FiniteIndex
import WeilConjectures.AlgebraicGeometry.Morphisms.FiniteRingTorsorAssociatedModule
import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Defs

/-!
# Sheaves attached to representations through Galois covers, and induction

Let `c` be a finite étale Galois cover of a scheme `V` with finite group `P` and `N` a
representation of `P` over a commutative ring `R`. weil-conjectures attaches to `N` the étale
sheaf of `R`-modules `c.associatedModuleFunctorOver R N` on `V`, the sheafification of the
presheaf `c.equivariantModulePresheafOver R N` whose sections over an étale `V`-scheme `W` are the
locally constant maps `s : W ×_V c.P → N` with `s (g • x) = g • s x` for `g ∈ P`.

* `equivariantModulePresheafOver_isSheaf`: this presheaf is a sheaf for the small étale topology,
  hence is its own associated sheaf (`associatedModuleFunctorOverObjIso`).
* `inductionSheafIso`: let `c` be a Galois cover of `U` with group `Q`, `H ≤ Q` a subgroup,
  `g : V ⟶ U` a morphism and `c'` a Galois cover of `V` with group `H`, with an isomorphism
  `e : c'.P ≅ c.P` of total spaces compatible with the projections to `U` and with the actions of
  `H`. Then the sheaf on `U` attached to the induced representation `Ind_H^Q N` is the direct
  image along `g` of the sheaf on `V` attached to `N`. This is the identification of an induced
  representation with a direct image used by Raynaud (Raynaud 1965, §4, p. 137), for the
  quotient `V = c.P / H`.

The proof of `inductionSheafIso` replaces `Ind_H^Q N` by the coinduced representation
`Coind_H^Q N` (`Rep.indCoindIso`, `H` has finite index) and identifies, naturally in the étale
`U`-scheme `W`, the equivariant sections over `W` with values in `Coind_H^Q N` with the
`H`-equivariant sections of `c'` over the base change `W ×_U V` with values in `N`
(`coindSectionsEquiv`): a section `s` gives `y ↦ s (φ y) 1`, where
`φ : (W ×_U V) ×_V c'.P ≅ W ×_U c.P` is induced by `e` (`inductionSpaceHom`), and a section `t`
gives `x ↦ (q ↦ t (φ⁻¹ (q • x)))`. The direct image `Etale.lowerStar` of weil-conjectures is
precomposition with the base change functor along `g`, so the resulting isomorphism of
presheaves (`coindPresheafIso`) gives, after sheafification, the isomorphism of sheaves.
-/

universe u

open CategoryTheory Limits Opposite

set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme.GaloisCover

section SectionSpace

variable {V : Scheme.{u}} {P : Type u} [Group P] [Finite P]
  (c : Scheme.GaloisCover (ULift.{u + 1} P) V)

/-- The action of `P` on the total space above an étale `V`-scheme commutes with restriction. -/
theorem sectionAction_comp_sectionRestriction {W W' : V.Etale} (f : W ⟶ W') (g : P) :
    c.sectionAction W g ≫ c.sectionRestriction f =
      c.sectionRestriction f ≫ c.sectionAction W' g := by
  apply pullback.hom_ext <;> simp [sectionAction, sectionRestriction]

/-- The identity of `P` acts trivially on the total space above an étale `V`-scheme. -/
theorem sectionAction_one (W : V.Etale) : c.sectionAction W 1 = 𝟙 _ := by
  apply pullback.hom_ext
  · simp [sectionAction]
  · simp only [sectionAction, pullback.lift_snd, Category.id_comp]
    change pullback.snd W.hom c.π ≫ c.smul 1 = pullback.snd W.hom c.π
    rw [c.one_smul, Category.comp_id]

/-- The action of `P` on the total space above an étale `V`-scheme is a left action. -/
theorem sectionAction_mul (W : V.Etale) (a b : P) :
    c.sectionAction W (a * b) = c.sectionAction W b ≫ c.sectionAction W a := by
  apply pullback.hom_ext
  · simp [sectionAction]
  · simp only [sectionAction, pullback.lift_snd, Category.assoc, pullback.lift_snd_assoc]
    change pullback.snd W.hom c.π ≫ c.smul (⟨a⟩ * ⟨b⟩) = _
    rw [c.mul_smul]

theorem sectionAction_one_apply (W : V.Etale) (x : c.sectionSpace W) :
    c.sectionAction W 1 x = x := by
  rw [sectionAction_one]; rfl

theorem sectionAction_mul_apply (W : V.Etale) (a b : P) (x : c.sectionSpace W) :
    c.sectionAction W (a * b) x = c.sectionAction W a (c.sectionAction W b x) := by
  rw [sectionAction_mul, Scheme.Hom.comp_apply]

end SectionSpace

section Sheaf

variable {V : Scheme.{u}} {P : Type u} [Group P] [Finite P]
  (c : Scheme.GaloisCover (ULift.{u + 1} P) V)

/-- The presheaf `W ↦ C(c.sectionSpace W, M)` of continuous functions on the total space of the
cover above étale `V`-schemes. -/
noncomputable abbrev continuousFunctionPresheaf (M : Type (u + 1)) [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] : V.Etaleᵒᵖ ⥤ Type (u + 1) :=
  (MorphismProperty.Over.pullback @AlgebraicGeometry.Etale ⊤ c.π).op ⋙
    (Scheme.Etale.continuousMapSheaf c.P M).obj ⋙ CategoryTheory.forget AddCommGrpCat.{u + 1}

/-- The presheaf of continuous functions on the total space is a sheaf for the small étale
topology: it is the composite of the base change functor along the projection of the cover,
which is continuous, with the sheaf of continuous functions on the total space. -/
theorem continuousFunctionPresheaf_isSheaf (M : Type (u + 1)) [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] :
    Presieve.IsSheaf V.smallEtaleTopology (c.continuousFunctionPresheaf M) := by
  let : (MorphismProperty.Over.pullback @AlgebraicGeometry.Etale ⊤ c.π).IsContinuous
      V.smallEtaleTopology c.P.smallEtaleTopology :=
    AlgebraicGeometry.Etale.isContinuous_overPullback c.π
  rw [← isSheaf_iff_isSheaf_of_type]
  apply (MorphismProperty.Over.pullback @AlgebraicGeometry.Etale ⊤ c.π).op_comp_isSheaf_of_isSheaf
    V.smallEtaleTopology c.P.smallEtaleTopology
  exact ((sheafCompose c.P.smallEtaleTopology (CategoryTheory.forget AddCommGrpCat.{u + 1})).obj
    (Scheme.Etale.continuousMapSheaf c.P M)).property

variable (R : Type (u + 1)) [CommRing R]

/-- The equivariant continuous functions, as a subfunctor of `continuousFunctionPresheaf`. -/
noncomputable def equivarianceSubfunctorOver (N : Rep.{u + 1} R P) [TopologicalSpace N.V]
    [IsTopologicalAddGroup N.V] : Subfunctor (c.continuousFunctionPresheaf N.V) where
  obj W := {s : C(c.sectionSpace W.unop, N.V) | ∀ (g : P) (x : c.sectionSpace W.unop),
    s (c.sectionAction W.unop g x) = N.ρ g (s x)}
  map {W W'} f := by
    intro s₀ hs
    let s : C(c.sectionSpace W.unop, N.V) := s₀
    intro g x
    change s (c.sectionRestriction f.unop (c.sectionAction W'.unop g x)) =
      N.ρ g (s (c.sectionRestriction f.unop x))
    rw [← Scheme.Hom.comp_apply, sectionAction_comp_sectionRestriction,
      Scheme.Hom.comp_apply]
    exact hs g (c.sectionRestriction f.unop x)

/-- For a discrete topology on `N`, the subpresheaf of equivariant continuous functions is a sheaf:
equivariance can be checked locally for the small étale topology. -/
theorem equivarianceSubfunctorOver_isSheaf (N : Rep.{u + 1} R P) [TopologicalSpace N.V]
    [DiscreteTopology N.V] :
    Presieve.IsSheaf V.smallEtaleTopology (c.equivarianceSubfunctorOver R N).toFunctor := by
  let H := c.continuousFunctionPresheaf N.V
  have hH : Presieve.IsSheaf V.smallEtaleTopology H := c.continuousFunctionPresheaf_isSheaf N.V
  apply (Subfunctor.isSheaf_iff (c.equivarianceSubfunctorOver R N) hH).2
  intro W s₀ hs
  let s : C(c.sectionSpace W.unop, N.V) := s₀
  intro g x
  let a : H.obj W := s.comp ⟨c.sectionAction W.unop g, (c.sectionAction W.unop g).continuous⟩
  let b : H.obj W := ⟨fun y ↦ N.ρ g (s y), (continuous_of_discreteTopology).comp s.continuous⟩
  have hab : a = b := (hH.isSeparated _ hs).ext fun T f hf ↦ by
    apply ContinuousMap.ext
    intro y
    change s (c.sectionAction W.unop g (c.sectionRestriction f y)) =
      N.ρ g (s (c.sectionRestriction f y))
    rw [← Scheme.Hom.comp_apply, ← sectionAction_comp_sectionRestriction, Scheme.Hom.comp_apply]
    exact hf g y
  exact congrArg (fun t : C(c.sectionSpace W.unop, N.V) ↦ t x) hab

/-- The presheaf of equivariant locally constant sections is a sheaf for the small étale
topology. -/
theorem equivariantModulePresheafOver_isSheaf (N : Rep.{u + 1} R P) :
    Presheaf.IsSheaf V.smallEtaleTopology (c.equivariantModulePresheafOver R N) := by
  let : TopologicalSpace N.V := ⊥
  let : DiscreteTopology N.V := ⟨rfl⟩
  let Q := c.equivariantModulePresheafOver R N
  let G : Subfunctor (c.continuousFunctionPresheaf N.V) := c.equivarianceSubfunctorOver R N
  let e : Q ⋙ CategoryTheory.forget (ModuleCat.{u + 1} R) ≅ G.toFunctor :=
    NatIso.ofComponents (fun W ↦ equivEquivIso
      { toFun := fun s ↦ ⟨s.val.toContinuousMap, s.property⟩
        invFun := fun t ↦
          let t₀ : C(c.sectionSpace W.unop, N.V) := t.val
          ⟨⟨t₀, (IsLocallyConstant.iff_continuous _).2 t₀.continuous⟩, t.property⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }) (fun {_ _} _ ↦ rfl)
  let : HasLimitsOfSize.{u, u + 1} (ModuleCat.{u + 1} R) :=
    ModuleCat.hasLimitsOfSize.{u, u + 1, u + 1, u + 1}
  let : ReflectsLimitsOfSize.{u, u + 1} (CategoryTheory.forget (ModuleCat.{u + 1} R)) :=
    reflectsLimits_of_reflectsIsomorphisms
  apply Presheaf.isSheaf_of_isSheaf_comp _ Q (CategoryTheory.forget (ModuleCat.{u + 1} R))
  rw [Presheaf.isSheaf_of_iso_iff e, isSheaf_iff_isSheaf_of_type]
  exact c.equivarianceSubfunctorOver_isSheaf R N

/-- The presheaf of equivariant locally constant sections, as a sheaf. -/
noncomputable def equivariantModuleSheafOver (N : Rep.{u + 1} R P) :
    Sheaf V.smallEtaleTopology (ModuleCat.{u + 1} R) :=
  ⟨c.equivariantModulePresheafOver R N, c.equivariantModulePresheafOver_isSheaf R N⟩

/-- The sheaf attached to a representation is its presheaf of equivariant locally constant
sections. -/
noncomputable def associatedModuleFunctorOverObjIso (N : Rep.{u + 1} R P) :
    c.equivariantModuleSheafOver R N ≅ (c.associatedModuleFunctorOver R).obj N :=
  sheafificationIso (c.equivariantModuleSheafOver R N)

end Sheaf

section Induction

variable {U : Scheme.{u}} {Q : Type u} [Group Q] [Finite Q]
  (c : Scheme.GaloisCover (ULift.{u + 1} Q) U) {H : Subgroup Q}
  {V : Scheme.{u}} (g : V ⟶ U) (c' : Scheme.GaloisCover (ULift.{u + 1} H) V)
  (e : c'.P ≅ c.P) (he : e.hom ≫ c.π = c'.π ≫ g)
  (hsmul : ∀ h : H, c'.smul ⟨h⟩ ≫ e.hom = e.hom ≫ c.smul ⟨h.val⟩)

/-- The base change to `V` of an étale `U`-scheme. -/
noncomputable abbrev baseChange (W : U.Etale) : V.Etale :=
  (MorphismProperty.Over.pullback @AlgebraicGeometry.Etale ⊤ g).obj W

include he in
/-- The total space of `c'` above `W ×_U V` maps to the total space of `c` above `W`. -/
noncomputable def inductionSpaceHom (W : U.Etale) :
    c'.sectionSpace (baseChange g W) ⟶ c.sectionSpace W :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst W.hom g) (pullback.snd _ _ ≫ e.hom) (by
    change pullback.fst (pullback.snd W.hom g) c'.π ≫ pullback.fst W.hom g ≫ W.hom =
      (pullback.snd (pullback.snd W.hom g) c'.π ≫ e.hom) ≫ c.π
    rw [pullback.condition (f := W.hom), ← Category.assoc,
      pullback.condition (f := pullback.snd W.hom g) (g := c'.π), Category.assoc, ← he]
    simp only [Category.assoc])

include he in
/-- The inverse of `inductionSpaceHom`. -/
noncomputable def inductionSpaceInv (W : U.Etale) :
    c.sectionSpace W ⟶ c'.sectionSpace (baseChange g W) :=
  pullback.lift (f := (baseChange g W).hom) (g := c'.π)
    (pullback.lift (pullback.fst W.hom c.π) (pullback.snd W.hom c.π ≫ e.inv ≫ c'.π) (by
      rw [Category.assoc, Category.assoc, ← he, Iso.inv_hom_id_assoc, pullback.condition]))
    (pullback.snd W.hom c.π ≫ e.inv) (by
      change _ ≫ pullback.snd W.hom g = _
      simp)

/-- `inductionSpaceInv` is a left inverse of `inductionSpaceHom`. -/
theorem inductionSpaceHom_inv (W : U.Etale) :
    inductionSpaceHom c g c' e he W ≫ inductionSpaceInv c g c' e he W = 𝟙 _ := by
  apply pullback.hom_ext
  · refine pullback.hom_ext (f := W.hom) (g := g) ?_ ?_
    · simp [inductionSpaceHom, inductionSpaceInv]
    · simp only [inductionSpaceHom, inductionSpaceInv, Category.assoc, pullback.lift_fst_assoc,
        pullback.lift_snd, pullback.lift_snd_assoc, Iso.hom_inv_id_assoc, Category.id_comp]
      exact (pullback.condition (f := (baseChange g W).hom) (g := c'.π)).symm
  · simp [inductionSpaceHom, inductionSpaceInv]

/-- `inductionSpaceInv` is a right inverse of `inductionSpaceHom`. -/
theorem inductionSpaceInv_hom (W : U.Etale) :
    inductionSpaceInv c g c' e he W ≫ inductionSpaceHom c g c' e he W = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [inductionSpaceHom, inductionSpaceInv]

theorem inductionSpaceInv_hom_apply (W : U.Etale) (x : c.sectionSpace W) :
    inductionSpaceHom c g c' e he W (inductionSpaceInv c g c' e he W x) = x := by
  rw [← Scheme.Hom.comp_apply, inductionSpaceInv_hom]; rfl

theorem inductionSpaceHom_inv_apply (W : U.Etale) (x : c'.sectionSpace (baseChange g W)) :
    inductionSpaceInv c g c' e he W (inductionSpaceHom c g c' e he W x) = x := by
  rw [← Scheme.Hom.comp_apply, inductionSpaceHom_inv]; rfl

include hsmul in
/-- `inductionSpaceHom` is equivariant for the actions of `H`. -/
theorem sectionAction_comp_inductionSpaceHom (W : U.Etale) (h : H) :
    c'.sectionAction (baseChange g W) h ≫ inductionSpaceHom c g c' e he W =
      inductionSpaceHom c g c' e he W ≫ c.sectionAction W h.val := by
  apply pullback.hom_ext
  · simp [inductionSpaceHom, sectionAction]
  · simp only [inductionSpaceHom, sectionAction, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc]
    rw [← Category.assoc, ← Category.assoc, Category.assoc (pullback.snd _ _), hsmul]
    simp only [Category.assoc]

include hsmul in
theorem inductionSpaceHom_sectionAction_apply (W : U.Etale) (h : H)
    (x : c'.sectionSpace (baseChange g W)) :
    inductionSpaceHom c g c' e he W (c'.sectionAction (baseChange g W) h x) =
      c.sectionAction W h.val (inductionSpaceHom c g c' e he W x) := by
  rw [← Scheme.Hom.comp_apply, sectionAction_comp_inductionSpaceHom c g c' e he hsmul,
    Scheme.Hom.comp_apply]

include hsmul in
theorem inductionSpaceInv_sectionAction_apply (W : U.Etale) (h : H) (x : c.sectionSpace W) :
    inductionSpaceInv c g c' e he W (c.sectionAction W h.val x) =
      c'.sectionAction (baseChange g W) h (inductionSpaceInv c g c' e he W x) := by
  have hinj : Function.Injective (inductionSpaceHom c g c' e he W) :=
    Function.LeftInverse.injective (inductionSpaceHom_inv_apply c g c' e he W)
  apply hinj
  rw [inductionSpaceInv_hom_apply, inductionSpaceHom_sectionAction_apply c g c' e he hsmul,
    inductionSpaceInv_hom_apply]

/-- `inductionSpaceHom` is natural in the étale `U`-scheme. -/
theorem sectionRestriction_comp_inductionSpaceHom {W₁ W₂ : U.Etale} (f : W₁ ⟶ W₂) :
    c'.sectionRestriction ((MorphismProperty.Over.pullback @AlgebraicGeometry.Etale ⊤ g).map f) ≫
        inductionSpaceHom c g c' e he W₂ =
      inductionSpaceHom c g c' e he W₁ ≫ c.sectionRestriction f := by
  apply pullback.hom_ext
  · simp [inductionSpaceHom, sectionRestriction]
  · simp [inductionSpaceHom, sectionRestriction]

theorem inductionSpaceHom_sectionRestriction_apply {W₁ W₂ : U.Etale} (f : W₁ ⟶ W₂)
    (x : c'.sectionSpace (baseChange g W₁)) :
    inductionSpaceHom c g c' e he W₂
        (c'.sectionRestriction
          ((MorphismProperty.Over.pullback @AlgebraicGeometry.Etale ⊤ g).map f) x) =
      c.sectionRestriction f (inductionSpaceHom c g c' e he W₁ x) := by
  rw [← Scheme.Hom.comp_apply, sectionRestriction_comp_inductionSpaceHom, Scheme.Hom.comp_apply]

variable (R : Type (u + 1)) [CommRing R] (N : Rep.{u + 1} R H)

include hsmul in
/-- An equivariant section with values in `Coind_H^Q N` gives an `H`-equivariant section of the
cover `c'` with values in `N`: evaluate at `1` after transport to the total space of `c`. -/
noncomputable def coindSectionsToSections (W : U.Etale) :
    c.equivariantSectionsOver R (Rep.coind H.subtype N) W →ₗ[R]
      c'.equivariantSectionsOver R N (baseChange g W) where
  toFun s := ⟨LocallyConstant.comap ⟨inductionSpaceHom c g c' e he W,
      (inductionSpaceHom c g c' e he W).continuous⟩
      (LocallyConstant.map (fun f ↦ f.1 1) s.val), by
    intro h x
    change (s.val (inductionSpaceHom c g c' e he W (c'.sectionAction _ h x))).1 1 =
      N.ρ h ((s.val (inductionSpaceHom c g c' e he W x)).1 1)
    rw [inductionSpaceHom_sectionAction_apply c g c' e he hsmul, s.property]
    have hmem := (s.val (inductionSpaceHom c g c' e he W x)).2 h 1
    change (s.val (inductionSpaceHom c g c' e he W x)).1 (1 * h.val) = _
    rw [one_mul, ← hmem, mul_one]
    rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hsmul in
/-- An `H`-equivariant section of the cover `c'` with values in `N` gives an equivariant section
with values in `Coind_H^Q N`: its value at `x` is `q ↦ t (q • x)`, after transport to the total
space of `c'`. -/
noncomputable def sectionsToCoindSections (W : U.Etale) :
    c'.equivariantSectionsOver R N (baseChange g W) →ₗ[R]
      c.equivariantSectionsOver R (Rep.coind H.subtype N) W where
  toFun t := ⟨⟨fun x ↦ ⟨fun q ↦ t.val (inductionSpaceInv c g c' e he W (c.sectionAction W q x)),
      by
        intro h q
        change t.val (inductionSpaceInv c g c' e he W (c.sectionAction W (h.val * q) x)) =
          N.ρ h (t.val (inductionSpaceInv c g c' e he W (c.sectionAction W q x)))
        rw [sectionAction_mul_apply, inductionSpaceInv_sectionAction_apply c g c' e he hsmul,
          t.property]⟩, by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      have hq : ∀ q : Q, ∀ᶠ y in nhds x,
          t.val (inductionSpaceInv c g c' e he W (c.sectionAction W q y)) =
            t.val (inductionSpaceInv c g c' e he W (c.sectionAction W q x)) := fun q ↦
        (t.val.isLocallyConstant.comp_continuous
          ((inductionSpaceInv c g c' e he W).continuous.comp
            (c.sectionAction W q).continuous)).eventually_eq x
      filter_upwards [Filter.eventually_all.2 hq] with y hy
      exact Subtype.ext (funext hy)⟩, by
    intro q' x
    apply Subtype.ext
    funext q
    change t.val (inductionSpaceInv c g c' e he W (c.sectionAction W q (c.sectionAction W q' x))) =
      t.val (inductionSpaceInv c g c' e he W (c.sectionAction W (q * q') x))
    rw [sectionAction_mul_apply]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Equivariant sections over `W` with values in `Coind_H^Q N` are `H`-equivariant sections of
`c'` over the base change of `W` to `V`, with values in `N`. -/
noncomputable def coindSectionsEquiv (W : U.Etale) :
    c.equivariantSectionsOver R (Rep.coind H.subtype N) W ≃ₗ[R]
      c'.equivariantSectionsOver R N (baseChange g W) :=
  { coindSectionsToSections c g c' e he hsmul R N W with
    invFun := sectionsToCoindSections c g c' e he hsmul R N W
    left_inv := fun s ↦ by
      ext x q
      change (s.val (inductionSpaceHom c g c' e he W
        (inductionSpaceInv c g c' e he W (c.sectionAction W q x)))).1 1 = (s.val x).1 q
      rw [inductionSpaceInv_hom_apply, s.property]
      change (s.val x).1 (1 * q) = _
      rw [one_mul]
    right_inv := fun t ↦ by
      apply Subtype.ext
      ext y
      change t.val (inductionSpaceInv c g c' e he W
        (c.sectionAction W 1 (inductionSpaceHom c g c' e he W y))) = t.val y
      rw [sectionAction_one_apply, inductionSpaceHom_inv_apply] }

/-- The presheaf of equivariant sections with values in `Coind_H^Q N` is the direct image of the
presheaf of `H`-equivariant sections of `c'` with values in `N`. -/
noncomputable def coindPresheafIso :
    c.equivariantModulePresheafOver R (Rep.coind H.subtype N) ≅
      (MorphismProperty.Over.pullback @AlgebraicGeometry.Etale ⊤ g).op ⋙
        c'.equivariantModulePresheafOver R N :=
  NatIso.ofComponents (fun W ↦ (coindSectionsEquiv c g c' e he hsmul R N W.unop).toModuleIso)
    (fun {W₁ W₂} f ↦ by
      refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)
      apply Subtype.ext
      ext y
      change (s.val (c.sectionRestriction f.unop (inductionSpaceHom c g c' e he W₂.unop y))).1 1 =
        (s.val (inductionSpaceHom c g c' e he W₁.unop (c'.sectionRestriction
          ((MorphismProperty.Over.pullback @AlgebraicGeometry.Etale ⊤ g).map f.unop) y))).1 1
      rw [inductionSpaceHom_sectionRestriction_apply])

open scoped Classical in
/-- **Induction and direct image.** The sheaf attached to `Ind_H^Q N` on `U` is the direct image
along `g` of the sheaf attached to `N` by the cover `c'`. -/
noncomputable def inductionSheafIso :
    (c.associatedModuleFunctorOver R).obj ((Rep.indFunctor R H.subtype).obj N) ≅
      (AlgebraicGeometry.Etale.lowerStar (ModuleCat.{u + 1} R) g).obj
        ((c'.associatedModuleFunctorOver R).obj N) :=
  (c.associatedModuleFunctorOver R).mapIso (Rep.indCoindIso.{u + 1, u + 1, u} N) ≪≫
    (presheafToSheaf U.smallEtaleTopology (ModuleCat.{u + 1} R)).mapIso
      (coindPresheafIso c g c' e he hsmul R N) ≪≫
    (sheafificationIso ((AlgebraicGeometry.Etale.lowerStar (ModuleCat.{u + 1} R) g).obj
      (c'.equivariantModuleSheafOver R N))).symm ≪≫
    (AlgebraicGeometry.Etale.lowerStar (ModuleCat.{u + 1} R) g).mapIso
      (c'.associatedModuleFunctorOverObjIso R N)

end Induction

end AlgebraicGeometry.Scheme.GaloisCover
