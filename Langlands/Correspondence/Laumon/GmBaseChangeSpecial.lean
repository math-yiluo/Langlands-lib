import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CanonicalExtensionReduction
import Langlands.Correspondence.Laumon.EndFieldBaseChange
import Langlands.Correspondence.Laumon.SpecialCoverMonodromy
import Langlands.GroupTheory.UniqueSylow
import Langlands.Sheaf.LisseMonodromyFieldChange

/-!
# Speciality and finite extension of the ground field

`gmBaseChangeSpecial` proves `GmBaseChangeSpecialStatement`: for an extension `k₁` of a field `k`
and an end `e`, the pullback along `gmBaseChange k k₁ : 𝔾_{m,k₁} ⟶ 𝔾_{m,k}` of a lisse sheaf on
which the special cover kernel relative to `e` acts trivially is a lisse sheaf on which the special
cover kernel over `k₁` relative to `e` acts trivially. The cover-level input is
`specialCover_pullback_gmBaseChange` (Katz 1986, Lemma 1.3.2, (1) ⇒ (3), pp. 74–75): the base
change of a special cover is special.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Scheme.FiniteEtale

namespace Langlands.GroupTheory

/-- Let groups `A`, `A'` act on `X`, `X'`, with subgroups `N ≤ A`, `N' ≤ A'`, a bijection
`e : X' ≃ X` and a map `ψ : A' → A` sending `N'` into `N` such that `e` is equivariant along
`ψ` for the elements of `N'`. If the image of `N` in the permutations of `X` has a unique Sylow
`p`-subgroup, so does the image of `N'` in the permutations of `X'`: conjugation by `e` embeds
the latter into the former. -/
theorem subsingleton_sylow_map_toPermHom_of_equivariant {p : ℕ} {A A' X X' : Type*} [Group A]
    [Group A'] [MulAction A X] [MulAction A' X'] (N : Subgroup A) (N' : Subgroup A') (ψ : A' → A)
    (e : X' ≃ X) (hψ : ∀ a ∈ N', ψ a ∈ N) (he : ∀ a ∈ N', ∀ x, e (a • x) = ψ a • e x)
    (h : Subsingleton (Sylow p (N.map (MulAction.toPermHom A X)))) :
    Subsingleton (Sylow p (N'.map (MulAction.toPermHom A' X'))) := by
  have hmem : ∀ x : N'.map (MulAction.toPermHom A' X'),
      e.permCongrHom x.1 ∈ N.map (MulAction.toPermHom A X) := by
    rintro ⟨_, a, ha, rfl⟩
    refine ⟨ψ a, hψ a ha, ?_⟩
    ext y
    change ψ a • y = e (a • e.symm y)
    rw [he a ha, Equiv.apply_symm_apply]
  exact subsingleton_sylow_of_injective
    ((e.permCongrHom.toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ hmem)
    (fun x y hxy => Subtype.ext (e.permCongrHom.injective (congrArg Subtype.val hxy)))

end Langlands.GroupTheory

namespace AlgebraicGeometry.Scheme.FiniteEtale

section

variable {X Y Z W : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The bijection of fibres underlying a path. -/
def pathEquiv {Ω' : Type u} [Field Ω'] [IsSepClosed Ω'] {y : Spec (.of Ω) ⟶ Y}
    {z : Spec (.of Ω') ⟶ Y} (γ : fiber y ≅ fiber z) (E : Y.FiniteEtale) :
    (fiber y).obj E ≃ (fiber z).obj E where
  toFun := γ.hom.app E
  invFun := γ.inv.app E
  left_inv x := congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _))
    (γ.hom_inv_id_app E)) x
  right_inv x := congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _))
    (γ.inv_hom_id_app E)) x

/-- If `f ≫ g = f' ≫ g'` and an automorphism `σ` of the fibre functor at `y` has trivial image
under `f'`, then its image under `f` has trivial image under `g`. -/
theorem pullbackPathHom_pullbackPathHom_eq_one (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X ⟶ W)
    (g' : W ⟶ Z) (h : f ≫ g = f' ≫ g') (y : Spec (.of Ω) ⟶ X) (σ : Aut (fiber y))
    (hσ : pullbackPathHom f' y σ = 1) :
    pullbackPathHom g (y ≫ f) (pullbackPathHom f y σ) = 1 := by
  have h₀ : pullbackPathIso f' σ.asIso = Iso.refl _ := congrArg Aut.asIso hσ
  have h₁ : pullbackPathIso (f' ≫ g') σ.asIso = Iso.refl _ := by
    rw [pullbackPathIso_comp, h₀, pullbackPathIso_refl]
    ext P x
    simp
  have h₂ : pullbackPathIso (f ≫ g) σ.asIso = Iso.refl _ := by
    rw [pullbackPathIso_congr h, h₁]
    ext P x
    simp
  have h₃ := pullbackPathIso_comp f g σ.asIso
  rw [h₂] at h₃
  refine Aut.ext ?_
  change pullbackPathIso g (pullbackPathIso f σ.asIso) = Iso.refl _
  have h₄ : pullbackPathIso g (pullbackPathIso f σ.asIso) =
      (eqToIso (by rw [Category.assoc]) : fiber ((y ≫ f) ≫ g) ≅ fiber (y ≫ f ≫ g)) ≪≫
        Iso.refl _ ≪≫ eqToIso (by rw [Category.assoc]) := by
    rw [h₃]
    ext P x
    simp
  rw [h₄]
  ext P x
  simp

end

end AlgebraicGeometry.Scheme.FiniteEtale

namespace Langlands.Henniart.Laumon

open Langlands.Henniart.LocalNumerical

section Kernel

variable {Y : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']

/-- Conjugation by a path `γ` from `t'` to `t`, between geometric points with values in possibly
different fields, carries the cover kernel at `t'` into the cover kernel at `t`. -/
theorem autMulEquivOfIso_mem_coverKernel_of_fields {t : Spec (.of Ω) ⟶ Y}
    {t' : Spec (.of Ω') ⟶ Y} (γ : fiber t' ≅ fiber t) {P : ObjectProperty Y.FiniteEtale}
    {g : Aut (fiber t')} (hg : g ∈ coverKernel t' P) :
    Aut.autMulEquivOfIso γ g ∈ coverKernel t P := by
  intro E hE x
  have h : g.asIso.hom.app E (γ.inv.app E x) = γ.inv.app E x := hg E hE (γ.inv.app E x)
  rw [PreGaloisCategory.mulAction_def]
  change γ.hom.app E (g.asIso.hom.app E (γ.inv.app E x)) = x
  rw [h]
  exact congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _)) (γ.inv_hom_id_app E)) x

end Kernel

section Geometric

variable (k : Type u) [Field k] {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω']
  [IsSepClosed Ω']

/-- Conjugation by a path between geometric points of `𝔾_m`, with values in possibly different
fields, preserves the geometric fundamental group. -/
theorem autMulEquivOfIso_mem_gmGeometricSubgroup {t : Spec (.of Ω) ⟶ gmOpen k}
    {t' : Spec (.of Ω') ⟶ gmOpen k} (γ : fiber t' ≅ fiber t) {g : Aut (fiber t')}
    (hg : g ∈ gmGeometricSubgroup k t') :
    Aut.autMulEquivOfIso γ g ∈ gmGeometricSubgroup k t := by
  have h₀ : pullbackPathIso (gmStructure k) g.asIso = Iso.refl _ :=
    congrArg Aut.asIso (MonoidHom.mem_ker.mp hg)
  refine MonoidHom.mem_ker.mpr (Aut.ext ?_)
  change pullbackPathIso' (gmStructure k) (γ.symm ≪≫ g.asIso ≪≫ γ) = Iso.refl _
  rw [pullbackPathIso'_trans, pullbackPathIso'_trans, pullbackPathIso'_symm, pullbackPathIso'_eq,
    h₀]
  ext P x
  simp

/-- The uniqueness of the Sylow `p`-subgroup of the geometric monodromy group of a cover of `𝔾_m`
does not depend on the geometric point. -/
theorem subsingleton_sylow_gmGeometricMonodromyGroup_of_path (p : ℕ) {t : Spec (.of Ω) ⟶ gmOpen k}
    {t' : Spec (.of Ω') ⟶ gmOpen k} (γ : fiber t' ≅ fiber t)
    (E : (gmOpen k : Scheme.{u}).FiniteEtale)
    (h : Subsingleton (Sylow p (gmGeometricMonodromyGroup k t E))) :
    Subsingleton (Sylow p (gmGeometricMonodromyGroup k t' E)) :=
  Langlands.GroupTheory.subsingleton_sylow_map_toPermHom_of_equivariant
    (gmGeometricSubgroup k t) (gmGeometricSubgroup k t') (Aut.autMulEquivOfIso γ)
    (pathEquiv γ E) (fun _ hg => autMulEquivOfIso_mem_gmGeometricSubgroup k γ hg)
    (fun g _ x => by
      rw [PreGaloisCategory.mulAction_def, PreGaloisCategory.mulAction_def]
      change γ.hom.app E (g.asIso.hom.app E x) =
        γ.hom.app E (g.asIso.hom.app E (γ.inv.app E (γ.hom.app E x)))
      exact congrArg (fun y => γ.hom.app E (g.asIso.hom.app E y))
        (congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _))
          (γ.hom_inv_id_app E)) x).symm) h

end Geometric

section BaseChange

variable (k k₁ : Type u) [Field k] [Field k₁] [Algebra k k₁]

/-- The map of fundamental groups induced by `gmBaseChange k k₁` sends the geometric fundamental
group of `𝔾_m` over `k₁` into that of `𝔾_m` over `k`. -/
theorem pullbackPathHom_gmBaseChange_mem_gmGeometricSubgroup {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ gmOpen k₁) {g : Aut (fiber s)}
    (hg : g ∈ gmGeometricSubgroup k₁ s) :
    pullbackPathHom (gmBaseChange k k₁) s g ∈ gmGeometricSubgroup k (s ≫ gmBaseChange k k₁) :=
  MonoidHom.mem_ker.mpr (pullbackPathHom_pullbackPathHom_eq_one (gmBaseChange k k₁)
    (gmStructure k) (gmStructure k₁) _ (gmBaseChange_comp_gmStructure k k₁) s g
    (MonoidHom.mem_ker.mp hg))

/-- **Special covers and extension of the ground field.** The base change to `𝔾_m` over `k₁` of
a cover of `𝔾_m` over `k` special relative to `e` is special relative to `e`. -/
theorem specialCover_pullback_gmBaseChange (e : FourierEnd)
    (E : (gmOpen k : Scheme.{u}).FiniteEtale) (hE : specialCover k e E) :
    specialCover k₁ e ((pullback (gmBaseChange k k₁)).obj E) := by
  refine ⟨isTameCoverAt_pullback_gmBaseChange k k₁ e.opposite E hE.1, ?_⟩
  rw [← Algebra.ringChar_eq k k₁]
  have γ : fiber (gmEndPoint k₁ e ≫ gmBaseChange k k₁) ≅ fiber (gmEndPoint k e) :=
    (gmEndPoint_comp_gmBaseChange k k₁ e) ▸
      (Scheme.UniversalCover.precompPath
        (Spec.map (CommRingCat.ofHom (endAlgClosureMap k k₁))) (gmEndPoint k e)).symm
  exact Langlands.GroupTheory.subsingleton_sylow_map_toPermHom_of_equivariant
    (gmGeometricSubgroup k (gmEndPoint k₁ e ≫ gmBaseChange k k₁))
    (gmGeometricSubgroup k₁ (gmEndPoint k₁ e))
    (pullbackPathHom (gmBaseChange k k₁) (gmEndPoint k₁ e))
    { toFun := (pullbackFiberIso (gmBaseChange k k₁) (gmEndPoint k₁ e)).hom.app E
      invFun := (pullbackFiberIso (gmBaseChange k k₁) (gmEndPoint k₁ e)).inv.app E
      left_inv := fun x => congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _))
        ((pullbackFiberIso (gmBaseChange k k₁) (gmEndPoint k₁ e)).hom_inv_id_app E)) x
      right_inv := fun x => congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _))
        ((pullbackFiberIso (gmBaseChange k k₁) (gmEndPoint k₁ e)).inv_hom_id_app E)) x }
    (fun _ hg => pullbackPathHom_gmBaseChange_mem_gmGeometricSubgroup k k₁ _ hg)
    (fun g _ x => pullbackFiberIso_hom_app_smul (gmBaseChange k k₁) (gmEndPoint k₁ e) g E x)
    (subsingleton_sylow_gmGeometricMonodromyGroup_of_path k _ γ E hE.2)

/-- The map of fundamental groups induced by `gmBaseChange k k₁` sends the special cover kernel
over `k₁` into the special cover kernel over `k`. -/
theorem pullbackPathHom_gmBaseChange_mem_coverKernel (e : FourierEnd)
    {g : Aut (fiber (gmEndPoint k₁ e))}
    (hg : g ∈ coverKernel (gmEndPoint k₁ e) (specialCover k₁ e)) :
    pullbackPathHom (gmBaseChange k k₁) (gmEndPoint k₁ e) g ∈
      coverKernel (gmEndPoint k₁ e ≫ gmBaseChange k k₁) (specialCover k e) := by
  intro E hE x
  have hx : (pullbackFiberIso (gmBaseChange k k₁) (gmEndPoint k₁ e)).hom.app E
      ((pullbackFiberIso (gmBaseChange k k₁) (gmEndPoint k₁ e)).inv.app E x) = x :=
    congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _))
      ((pullbackFiberIso (gmBaseChange k k₁) (gmEndPoint k₁ e)).inv_hom_id_app E)) x
  have h := pullbackFiberIso_hom_app_smul (gmBaseChange k k₁) (gmEndPoint k₁ e) g E
    ((pullbackFiberIso (gmBaseChange k k₁) (gmEndPoint k₁ e)).inv.app E x)
  rw [hg _ (specialCover_pullback_gmBaseChange k k₁ e E hE), hx] at h
  exact h.symm

end BaseChange

section FieldChange

variable {ℓ : ℕ} [Fact ℓ.Prime] {Y : Scheme.{u}} [IsLocallyNoetherian Y] [CompactSpace Y]
  [IsRegular Y] [ConnectedSpace Y] {Ω Ω₁ : Type u} [Field Ω] [Field Ω₁]

/-- If the cover kernel at `t : Spec Ω̄ ⟶ Y` of a property of covers acts trivially on the stalk
at `t` of a lisse sheaf through the monodromy for `Ω̄`-points, then the cover kernel at
`s = a ≫ t`, for `a : Spec Ω̄₁ ⟶ Spec Ω̄`, acts trivially on the stalk at `s` through the monodromy
for `Ω̄₁`-points. -/
theorem rep_eq_self_of_mem_coverKernel_of_fieldChange
    (a : Spec (.of (AlgebraicClosure Ω₁)) ⟶ Spec (.of (AlgebraicClosure Ω)))
    (t : Spec (.of (AlgebraicClosure Ω)) ⟶ Y) (s : Spec (.of (AlgebraicClosure Ω₁)) ⟶ Y)
    (hs : s = a ≫ t) (P : ObjectProperty Y.FiniteEtale) (F : ProEtale.LisseSheaf ℓ Y)
    (hF : ∀ g ∈ coverKernel t P, ∀ v, (ProEtale.universalLisseMonodromy ℓ Y Ω).rep t F g v = v)
    (h : Aut (fiber s)) (hh : h ∈ coverKernel s P)
    (w : ProEtale.LisseMonodromy.StalkSpace s F) :
    (ProEtale.universalLisseMonodromy ℓ Y Ω₁).rep s F h w = w := by
  subst hs
  exact ProEtale.rep_eq_self_of_fieldChange a t F h
    (fun v => hF _ (autMulEquivOfIso_mem_coverKernel_of_fields
      (Scheme.UniversalCover.precompPath a t).symm hh) v) w

end FieldChange

/-- **Speciality and finite extension of the ground field.** The pullback along
`gmBaseChange k k₁` of a lisse sheaf on `𝔾_m` over `k` on which the special cover kernel relative
to `e` acts trivially is a lisse sheaf on which the special cover kernel over `k₁` relative to `e`
acts trivially. The monodromy of the pullback at `gmEndPoint k₁ e` is the monodromy of the sheaf
at `gmEndPoint k₁ e ≫ gmBaseChange k k₁` along the induced map of fundamental groups; that map
sends the special cover kernel over `k₁` into the special cover kernel over `k`, and the latter
acts trivially at this point by the comparison of the monodromies for the two fields of geometric
points. -/
theorem gmBaseChangeSpecial : GmBaseChangeSpecialStatement.{u} := by
  intro k k₁ _ _ _ _ _ ℓ _ e F hF g hg v
  obtain ⟨w, rfl⟩ := (ProEtale.LisseMonodromy.upperStarStalkLinearEquiv (gmBaseChange k k₁)
    (gmEndPoint k₁ e) F).surjective v
  have h₁ := (ProEtale.isCompatible_universalLisseMonodromy ℓ (endGenericClosure k₁)
    (gmBaseChange k k₁)).rep_apply g F w
  have h₂ := rep_eq_self_of_mem_coverKernel_of_fieldChange
    (Spec.map (CommRingCat.ofHom (endAlgClosureMap k k₁))) (gmEndPoint k e)
    (gmEndPoint k₁ e ≫ gmBaseChange k k₁) (gmEndPoint_comp_gmBaseChange k k₁ e)
    (specialCover k e) F hF _ (pullbackPathHom_gmBaseChange_mem_coverKernel k k₁ e hg) w
  exact h₁.symm.trans (congrArg _ h₂)

end Langlands.Henniart.Laumon
