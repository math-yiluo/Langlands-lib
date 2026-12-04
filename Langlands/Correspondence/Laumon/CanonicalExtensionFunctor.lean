import Langlands.Correspondence.Laumon.CanonicalExtensionProperties
import Langlands.Correspondence.Laumon.KatzGabberRetractionProof
import Langlands.Correspondence.Laumon.FourierEndFunctors

/-!
# The canonical extension as a functor

For a continuous homomorphism `r : π₁(𝔾_m, gmEndPoint k e) → Gal(Ω/K)` that retracts the local
monodromy map at the end `e`, the canonical extensions along `r` of the monodromy
representations of lisse sheaves on the punctured end trait form a functor
`canonicalExtensionFunctor` to lisse sheaves on `𝔾_m`. Its composite with the restriction
`gmEndRestriction` to the punctured end trait is naturally isomorphic to the identity
(`canonicalExtensionRestrictionIso`), and if `r` is trivial on the covers tame at the opposite
end, its values are tame there. For a finite field the Katz–Gabber retraction gives such a
functor at every end (`exists_canonicalExtensionFunctor`). This is the functoriality of the
canonical extension used in Laumon (1987), (2.5.6), printed p. 169.
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

open Langlands.Henniart.LocalNumerical

section Restriction

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime] (e : FourierEnd)

/-- The identification `gmEndStalkEquiv` of the stalk at `gmEndPoint k e` with the stalk of the
restriction to the punctured end trait is natural. -/
theorem gmEndStalkEquiv_gmStalkMap {F F' : ProEtale.LisseSheaf ℓ (gmOpen k)} (φ : F ⟶ F')
    (v : ProEtale.LisseMonodromy.StalkSpace (gmEndPoint k e) F) :
    gmEndStalkEquiv k ℓ e F' (gmStalkMap k ℓ e φ v) =
      lisseStalkMap ℓ (endField k) (endGenericClosure k) (gmEndRestrictionMap k ℓ e φ)
        (gmEndStalkEquiv k ℓ e F v) := by
  have h := congrArg (fun ψ => ((WeilCoefficients.toModuleCat ℓ).map ψ).hom v)
    (ProEtale.upperStarStalkIso_hom_naturality ℓ (puncturedEndToGm k e)
      (fieldGeometricPoint (endField k) (endGenericClosure k)) φ.hom.hom)
  exact h

end Restriction

section Functor

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The monodromy representation of a lisse sheaf on the punctured end trait is continuous. -/
theorem isLadicContinuous_endMonodromy (V : ProEtale.LisseSheaf ℓ (Spec (.of (endField k)))) :
    IsLadicContinuous ℓ (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) V) :=
  isLadicContinuous_fieldMonodromyRepresentation ℓ
    (fieldGaloisToAut_isHomeomorph (endField k) (endGenericClosure k)).continuous V

/-- The intertwiner of monodromy representations induced by a morphism of lisse sheaves on the
punctured end trait. -/
def endMonodromyMap {V W : ProEtale.LisseSheaf ℓ (Spec (.of (endField k)))} (g : V ⟶ W) :
    (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) V).representation.IntertwiningMap
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) W).representation :=
  FiniteRepresentation.homEquiv _ _ ((fieldMonodromyFunctor ℓ (endField k) (endGenericClosure k)).map g)

theorem endMonodromyMap_apply {V W : ProEtale.LisseSheaf ℓ (Spec (.of (endField k)))} (g : V ⟶ W)
    (v : ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint (endField k) (endGenericClosure k)) V) :
    endMonodromyMap k ℓ g v = lisseStalkMap ℓ (endField k) (endGenericClosure k) g v :=
  rfl

theorem lisseStalkMap_endField_id (V : ProEtale.LisseSheaf ℓ (Spec (.of (endField k))))
    (v : ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint (endField k) (endGenericClosure k)) V) :
    lisseStalkMap ℓ (endField k) (endGenericClosure k) (𝟙 V) v = v := by
  change ((WeilCoefficients.toModuleCat ℓ).map
    ((ProEtale.lisseStalk ℓ (fieldGeometricPoint (endField k) (endGenericClosure k))).map
      (𝟙 V))).hom v = v
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

theorem lisseStalkMap_endField_comp {U V W : ProEtale.LisseSheaf ℓ (Spec (.of (endField k)))}
    (g : U ⟶ V) (h : V ⟶ W)
    (v : ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint (endField k) (endGenericClosure k)) U) :
    lisseStalkMap ℓ (endField k) (endGenericClosure k) (g ≫ h) v =
      lisseStalkMap ℓ (endField k) (endGenericClosure k) h
        (lisseStalkMap ℓ (endField k) (endGenericClosure k) g v) := by
  change ((WeilCoefficients.toModuleCat ℓ).map
    ((ProEtale.lisseStalk ℓ (fieldGeometricPoint (endField k) (endGenericClosure k))).map
      (g ≫ h))).hom v = _
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  rfl

theorem endMonodromyMap_id (V : ProEtale.LisseSheaf ℓ (Spec (.of (endField k)))) :
    endMonodromyMap k ℓ (𝟙 V) = Representation.IntertwiningMap.id _ :=
  Representation.IntertwiningMap.ext (LinearMap.ext fun v => lisseStalkMap_endField_id k ℓ V v)

theorem endMonodromyMap_comp {U V W : ProEtale.LisseSheaf ℓ (Spec (.of (endField k)))}
    (g : U ⟶ V) (h : V ⟶ W) :
    endMonodromyMap k ℓ (g ≫ h) = (endMonodromyMap k ℓ h).comp (endMonodromyMap k ℓ g) :=
  Representation.IntertwiningMap.ext (LinearMap.ext fun v => lisseStalkMap_endField_comp k ℓ g h v)

variable (e : FourierEnd)
  (r : Aut (Scheme.FiniteEtale.fiber (gmEndPoint k e)) →* Gal(endGenericClosure k/endField k))
  (hr : Continuous r)

theorem gmStalkMap_id (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    (v : ProEtale.LisseMonodromy.StalkSpace (gmEndPoint k e) F) :
    gmStalkMap k ℓ e (𝟙 F) v = v := by
  simp only [gmStalkMap, CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply]

theorem gmStalkMap_comp {F F' F'' : ProEtale.LisseSheaf ℓ (gmOpen k)} (φ : F ⟶ F') (ψ : F' ⟶ F'')
    (v : ProEtale.LisseMonodromy.StalkSpace (gmEndPoint k e) F) :
    gmStalkMap k ℓ e (φ ≫ ψ) v = gmStalkMap k ℓ e ψ (gmStalkMap k ℓ e φ v) := by
  simp only [gmStalkMap, CategoryTheory.Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- The canonical extension of the identity intertwiner is the identity. -/
theorem canonicalExtensionMap_id
    {V : FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ) Gal(endGenericClosure k/endField k)}
    (hV : IsLadicContinuous ℓ V) :
    canonicalExtensionMap k ℓ e r hr hV hV (Representation.IntertwiningMap.id V.representation) =
      𝟙 _ :=
  (eq_canonicalExtensionMap k ℓ e r hr hV hV _ (𝟙 _) fun v =>
    congrArg (canonicalExtensionStalkEquiv k ℓ e r hr V hV) (gmStalkMap_id k ℓ e _ v)).symm

/-- The canonical extension of a composite of intertwiners is the composite. -/
theorem canonicalExtensionMap_comp
    {U V W : FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ) Gal(endGenericClosure k/endField k)}
    (hU : IsLadicContinuous ℓ U) (hV : IsLadicContinuous ℓ V) (hW : IsLadicContinuous ℓ W)
    (f : U.representation.IntertwiningMap V.representation)
    (g : V.representation.IntertwiningMap W.representation) :
    canonicalExtensionMap k ℓ e r hr hU hW (g.comp f) =
      canonicalExtensionMap k ℓ e r hr hU hV f ≫ canonicalExtensionMap k ℓ e r hr hV hW g :=
  (eq_canonicalExtensionMap k ℓ e r hr hU hW (g.comp f) _ fun v =>
    (congrArg (canonicalExtensionStalkEquiv k ℓ e r hr W hW) (gmStalkMap_comp k ℓ e _ _ v)).trans
      ((canonicalExtensionStalkEquiv_gmStalkMap k ℓ e r hr hV hW g _).trans
        (congrArg g (canonicalExtensionStalkEquiv_gmStalkMap k ℓ e r hr hU hV f v)))).symm

/-- **The canonical extension functor** along `r` (Laumon (2.2.2.2), p. 157, and its
functoriality used in (2.5.6), p. 169): a lisse sheaf `V` on the punctured end trait goes to the
canonical extension of its monodromy representation, a morphism to the morphism of canonical
extensions of the induced intertwiner. -/
def canonicalExtensionFunctor :
    ProEtale.LisseSheaf ℓ (puncturedEnd k e) ⥤ ProEtale.LisseSheaf ℓ (gmOpen k) where
  obj V := canonicalExtension k ℓ e r hr
    (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) V)
    (isLadicContinuous_endMonodromy k ℓ V)
  map {V W} g := canonicalExtensionMap k ℓ e r hr (isLadicContinuous_endMonodromy k ℓ V)
    (isLadicContinuous_endMonodromy k ℓ W) (endMonodromyMap k ℓ g)
  map_id V := (congrArg (canonicalExtensionMap k ℓ e r hr (isLadicContinuous_endMonodromy k ℓ V)
      (isLadicContinuous_endMonodromy k ℓ V)) (endMonodromyMap_id k ℓ V)).trans
    (canonicalExtensionMap_id k ℓ e r hr (isLadicContinuous_endMonodromy k ℓ V))
  map_comp {U V W} g h := (congrArg (canonicalExtensionMap k ℓ e r hr
      (isLadicContinuous_endMonodromy k ℓ U) (isLadicContinuous_endMonodromy k ℓ W))
        (endMonodromyMap_comp k ℓ g h)).trans
    (canonicalExtensionMap_comp k ℓ e r hr (isLadicContinuous_endMonodromy k ℓ U)
      (isLadicContinuous_endMonodromy k ℓ V) (isLadicContinuous_endMonodromy k ℓ W) _ _)

theorem canonicalExtensionFunctor_obj (V : ProEtale.LisseSheaf ℓ (puncturedEnd k e)) :
    (canonicalExtensionFunctor k ℓ e r hr).obj V = canonicalExtension k ℓ e r hr
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) V)
      (isLadicContinuous_endMonodromy k ℓ V) :=
  rfl

/-- The stalk identification of the canonical extension commutes with the maps induced by a
morphism `g` of lisse sheaves on the punctured end trait, after restriction to the punctured
end trait. -/
theorem canonicalExtensionStalkEquiv_restriction_naturality
    {V W : ProEtale.LisseSheaf ℓ (puncturedEnd k e)} (g : V ⟶ W)
    (u : ProEtale.LisseMonodromy.StalkSpace (gmEndPoint k e)
      (canonicalExtension k ℓ e r hr
        (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) V)
        (isLadicContinuous_endMonodromy k ℓ V))) :
    canonicalExtensionStalkEquiv k ℓ e r hr _ (isLadicContinuous_endMonodromy k ℓ W)
        ((gmEndStalkEquiv k ℓ e (canonicalExtension k ℓ e r hr
            (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) W)
            (isLadicContinuous_endMonodromy k ℓ W))).symm
          (lisseStalkMap ℓ (endField k) (endGenericClosure k)
            (gmEndRestrictionMap k ℓ e (canonicalExtensionMap k ℓ e r hr
              (isLadicContinuous_endMonodromy k ℓ V) (isLadicContinuous_endMonodromy k ℓ W)
              (endMonodromyMap k ℓ g)))
            (gmEndStalkEquiv k ℓ e _ u))) =
      lisseStalkMap ℓ (endField k) (endGenericClosure k) g
        (canonicalExtensionStalkEquiv k ℓ e r hr _ (isLadicContinuous_endMonodromy k ℓ V) u) := by
  exact (congrArg (canonicalExtensionStalkEquiv k ℓ e r hr _ (isLadicContinuous_endMonodromy k ℓ W))
    ((LinearEquiv.symm_apply_eq _).2 (gmEndStalkEquiv_gmStalkMap k ℓ e
      (canonicalExtensionMap k ℓ e r hr (isLadicContinuous_endMonodromy k ℓ V)
        (isLadicContinuous_endMonodromy k ℓ W) (endMonodromyMap k ℓ g)) u).symm)).trans
    (canonicalExtensionStalkEquiv_gmStalkMap k ℓ e r hr (isLadicContinuous_endMonodromy k ℓ V)
      (isLadicContinuous_endMonodromy k ℓ W) (endMonodromyMap k ℓ g) u)

variable (hloc : ∀ σ, r (gmLocalMonodromy k e σ) = σ)

/-- The identification of the monodromy of the restriction of the canonical extension of `V`
with the monodromy of `V` (`localMonodromyEquivOfStalkEquiv`). -/
def canonicalExtensionRestrictionEquiv (V : ProEtale.LisseSheaf ℓ (puncturedEnd k e)) :
    FiniteRepresentation.Equiv
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
        ((canonicalExtensionFunctor k ℓ e r hr ⋙ gmEndRestriction k ℓ e).obj V))
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) ((𝟭 _).obj V)) :=
  localMonodromyEquivOfStalkEquiv k ℓ e
    (canonicalExtension k ℓ e r hr
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) V)
      (isLadicContinuous_endMonodromy k ℓ V)) r hloc
    (canonicalExtensionStalkEquiv k ℓ e r hr _ (isLadicContinuous_endMonodromy k ℓ V))
    (canonicalExtensionStalkEquiv_monodromy k ℓ e r hr _ (isLadicContinuous_endMonodromy k ℓ V))

/-- Two functors to lisse sheaves on the punctured end trait are naturally isomorphic as soon as
their monodromy representations are identified naturally in the stalk maps. -/
def natIsoOfMonodromyEquiv {C : Type v} [Category.{w} C]
    (A B : C ⥤ ProEtale.LisseSheaf ℓ (Spec (.of (endField k))))
    (θ : ∀ X, FiniteRepresentation.Equiv
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) (A.obj X))
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) (B.obj X)))
    (hθ : ∀ {X Y : C} (g : X ⟶ Y) (x), θ Y (lisseStalkMap ℓ (endField k) (endGenericClosure k)
      (A.map g) x) = lisseStalkMap ℓ (endField k) (endGenericClosure k) (B.map g) (θ X x)) :
    A ≅ B :=
  have := fieldMonodromyFunctor_full ℓ
    (fieldGaloisToAut_isHomeomorph (endField k) (endGenericClosure k)).surjective
  have := fieldMonodromyFunctor_faithful ℓ (endField k) (endGenericClosure k)
  NatIso.ofComponents (fun X => (fieldMonodromyFunctor ℓ (endField k) (endGenericClosure k)).preimageIso
      (FiniteRepresentation.isoOfEquiv (θ X)))
    fun {X Y} g => by
      apply (fieldMonodromyFunctor ℓ (endField k) (endGenericClosure k)).map_injective
      simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage]
      apply (FiniteRepresentation.homEquiv _ _).injective
      apply Representation.IntertwiningMap.ext
      refine LinearMap.ext fun x => ?_
      change θ Y (lisseStalkMap ℓ (endField k) (endGenericClosure k) (A.map g) x) =
        lisseStalkMap ℓ (endField k) (endGenericClosure k) (B.map g) (θ X x)
      exact hθ g x

set_option maxHeartbeats 1000000 in
/-- The naturality of `canonicalExtensionRestrictionEquiv`. The identification of the stalk of
the restricted canonical extension with a stalk at `gmEndPoint k e` is a slow unification, hence
the raised heartbeat bound. -/
theorem canonicalExtensionRestrictionEquiv_naturality
    {V W : ProEtale.LisseSheaf ℓ (puncturedEnd k e)} (g : V ⟶ W)
    (x : ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint (endField k) (endGenericClosure k))
      ((canonicalExtensionFunctor k ℓ e r hr ⋙ gmEndRestriction k ℓ e).obj V)) :
    canonicalExtensionRestrictionEquiv k ℓ e r hr hloc W
        (lisseStalkMap ℓ (endField k) (endGenericClosure k)
          ((canonicalExtensionFunctor k ℓ e r hr ⋙ gmEndRestriction k ℓ e).map g) x) =
      lisseStalkMap ℓ (endField k) (endGenericClosure k) ((𝟭 _).map g)
        (canonicalExtensionRestrictionEquiv k ℓ e r hr hloc V x) := by
  obtain ⟨u, rfl⟩ := (gmEndStalkEquiv k ℓ e (canonicalExtension k ℓ e r hr
    (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) V)
    (isLadicContinuous_endMonodromy k ℓ V))).surjective x
  refine (canonicalExtensionStalkEquiv_restriction_naturality k ℓ e r hr g u).trans ?_
  exact congrArg (lisseStalkMap ℓ (endField k) (endGenericClosure k) g)
    (congrArg (canonicalExtensionStalkEquiv k ℓ e r hr _ (isLadicContinuous_endMonodromy k ℓ V))
      (LinearEquiv.symm_apply_apply _ u)).symm

/-- **Restriction inverts the canonical extension.** The restriction to the punctured end trait
of the canonical extension of `V` is naturally isomorphic to `V`. -/
def canonicalExtensionRestrictionIso :
    canonicalExtensionFunctor k ℓ e r hr ⋙ gmEndRestriction k ℓ e ≅ 𝟭 _ :=
  natIsoOfMonodromyEquiv k ℓ _ _ (canonicalExtensionRestrictionEquiv k ℓ e r hr hloc)
    fun g x => canonicalExtensionRestrictionEquiv_naturality k ℓ e r hr hloc g x

/-- If `r` is trivial on the kernel of the covers tame at the opposite end, the canonical
extensions are tame there. -/
theorem isTameLisseAt_canonicalExtensionFunctor_obj
    (htame : coverKernel (gmEndPoint k e) (IsTameCoverAt k e.opposite) ≤ r.ker)
    (V : ProEtale.LisseSheaf ℓ (puncturedEnd k e)) :
    IsTameLisseAt k ℓ e.opposite ((canonicalExtensionFunctor k ℓ e r hr).obj V) :=
  canonicalExtension_isTameLisseAt k ℓ e r hr htame _ (isLadicContinuous_endMonodromy k ℓ V)

end Functor

/-- **Functorial canonical extension** (Laumon (2.2.2.2), p. 157, as used in (2.5.6), p. 169).
Over a finite field, for every end `e` there is a functor from lisse sheaves on the punctured
end trait to lisse sheaves on `𝔾_m`, tame at the opposite end, whose composite with the
restriction to the punctured end trait is naturally isomorphic to the identity. -/
theorem exists_canonicalExtensionFunctor (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime]
    (e : FourierEnd) :
    ∃ Φ : ProEtale.LisseSheaf ℓ (puncturedEnd k e) ⥤ ProEtale.LisseSheaf ℓ (gmOpen k),
      Nonempty (Φ ⋙ gmEndRestriction k ℓ e ≅ 𝟭 _) ∧
        ∀ V, IsTameLisseAt k ℓ e.opposite (Φ.obj V) := by
  obtain ⟨r, hr, -⟩ := (katzGabberRetraction k e).2.1
  exact ⟨canonicalExtensionFunctor k ℓ e r hr.1,
    ⟨canonicalExtensionRestrictionIso k ℓ e r hr.1 hr.2.2.1⟩,
    isTameLisseAt_canonicalExtensionFunctor_obj k ℓ e r hr.1 hr.2.1⟩

end Langlands.Henniart.Laumon
