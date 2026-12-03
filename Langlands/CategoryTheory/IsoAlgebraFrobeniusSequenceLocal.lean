import Langlands.MathlibBase
import Langlands.CategoryTheory.IsoAlgebraFrobeniusSequenceLift
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

/-! # Reflection of the Frobenius sequence along jointly conservative exact functors

Let `adj : L ⊣ R` with `e : L ⋙ T ≅ L` and `adj' : L' ⊣ R'` with `e' : L' ⋙ T' ≅ L'` be two data
as in `Langlands.IsoAlgebra.frobeniusSequence`, and `ζ : I ⋙ L' ≅ L ⋙ J` a comparison compatible
with `e`, `e'` and an exchange isomorphism `γ' : J ⋙ T' ≅ T ⋙ J`.

* `Langlands.IsoAlgebra.baseChangeLift`: the base change morphism `I (R (L N)) ⟶ R' (L' (I N))`
  of `ζ` (the mate of `ζ` under `L ⊣ R` and `L' ⊣ R'`, followed by `R' ζ⁻¹`), as a morphism of
  automorphisms. It is the mate of the lift `Langlands.IsoAlgebra.liftComparison` of `ζ` under the
  lifted adjunctions, so it intertwines `I ψ_N` with `ψ_{I N}`; it is compatible with the units
  (`Langlands.IsoAlgebra.unit_baseChangeLift`).
* `Langlands.IsoAlgebra.frobeniusSequence_of_forall_map`: for a family of exact functors `Φ i`
  out of `C` that jointly reflect zero objects, `frobeniusSequence e adj N` holds as soon as each
  `Φ i` sends the augmented Frobenius sequence of `N` to an exact sequence and `L N` is
  `R`-acyclic.
* `Langlands.IsoAlgebra.frobeniusSequence_map_exact`: an isomorphism
  `θ : Φ (R (L N)) ≅ R' (L' (Φ N))` compatible with the units and the Frobenius automorphisms
  carries the property `frobeniusSequence e' adj'` of `Φ N` to the exactness of the image of the
  Frobenius sequence of `N`.
* `Langlands.IsoAlgebra.rightAcyclic_of_forall_map`: acyclicity is reflected along jointly
  zero-reflecting additive right exact functors `Φ i`, given exact `Ψ i` with
  `R ⋙ Φ i ≅ Ψ i ⋙ R' i` sending injective objects to `R' i`-acyclic objects.
-/

noncomputable section

universe v u v' u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor

/-- A property containing zero and closed under isomorphisms and extensions is closed under
finite biproducts in an abelian category. -/
lemma CategoryTheory.ObjectProperty.prop_biproduct_of_extensions {C : Type*} [Category* C]
    [Abelian C] (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
    [P.IsClosedUnderExtensions] {J : Type*} [Finite J] (f : J → C) [HasBiproduct f]
    (h : ∀ i, P (f i)) :
    P (⨁ f) := by
  have : P.IsClosedUnderBinaryProducts := IsClosedUnderLimitsOfShape.mk' (by
    rintro _ ⟨F, hF⟩
    let e := HasLimit.isoOfNatIso (diagramIsoPair F) ≪≫ (biprod.isoProd _ _).symm
    exact P.prop_of_iso e.symm (P.prop_biprod (hF ⟨WalkingPair.left⟩) (hF ⟨WalkingPair.right⟩)))
  have : P.IsClosedUnderFiniteProducts := IsClosedUnderFiniteProducts.mk'
  exact P.prop_of_iso (biproduct.isoProduct f).symm (P.prop_product h)

namespace Langlands.IsoAlgebra

section LiftId

variable {C : Type*} [Category* C] {D : Type*} [Category* D] (F : C ⥤ D)

lemma aut_liftId_obj (K : IsoAlgebra (𝟭 C)) : aut ((liftId F).obj K) = F.map (aut K) := by
  rw [aut_eq_str_hom, aut_eq_str_hom, mapOfNatIso_obj_str_hom]
  simp [idExchange]

end LiftId

section BaseChange

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {L : C ⥤ D} {T : D ⥤ D} (e : L ⋙ T ≅ L) {R : D ⥤ C} (adj : L ⊣ R) [T.IsEquivalence]
  {C' : Type*} [Category* C'] {D' : Type*} [Category* D']
  {L' : C' ⥤ D'} {T' : D' ⥤ D'} (e' : L' ⋙ T' ≅ L') {R' : D' ⥤ C'} (adj' : L' ⊣ R')
  [T'.IsEquivalence]
  {I : C ⥤ C'} {J : D ⥤ D'} {γ' : J ⋙ T' ≅ T ⋙ J} {ζ : I ⋙ L' ≅ L ⋙ J}

omit [T'.IsEquivalence] in
variable {e'} in
lemma exchLift_liftId_trivial_str_hom (N : C) :
    ((exchLift e').obj ((liftId I).obj ((trivial C).obj N))).str.hom = e'.hom.app (I.obj N) := by
  rw [mapOfNatIso_obj_str_hom, mapOfNatIso_obj_str_hom]
  simp [exchangeIso, trivial, idExchange]

variable {e e'} in
/-- The base change morphism `I (R (L N)) ⟶ R' (L' (I N))` of `ζ` as a morphism of
automorphisms: the mate of `liftComparison hζ` under the lifted adjunctions, followed by the
inverse of `liftComparison hζ`. -/
def baseChangeLift
    (hζ : ∀ N : C, T'.map (ζ.hom.app N) ≫
        ((IsoAlgebra.mapOfNatIso γ').obj ((ofCompIso e).obj N)).str.hom =
      ((ofCompIso e').obj (I.obj N)).str.hom ≫ ζ.hom.app N) (N : C) :
    (liftId I).obj ((exchLiftRight e adj).obj ((exchLift e).obj ((trivial C).obj N))) ⟶
      (exchLiftRight e' adj').obj ((exchLift e').obj ((liftId I).obj ((trivial C).obj N))) :=
  (mateEquiv (exchLiftAdjunction e adj) (exchLiftAdjunction e' adj')
      (liftComparison hζ).hom).app ((exchLift e).obj ((trivial C).obj N)) ≫
    (exchLiftRight e' adj').map ((liftComparison hζ).inv.app ((trivial C).obj N))

variable {e e'} in
/-- The underlying morphism of `baseChangeLift` is the mate of `ζ` followed by `R' ζ⁻¹`. -/
lemma baseChangeLift_hom_f
    (hζ : ∀ N : C, T'.map (ζ.hom.app N) ≫
        ((IsoAlgebra.mapOfNatIso γ').obj ((ofCompIso e).obj N)).str.hom =
      ((ofCompIso e').obj (I.obj N)).str.hom ≫ ζ.hom.app N) (N : C) :
    (baseChangeLift adj adj' hζ N).hom.f =
      (mateEquiv adj adj' ζ.hom).app (L.obj N) ≫ R'.map (ζ.inv.app N) := by
  rfl

variable {e e'} in
/-- `baseChangeLift` is compatible with the units of the lifted adjunctions. -/
lemma unit_baseChangeLift
    (hζ : ∀ N : C, T'.map (ζ.hom.app N) ≫
        ((IsoAlgebra.mapOfNatIso γ').obj ((ofCompIso e).obj N)).str.hom =
      ((ofCompIso e').obj (I.obj N)).str.hom ≫ ζ.hom.app N) (N : C) :
    (liftId I).map ((exchLiftAdjunction e adj).unit.app ((trivial C).obj N)) ≫
        baseChangeLift adj adj' hζ N =
      (exchLiftAdjunction e' adj').unit.app ((liftId I).obj ((trivial C).obj N)) := by
  unfold baseChangeLift
  rw [← Category.assoc, unit_mateEquiv, Category.assoc, ← Functor.map_comp]
  simp only [Functor.id_obj, Iso.hom_inv_id_app]
  let M := (liftId I).obj ((trivial C).obj N)
  exact (congrArg ((exchLiftAdjunction e' adj').unit.app M ≫ ·)
    ((exchLiftRight e' adj').map_id ((exchLift e').obj M))).trans (Category.comp_id _)

variable {e e'} in
/-- `baseChangeLift` intertwines `I ψ_N` with `ψ_{I N}`. -/
lemma frobAut_baseChangeLift [Preadditive C] [Preadditive C']
    (hζ : ∀ N : C, T'.map (ζ.hom.app N) ≫
        ((IsoAlgebra.mapOfNatIso γ').obj ((ofCompIso e).obj N)).str.hom =
      ((ofCompIso e').obj (I.obj N)).str.hom ≫ ζ.hom.app N) (N : C) :
    I.map (frobAut e adj N) ≫ (baseChangeLift adj adj' hζ N).hom.f =
      (baseChangeLift adj adj' hζ N).hom.f ≫ frobAut e' adj' (I.obj N) := by
  have hc := comm_aut (baseChangeLift adj adj' hζ N)
  have hs : aut ((liftId I).obj ((exchLiftRight e adj).obj ((exchLift e).obj
      ((trivial C).obj N)))) = I.map (frobAut e adj N) := by
    rw [aut_liftId_obj]
    congr 1
    change transportAut e adj ((exchLift e).obj ((trivial C).obj N)) =
      transportAut e adj ((ofCompIso e).obj N)
    rw [transportAut_eq, transportAut_eq, exchLift_trivial_str_hom]
    rfl
  have ht : aut ((exchLiftRight e' adj').obj ((exchLift e').obj ((liftId I).obj
      ((trivial C).obj N)))) = frobAut e' adj' (I.obj N) := by
    change transportAut e' adj' ((exchLift e').obj ((liftId I).obj ((trivial C).obj N))) =
      transportAut e' adj' ((ofCompIso e').obj (I.obj N))
    rw [transportAut_eq, transportAut_eq, exchLift_liftId_trivial_str_hom]
    rfl
  rw [hs, ht] at hc
  exact hc.symm

end BaseChange

section Reflect

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type*} {C' : ι → Type*}
  [∀ i, Category (C' i)] [∀ i, Abelian (C' i)] (Φ : ∀ i, C ⥤ C' i)
  [∀ i, (Φ i).Additive] [∀ i, PreservesFiniteLimits (Φ i)] [∀ i, PreservesFiniteColimits (Φ i)]

include Φ in
omit [∀ i, PreservesFiniteColimits (Φ i)] in
/-- A morphism whose images under a family preserving kernels and jointly reflecting zero
objects are monomorphisms is a monomorphism. -/
lemma mono_of_forall_mono_map (hΦ : ∀ X : C, (∀ i, IsZero ((Φ i).obj X)) → IsZero X)
    {X Y : C} (f : X ⟶ Y) (h : ∀ i, Mono ((Φ i).map f)) : Mono f :=
  Preadditive.mono_of_isZero_kernel _ (hΦ _ fun i ↦
    (isZero_kernel_of_mono ((Φ i).map f)).of_iso (PreservesKernel.iso _ f))

include Φ in
omit [∀ i, PreservesFiniteLimits (Φ i)] in
/-- A morphism whose images under a family preserving cokernels and jointly reflecting zero
objects are epimorphisms is an epimorphism. -/
lemma epi_of_forall_epi_map (hΦ : ∀ X : C, (∀ i, IsZero ((Φ i).obj X)) → IsZero X)
    {X Y : C} (f : X ⟶ Y) (h : ∀ i, Epi ((Φ i).map f)) : Epi f :=
  Preadditive.epi_of_isZero_cokernel _ (hΦ _ fun i ↦
    (isZero_cokernel_of_epi ((Φ i).map f)).of_iso (PreservesCokernel.iso _ f))

include Φ in
/-- A short complex whose images under a family of exact functors jointly reflecting zero
objects are exact is exact. -/
lemma exact_of_forall_exact_map (hΦ : ∀ X : C, (∀ i, IsZero ((Φ i).obj X)) → IsZero X)
    (S : ShortComplex C) (h : ∀ i, (S.map (Φ i)).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  exact hΦ _ fun i ↦
    ((ShortComplex.exact_iff_isZero_homology _).1 (h i)).of_iso (S.mapHomologyIso (Φ i)).symm

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasInjectiveResolutions D]
  {D' : ι → Type*} [∀ i, Category (D' i)] [∀ i, Abelian (D' i)]
  [∀ i, HasInjectiveResolutions (D' i)]

omit [∀ i, PreservesFiniteLimits (Φ i)] in
/-- **Reflection of acyclicity.** Let `R : D ⥤ C` and `R' i : D' i ⥤ C' i` be additive left exact
functors and `Ψ i : D ⥤ D' i` additive exact functors with `R ⋙ Φ i ≅ Ψ i ⋙ R' i`. The functors
`Φ i` are additive and right exact and jointly reflect zero objects. If each `Ψ i` sends
injective objects to `R' i`-acyclic objects, then an object whose images under all `Ψ i` are
acyclic is `R`-acyclic. -/
theorem rightAcyclic_of_forall_map (hΦ : ∀ X : C, (∀ i, IsZero ((Φ i).obj X)) → IsZero X)
    (R : D ⥤ C) [R.Additive] [PreservesFiniteLimits R]
    (R' : ∀ i, D' i ⥤ C' i) [∀ i, (R' i).Additive] [∀ i, PreservesFiniteLimits (R' i)]
    (Ψ : ∀ i, D ⥤ D' i) [∀ i, (Ψ i).Additive] [∀ i, PreservesFiniteLimits (Ψ i)]
    [∀ i, PreservesFiniteColimits (Ψ i)]
    (β : ∀ i, R ⋙ Φ i ≅ Ψ i ⋙ R' i)
    (hinj : ∀ i (I : D) [Injective I], (R' i).rightAcyclic ((Ψ i).obj I))
    {Y : D} (hY : ∀ i, (R' i).rightAcyclic ((Ψ i).obj Y)) : R.rightAcyclic Y := by
  have := enoughInjectives_of_hasInjectiveResolutions (C := D)
  intro q
  induction q generalizing Y with
  | zero =>
    let S := ShortComplex.mk (Injective.ι Y) (cokernel.π (Injective.ι Y)) (cokernel.condition _)
    have hS : S.ShortExact := .mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
    obtain ⟨δ, w₁, w₂, h₁, h₂⟩ := hS.exists_rightDerived_δ_exact R 0
    have hR : Epi (R.map S.g) := by
      refine epi_of_forall_epi_map Φ hΦ _ fun i ↦ ?_
      have hΨS : (S.map (Ψ i)).ShortExact := hS.map_of_exact (Ψ i)
      have hR' : Epi ((R' i).map ((Ψ i).map S.g)) := (hΨS.map_of_rightAcyclic (hY i)).epi_g
      have hβ := (β i).hom.naturality S.g
      have : (Φ i).map (R.map S.g) =
          (β i).hom.app S.X₂ ≫ (R' i).map ((Ψ i).map S.g) ≫ (β i).inv.app S.X₃ := by
        simp only [Functor.comp_obj, Functor.comp_map] at hβ ⊢
        rw [← Category.assoc, ← hβ, Category.assoc, Iso.hom_inv_id_app]
        exact (Category.comp_id _).symm
      rw [this]
      infer_instance
    have : Epi ((R.rightDerived 0).map S.g) := by
      rw [← NatIso.naturality_2 R.rightDerivedZeroIsoSelf S.g]
      infer_instance
    have hI : R.rightAcyclic S.X₂ := Functor.rightAcyclic_of_injective S.X₂
    exact h₂.isZero_X₂_iff.2 ⟨h₁.epi_f_iff.1 this,
      (hI 0).eq_of_tgt _ _⟩
  | succ q ih =>
    let S := ShortComplex.mk (Injective.ι Y) (cokernel.π (Injective.ι Y)) (cokernel.condition _)
    have hS : S.ShortExact := .mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
    have hQ : ∀ i, (R' i).rightAcyclic ((Ψ i).obj S.X₃) := fun i ↦
      (hS.map_of_exact (Ψ i)).rightAcyclic_X₃ (hY i) (hinj i S.X₂)
    obtain ⟨δ, w₁, w₂, -, h₂⟩ := hS.exists_rightDerived_δ_exact R (q + 1)
    have hI : R.rightAcyclic S.X₂ := Functor.rightAcyclic_of_injective S.X₂
    exact h₂.isZero_X₂_iff.2 ⟨(ih hQ).eq_of_src _ _,
      (hI (q + 1)).eq_of_tgt _ _⟩

end Reflect

section Frobenius

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {L : C ⥤ D} {T : D ⥤ D} (e : L ⋙ T ≅ L) {R : D ⥤ C} (adj : L ⊣ R) [T.IsEquivalence]
  [R.Additive] [HasInjectiveResolutions D]

/-- **Reflection of the Frobenius sequence.** Let `Φ i` be exact functors out of `C` jointly
reflecting zero objects. If each `Φ i` sends the unit `N ⟶ R (L N)` to a monomorphism,
`ψ_N - 𝟙` to an epimorphism and the Frobenius sequence of `N` to an exact sequence, and `L N` is
`R`-acyclic, then `N` satisfies `frobeniusSequence e adj`. -/
theorem frobeniusSequence_of_forall_map {ι : Type*} {C' : ι → Type*}
    [∀ i, Category (C' i)] [∀ i, Abelian (C' i)] (Φ : ∀ i, C ⥤ C' i)
    [∀ i, (Φ i).Additive] [∀ i, PreservesFiniteLimits (Φ i)] [∀ i, PreservesFiniteColimits (Φ i)]
    (hΦ : ∀ X : C, (∀ i, IsZero ((Φ i).obj X)) → IsZero X) (N : C)
    (hex : ∀ i, ((frobeniusShortComplex e adj N).map (Φ i)).Exact)
    (hmono : ∀ i, Mono ((Φ i).map (adj.unit.app N)))
    (hepi : ∀ i, Epi ((Φ i).map (frobAut e adj N - 𝟙 _)))
    (hacyc : R.rightAcyclic (L.obj N)) : frobeniusSequence e adj N :=
  (frobeniusSequence_iff e adj N).2
    ⟨(unitIsoLocus_ofCompIsoAdjunction_iff e adj N).2
      ⟨exact_of_forall_exact_map Φ hΦ _ hex, mono_of_forall_mono_map Φ hΦ _ hmono⟩,
      (transportAutSubIdEpi_iff e adj N).2 (epi_of_forall_epi_map Φ hΦ _ hepi), hacyc⟩

variable {C' : Type*} [Category* C'] [Abelian C'] {D' : Type*} [Category* D'] [Abelian D']
  {L' : C' ⥤ D'} {T' : D' ⥤ D'} (e' : L' ⋙ T' ≅ L') {R' : D' ⥤ C'} (adj' : L' ⊣ R')
  [T'.IsEquivalence] [R'.Additive] [HasInjectiveResolutions D']

omit [Abelian D] [R.Additive] [HasInjectiveResolutions D] in
/-- Let `Φ : C ⥤ C'` be an exact functor and `θ : Φ (R (L N)) ≅ R' (L' (Φ N))` an isomorphism
carrying the image of the unit of `L ⊣ R` at `N` to the unit of `L' ⊣ R'` at `Φ N`, and `Φ ψ_N`
to `ψ_{Φ N}`. If `Φ N` satisfies `frobeniusSequence e' adj'`, then `Φ` sends the Frobenius
sequence of `N` to an exact sequence, the unit at `N` to a monomorphism and `ψ_N - 𝟙` to an
epimorphism. -/
theorem frobeniusSequence_map_exact (Φ : C ⥤ C') [Φ.Additive] [PreservesFiniteLimits Φ]
    [PreservesFiniteColimits Φ] (N : C)
    (θ : Φ.obj (R.obj (L.obj N)) ≅ R'.obj (L'.obj (Φ.obj N)))
    (hunit : Φ.map (adj.unit.app N) ≫ θ.hom = adj'.unit.app (Φ.obj N))
    (haut : Φ.map (frobAut e adj N) ≫ θ.hom = θ.hom ≫ frobAut e' adj' (Φ.obj N))
    (h : frobeniusSequence e' adj' (Φ.obj N)) :
    ((frobeniusShortComplex e adj N).map Φ).Exact ∧ Mono (Φ.map (adj.unit.app N)) ∧
      Epi (Φ.map (frobAut e adj N - 𝟙 _)) := by
  obtain ⟨h₁, h₂, -⟩ := (frobeniusSequence_iff e' adj' (Φ.obj N)).1 h
  obtain ⟨hex, hmono⟩ := (unitIsoLocus_ofCompIsoAdjunction_iff e' adj' (Φ.obj N)).1 h₁
  have hsub : Φ.map (frobAut e adj N - 𝟙 _) ≫ θ.hom =
      θ.hom ≫ (frobAut e' adj' (Φ.obj N) - 𝟙 _) := by
    rw [Φ.map_sub, Φ.map_id, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
      Category.comp_id, haut]
  have iso : (frobeniusShortComplex e adj N).map Φ ≅ frobeniusShortComplex e' adj' (Φ.obj N) :=
    ShortComplex.isoMk (Iso.refl (Φ.obj N)) θ θ (by
      change 𝟙 _ ≫ adj'.unit.app (Φ.obj N) = Φ.map (adj.unit.app N) ≫ θ.hom
      rw [Category.id_comp]
      exact hunit.symm) hsub.symm
  have hu : Φ.map (adj.unit.app N) = adj'.unit.app (Φ.obj N) ≫ θ.inv := by
    rw [← hunit, Category.assoc, θ.hom_inv_id]
    exact (Category.comp_id _).symm
  have hs : Φ.map (frobAut e adj N - 𝟙 _) =
      θ.hom ≫ (frobAut e' adj' (Φ.obj N) - 𝟙 _) ≫ θ.inv := by
    rw [← reassoc_of% hsub, θ.hom_inv_id, Category.comp_id]
  have : Epi (frobAut e' adj' (Φ.obj N) - 𝟙 _) := h₂
  refine ⟨ShortComplex.exact_of_iso iso.symm hex, ?_, ?_⟩
  · rw [hu]
    infer_instance
  · rw [hs]
    infer_instance

end Frobenius

end Langlands.IsoAlgebra
