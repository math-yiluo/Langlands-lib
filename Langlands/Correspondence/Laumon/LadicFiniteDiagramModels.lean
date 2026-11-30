import Langlands.MathlibBase
import WeilConjectures.AlgebraicGeometry.PadicAlgClFiniteDescent
import WeilConjectures.CategoryTheory.ModuleObjects.EllAdicIntegralModel
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.TwoColimitHomSurj

/-!
# Models of finite diagrams of bounded constructible `ℓ`-adic complexes

Let `X` be a scheme, `ℓ` a prime, `Ω = ℚ̄_ℓ` and `E ⊆ Ω` a finite subextension of `ℚ_ℓ`, with
ring of integers `𝒪_E`. Write `T_{E,Ω} = Ω ⊗ᴸ_E -` (`derivedExtendScalarsToPadicAlgCl`),
`T_{E,F} = F ⊗ᴸ_E -` for `E ≤ F` (`derivedExtendScalarsSubfield`) and `E ⊗ᴸ_{𝒪_E} -` for the
derived extensions of scalars on pro-étale module complexes. A finite diagram of bounded
constructible `Ω`-complexes means finitely many objects `K i` and finitely many morphisms
`g r : K (s r) ⟶ K (t r)`, with no relation among the morphisms.

* `exists_padicSubfield_models`: on a noetherian scheme, finitely many bounded constructible
  `Ω`-complexes descend to bounded constructible complexes over one finite subextension.
* `exists_padicSubfield_diagram_model`: on a noetherian scheme, a finite diagram of bounded
  constructible `Ω`-complexes descends to one finite subextension `F`: bounded constructible
  `F`-complexes `A i`, isomorphisms `T_{F,Ω} A i ≅ K i` and morphisms `A (s r) ⟶ A (t r)` whose
  images under `T_{F,Ω}` are the given morphisms up to these isomorphisms.
* `exists_integral_diagram_model`: on a topologically noetherian scheme, a finite diagram of
  bounded constructible `E`-complexes has a model over `𝒪_E` up to one power of `ℓ`: bounded
  constructible `𝒪_E`-complexes `K₀ i`, isomorphisms `E ⊗ᴸ_{𝒪_E} K₀ i ≅ A i` and morphisms whose
  extensions of scalars are `ℓ^N` times the given ones.

The objects descend by weil-conjectures' finite descent `exists_padicAlgCl_finite_descent`
(for which weil-conjectures cites Hemo–Richarz–Scholbach, *Constructible sheaves on schemes*,
Lemma 7.9 and Theorem 7.7), the morphisms by its `Hom`-surjectivity
`exists_derivedExtendScalarsToPadicAlgCl_map_eq`. Integral models and the clearing of
denominators come from the localization theorem for `E ⊗ᴸ_{𝒪_E} -` on bounded constructible
complexes (`exists_boundedConstructibleExtendScalars_obj_iso`,
`exists_pow_smul_eq_boundedConstructibleExtendScalars_map`). For the inputs of that theorem
weil-conjectures cites Bhatt–Scholze, *The pro-étale topology for schemes*: Lemma 6.8.13 and
Proposition 6.8.14(2) for the integral models, Lemma 6.8.12 and Proposition 6.8.14(2) for the
clearing of denominators.

The instance `additive_derivedExtendScalarsToPadicAlgCl` records that `T_{F,Ω}` is additive.

The morphisms are descended one at a time. Each step enlarges the field from `F` to some `G`,
replaces every object `A i` by `T_{F,G} A i` and every earlier morphism by its image under
`T_{F,G}`, and composes the isomorphisms with the transitivity isomorphism
`derivedExtendScalarsCompIso : T_{F,G} ⋙ T_{G,Ω} ≅ T_{F,Ω}`. Only the naturality of this
isomorphism is used, never a compatibility of the transitivity isomorphisms for three fields.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale PadicAlgCl

variable (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime]

/-! ### Rational models over one finite subextension -/

/-- The derived extension of scalars `T_{F,Ω}` is additive, being triangulated. The instance is
stated here so that it is also found where the coefficient ring objects carry their monoid
structures through other instance paths. -/
instance additive_derivedExtendScalarsToPadicAlgCl (F : FiniteIntermediateField ℓ) :
    (derivedExtendScalarsToPadicAlgCl X ℓ F).Additive :=
  inferInstance

/-- On a noetherian scheme, finitely many bounded constructible `ℚ̄_ℓ`-complexes `K i` descend to
one finite subextension `F`: there are bounded constructible `F`-complexes `A i` with
`T_{F,Ω} A i ≅ K i`. -/
theorem exists_padicSubfield_models [IsNoetherian X] {ι : Type*} [Finite ι]
    (K : ι → DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (padicAlgClRingObj X ℓ)))
    (hK : ∀ i, boundedConstructible _ (K i)) :
    ∃ (F : FiniteIntermediateField ℓ)
      (A : ι → DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (padicSubfieldRingObj X ℓ F)))
      (_ : ∀ i, (derivedExtendScalarsToPadicAlgCl X ℓ F).obj (A i) ≅ K i),
      ∀ i, boundedConstructible _ (A i) := by
  choose E A₀ _ hext using fun i ↦ exists_padicAlgCl_finite_descent ℓ X ⟨K i, hK i⟩
  obtain ⟨F, hF⟩ := Finite.exists_le E
  exact ⟨F, fun i ↦ (derivedExtendScalarsSubfield X ℓ (hF i)).obj (A₀ i).obj,
    fun i ↦ (hext i F (hF i)).2.some, fun i ↦ (hext i F (hF i)).1⟩

/-- One morphism between descended complexes descends after enlarging the field: for
`e : T_{F,Ω} A ≅ K`, `e' : T_{F,Ω} B ≅ L` with `A`, `B` bounded constructible and `f : K ⟶ L`, there
are `G ≥ F` and `g : T_{F,G} A ⟶ T_{F,G} B` such that `T_{G,Ω} g` is `f` up to the isomorphisms
`T_{G,Ω} T_{F,G} A ≅ T_{F,Ω} A ≅ K` and `T_{G,Ω} T_{F,G} B ≅ L`. -/
theorem exists_padicSubfield_map_of_iso [TopologicalSpace.NoetherianSpace X]
    {F : FiniteIntermediateField ℓ}
    {A B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (padicSubfieldRingObj X ℓ F))}
    (hA : boundedConstructible _ A) (hB : boundedConstructible _ B)
    {K L : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (padicAlgClRingObj X ℓ))}
    (e : (derivedExtendScalarsToPadicAlgCl X ℓ F).obj A ≅ K)
    (e' : (derivedExtendScalarsToPadicAlgCl X ℓ F).obj B ≅ L) (f : K ⟶ L) :
    ∃ (G : FiniteIntermediateField ℓ) (h : F ≤ G)
      (g : (derivedExtendScalarsSubfield X ℓ h).obj A ⟶ (derivedExtendScalarsSubfield X ℓ h).obj B),
      (derivedExtendScalarsToPadicAlgCl X ℓ G).map g ≫
          ((derivedExtendScalarsCompIso X ℓ h).app B ≪≫ e').hom =
        ((derivedExtendScalarsCompIso X ℓ h).app A ≪≫ e).hom ≫ f := by
  obtain ⟨G, h, _, g, hg⟩ :=
    exists_derivedExtendScalarsToPadicAlgCl_map_eq X ℓ A hA B hB (e.hom ≫ f ≫ e'.inv)
  refine ⟨G, h, g, ?_⟩
  have hg' : (derivedExtendScalarsToPadicAlgCl X ℓ G).map g =
      (derivedExtendScalarsCompIso X ℓ h).hom.app A ≫ (e.hom ≫ f ≫ e'.inv) ≫
        (derivedExtendScalarsCompIso X ℓ h).inv.app B := by
    rw [hg]
    simp
  simp only [Iso.trans_hom, Iso.app_hom, hg']
  simp

/-- Enlarging the field of a descended diagram: if `T_{F,Ω} g' r` is `g r` up to isomorphisms
`e i : T_{F,Ω} A i ≅ K i`, then for `F ≤ G` the morphism `T_{G,Ω} T_{F,G} g' r` is `g r` up to the
isomorphisms `T_{G,Ω} T_{F,G} A i ≅ T_{F,Ω} A i ≅ K i`. -/
theorem padicSubfield_map_comp_compIso_hom {F G : FiniteIntermediateField ℓ} (h : F ≤ G)
    {A B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (padicSubfieldRingObj X ℓ F))}
    {K L : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (padicAlgClRingObj X ℓ))}
    (e : (derivedExtendScalarsToPadicAlgCl X ℓ F).obj A ≅ K)
    (e' : (derivedExtendScalarsToPadicAlgCl X ℓ F).obj B ≅ L) (f : K ⟶ L) (g : A ⟶ B)
    (hg : (derivedExtendScalarsToPadicAlgCl X ℓ F).map g ≫ e'.hom = e.hom ≫ f) :
    (derivedExtendScalarsToPadicAlgCl X ℓ G).map ((derivedExtendScalarsSubfield X ℓ h).map g) ≫
        ((derivedExtendScalarsCompIso X ℓ h).app B ≪≫ e').hom =
      ((derivedExtendScalarsCompIso X ℓ h).app A ≪≫ e).hom ≫ f := by
  simp only [Iso.trans_hom, Iso.app_hom, Category.assoc, ← hg]
  exact (derivedExtendScalarsCompIso X ℓ h).hom.naturality_assoc g e'.hom

/-- On a noetherian scheme, a finite diagram of bounded constructible `ℚ̄_ℓ`-complexes descends to
one finite subextension `F`: bounded constructible `F`-complexes `A i`, isomorphisms
`e i : T_{F,Ω} A i ≅ K i` and morphisms `g' r : A (s r) ⟶ A (t r)` with
`T_{F,Ω} g' r ≫ e (t r) = e (s r) ≫ g r`. -/
theorem exists_padicSubfield_diagram_model [IsNoetherian X] [TopologicalSpace.NoetherianSpace X]
    {ι : Type*} [Finite ι]
    (K : ι → DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (padicAlgClRingObj X ℓ)))
    (hK : ∀ i, boundedConstructible _ (K i)) (m : ℕ) (s t : Fin m → ι)
    (g : ∀ r, K (s r) ⟶ K (t r)) :
    ∃ (F : FiniteIntermediateField ℓ)
      (A : ι → DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (padicSubfieldRingObj X ℓ F)))
      (e : ∀ i, (derivedExtendScalarsToPadicAlgCl X ℓ F).obj (A i) ≅ K i)
      (g' : ∀ r, A (s r) ⟶ A (t r)),
      (∀ i, boundedConstructible _ (A i)) ∧
      ∀ r, (derivedExtendScalarsToPadicAlgCl X ℓ F).map (g' r) ≫ (e (t r)).hom =
        (e (s r)).hom ≫ g r := by
  induction m with
  | zero =>
    obtain ⟨F, A, e, hA⟩ := exists_padicSubfield_models X ℓ K hK
    exact ⟨F, A, e, fun r ↦ r.elim0, hA, fun r ↦ r.elim0⟩
  | succ m ih =>
    obtain ⟨F, A, e, g', hA, hg'⟩ :=
      ih (fun r ↦ s r.succ) (fun r ↦ t r.succ) (fun r ↦ g r.succ)
    obtain ⟨G, h, g₀, hg₀⟩ :=
      exists_padicSubfield_map_of_iso X ℓ (hA (s 0)) (hA (t 0)) (e (s 0)) (e (t 0)) (g 0)
    refine ⟨G, fun i ↦ (derivedExtendScalarsSubfield X ℓ h).obj (A i),
      fun i ↦ (derivedExtendScalarsCompIso X ℓ h).app (A i) ≪≫ e i,
      fun r ↦ Fin.cases (motive := fun r ↦ (derivedExtendScalarsSubfield X ℓ h).obj (A (s r)) ⟶
          (derivedExtendScalarsSubfield X ℓ h).obj (A (t r)))
        g₀ (fun r ↦ (derivedExtendScalarsSubfield X ℓ h).map (g' r)) r,
      fun i ↦ boundedConstructible_derivedExtendScalarsSubfield_obj X ℓ h ⟨A i, hA i⟩, ?_⟩
    intro r
    induction r using Fin.cases with
    | zero => exact hg₀
    | succ r =>
      exact padicSubfield_map_comp_compIso_hom X ℓ h (e (s r.succ)) (e (t r.succ)) (g r.succ)
        (g' r) (hg' r)

/-! ### Integral models over a fixed finite subextension -/

/-- A finite diagram in the bounded constructible derived category of `E`-complexes, for a finite
subextension `E ⊆ ℚ̄_ℓ` on a topologically noetherian scheme, has a model over `𝒪_E` up to one
power of `ℓ`: objects `K₀ i`, isomorphisms `e i : E ⊗ᴸ_{𝒪_E} K₀ i ≅ A i` and morphisms `g₀ r` with
`(E ⊗ᴸ g₀ r) ≫ e (t r) = e (s r) ≫ ℓ^N • g r`, all in the bounded constructible categories. -/
theorem exists_boundedConstructible_integral_diagram_model [TopologicalSpace.NoetherianSpace X]
    (E : FiniteIntermediateField ℓ) {ι J : Type*} [Finite J]
    (A : ι → BoundedConstructible (condensedRingObj (Profinite.continuousMapRingObj E.1) X))
    (s t : J → ι) (g : ∀ r, A (s r) ⟶ A (t r)) :
    ∃ (K₀ : ι → BoundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X))
      (e : ∀ i, (boundedConstructibleExtendScalars X ℓ E).obj (K₀ i) ≅ A i)
      (g₀ : ∀ r, K₀ (s r) ⟶ K₀ (t r)) (N : ℕ),
      ∀ r, (boundedConstructibleExtendScalars X ℓ E).map (g₀ r) ≫ (e (t r)).hom =
        (e (s r)).hom ≫ (((ℓ : ℤ) ^ N) • g r) := by
  choose K₀ φ using fun i ↦ exists_boundedConstructibleExtendScalars_obj_iso X ℓ E (A i)
  obtain ⟨e⟩ : Nonempty (∀ i, (boundedConstructibleExtendScalars X ℓ E).obj (K₀ i) ≅ A i) :=
    ⟨fun i ↦ (φ i).some⟩
  have key := fun r ↦ exists_pow_smul_eq_boundedConstructibleExtendScalars_map X ℓ E
    ((e (s r)).hom ≫ g r ≫ (e (t r)).inv)
  choose M θ hθ using key
  refine (Finite.exists_le M).elim fun N hN ↦ ?_
  refine ⟨K₀, e, fun r ↦ ((ℓ : ℤ) ^ (N - M r)) • θ r, N, fun r ↦ ?_⟩
  have h1 : (boundedConstructibleExtendScalars X ℓ E).map (((ℓ : ℤ) ^ (N - M r)) • θ r) =
      ((ℓ : ℤ) ^ (N - M r)) • (boundedConstructibleExtendScalars X ℓ E).map (θ r) :=
    Functor.map_zsmul _
  have h2 := hθ r
  have h3 := h1.trans (congrArg (((ℓ : ℤ) ^ (N - M r)) • ·) h2.symm)
  have h4 : ((ℓ : ℤ) ^ (N - M r)) * (ℓ : ℤ) ^ M r = (ℓ : ℤ) ^ N := by
    rw [← pow_add, Nat.sub_add_cancel (hN r)]
  have h5 := h3.trans ((smul_smul _ _ _).trans
    (congrArg (· • ((e (s r)).hom ≫ g r ≫ (e (t r)).inv)) h4))
  refine (congrArg (· ≫ (e (t r)).hom) h5).trans ?_
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- On a topologically noetherian scheme, a finite diagram of bounded constructible `E`-complexes,
for a finite subextension `E ⊆ ℚ̄_ℓ`, has a model over `𝒪_E` up to one power of `ℓ`: bounded
constructible `𝒪_E`-complexes `K₀ i`, isomorphisms `e i : E ⊗ᴸ_{𝒪_E} K₀ i ≅ A i` and morphisms
`g₀ r : K₀ (s r) ⟶ K₀ (t r)` with `(E ⊗ᴸ g₀ r) ≫ e (t r) = e (s r) ≫ ℓ^N • g r`. -/
theorem exists_integral_diagram_model [TopologicalSpace.NoetherianSpace X]
    (E : FiniteIntermediateField ℓ) {ι J : Type*} [Finite J]
    (A : ι → DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj E.1) X)))
    (hA : ∀ i, boundedConstructible _ (A i)) (s t : J → ι) (g : ∀ r, A (s r) ⟶ A (t r)) :
    ∃ (K₀ : ι → DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X)))
      (e : ∀ i, (L(Mod.extendScalars
        (coefficientMap (padicIntegersRingObjToContinuousMapRingObj ℓ E) X))).obj (K₀ i) ≅ A i)
      (g₀ : ∀ r, K₀ (s r) ⟶ K₀ (t r)) (N : ℕ),
      (∀ i, boundedConstructible _ (K₀ i)) ∧
      ∀ r, (L(Mod.extendScalars
          (coefficientMap (padicIntegersRingObjToContinuousMapRingObj ℓ E) X))).map (g₀ r) ≫
          (e (t r)).hom = (e (s r)).hom ≫ (((ℓ : ℤ) ^ N) • g r) := by
  refine (exists_boundedConstructible_integral_diagram_model X ℓ E (fun i ↦ ⟨A i, hA i⟩) s t
    (fun r ↦ ObjectProperty.homMk (g r))).elim fun K₀ h ↦ ?_
  refine h.elim fun e h ↦ h.elim fun g₀ h ↦ h.elim fun N h ↦ ?_
  refine ⟨fun i ↦ (K₀ i).obj, ?_⟩
  refine ⟨fun i ↦ (boundedConstructible _).ι.mapIso (e i), fun r ↦ (g₀ r).hom, N,
    fun i ↦ (K₀ i).property, fun r ↦ ?_⟩
  have h' := congrArg (boundedConstructible _).ι.map (h r)
  exact (Functor.map_comp _ _ _).symm.trans (h'.trans ((Functor.map_comp _ _ _).trans
    (congrArg (_ ≫ ·) (Functor.map_zsmul _))))

end Langlands.Henniart.Laumon
