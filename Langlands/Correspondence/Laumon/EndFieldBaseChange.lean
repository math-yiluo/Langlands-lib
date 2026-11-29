import Langlands.Correspondence.Laumon.TameCoverFibres
import Langlands.Correspondence.Laumon.CanonicalExtension

/-!
# Base change of the end fields and of `𝔾_m` along an extension of the constants

For a field extension `k → L` this module compares the punctured end traits, their geometric
generic points and their local monodromy over `k` and over `L`, as needed to pass from a finite
field to its algebraic closure in Laumon (1987), Lemme (2.2.2.1); compare Katz (1986), (1.1.2)
(tameness at `0` is geometric) and (1.1.4)–(1.1.5).

* `laurentSeriesMap`, `ratFuncMap`, `endFieldMap`: coefficientwise base change `k((t)) → L((t))`,
  `k(t) → L(t)`, and the induced map of the end fields (separable closures of `k(t)` in `k((t))`),
  sending `t` to `t` and the constants to the constants.
* `sepClosureMap`, `algClosureMap`: embeddings of separable closures and of their algebraic
  closures over a field embedding; `exists_sepClosureMap_comp_eq` restricts automorphisms
  (`AlgEquiv.restrictNormal`) and `algClosureMap_fieldGaloisLift` compares the extensions of
  compatible automorphisms to the algebraic closures.
* basic properties of the base change maps `lineBaseChange k L : 𝔸¹_L → 𝔸¹_k` and
  `gmBaseChange k L : 𝔾_m ⊗ L → 𝔾_m` of `Langlands.Correspondence.Laumon.CanonicalExtension`
  (coordinates, the structure maps); `puncturedEndToGm_comp_gmBaseChange` and
  `gmEndPoint_comp_gmBaseChange`
  compare the punctured end traits and the geometric points of the ends.
* `exists_fiber_specMap_comp_eq`: geometric fibres of finite étale covers do not change under an
  extension of separably closed fields.
* `mem_endWildInertia_of_comp` and `isTameCoverAt_pullback_gmBaseChange`: an element of the wild
  inertia over `L` restricts to an element of the wild inertia over `k`, so the base change of a
  cover tame at an end is tame at that end.
* `gmKummerCoverToPullback`: the morphism from the Kummer cover `u ^ n = x` over `L` to the base
  change of the Kummer cover over `k`, compatible with the roots and injective on fibres.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial Limits

namespace Langlands.Henniart.Laumon

section LaurentSeries

variable (k L : Type u) [Field k] [Field L] [Algebra k L]

/-- Coefficientwise base change `k((t)) → L((t))` of Laurent series. -/
def laurentSeriesMap : LaurentSeries k →+* LaurentSeries L where
  toFun x := x.map (algebraMap k L)
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' x y := HahnSeries.map_mul (algebraMap k L : k →ₙ+* L)
  map_zero' := by ext; simp
  map_add' x y := HahnSeries.map_add (algebraMap k L : k →+ L)

@[simp]
theorem laurentSeriesMap_coeff (x : LaurentSeries k) (n : ℤ) :
    (laurentSeriesMap k L x).coeff n = algebraMap k L (x.coeff n) :=
  rfl

/-- Base change `k(t) → L(t)` of rational functions. -/
def ratFuncMap : RatFunc k →+* RatFunc L :=
  RatFunc.liftRingHom ((algebraMap L[X] (RatFunc L)).comp (mapRingHom (algebraMap k L)))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      ((RatFunc.algebraMap_injective L).comp (map_injective _ (algebraMap k L).injective)))

theorem ratFuncMap_algebraMap (p : k[X]) :
    ratFuncMap k L (algebraMap k[X] (RatFunc k) p) = algebraMap L[X] (RatFunc L) (p.map (algebraMap k L)) :=
  RatFunc.liftRingHom_algebraMap _ _ _

/-- The base change of Laurent series extends that of rational functions. -/
theorem laurentSeriesMap_comp_algebraMap :
    (laurentSeriesMap k L).comp (algebraMap (RatFunc k) (LaurentSeries k)) =
      (algebraMap (RatFunc L) (LaurentSeries L)).comp (ratFuncMap k L) := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors k[X]) (Polynomial.ringHom_ext (fun a => ?_) ?_)
  · simp only [RingHom.comp_apply, ratFuncMap_algebraMap, Polynomial.map_C]
    rw [RatFunc.algebraMap_C, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
      ← RatFunc.algebraMap_eq_C, algebraMap_ratFunc_algebraMap, algebraMap_ratFunc_algebraMap,
      HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_C]
    ext n
    simp only [laurentSeriesMap_coeff, HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs <;> simp
  · simp only [RingHom.comp_apply, ratFuncMap_algebraMap, Polynomial.map_X]
    rw [RatFunc.algebraMap_X, RatFunc.algebraMap_X, algebraMap_ratFunc_X, algebraMap_ratFunc_X,
      HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_X]
    ext n
    simp only [laurentSeriesMap_coeff, HahnSeries.coeff_single]
    split_ifs <;> simp

/-- The base change of Laurent series sends the end field of `k` into the end field of `L`: an
element separable over `k(t)` is sent to an element separable over `L(t)`, a root of the image of
its minimal polynomial. -/
theorem laurentSeriesMap_mem_endField (x : endField k) :
    laurentSeriesMap k L x ∈ endField L := by
  have hx : (minpoly (RatFunc k) (x : LaurentSeries k)).Separable :=
    mem_separableClosure_iff.mp x.2
  rw [endField, mem_separableClosure_iff]
  have hroot : aeval (laurentSeriesMap k L x)
      ((minpoly (RatFunc k) (x : LaurentSeries k)).map (ratFuncMap k L)) = 0 := by
    rw [aeval_def, eval₂_map, ← laurentSeriesMap_comp_algebraMap, ← hom_eval₂, ← aeval_def,
      minpoly.aeval, map_zero]
  exact (Polynomial.Separable.map hx).of_dvd (minpoly.dvd _ _ hroot)

/-- The base change `endField k → endField L` of the end fields. -/
def endFieldMap : endField k →+* endField L :=
  ((laurentSeriesMap k L).comp (endField k).val.toRingHom).codRestrict (endField L)
    (laurentSeriesMap_mem_endField k L)

@[simp]
theorem endFieldMap_coe (x : endField k) :
    (endFieldMap k L x : LaurentSeries L) = laurentSeriesMap k L x :=
  rfl

/-- The base change of the end fields extends that of rational functions. -/
theorem endFieldMap_algebraMap (r : RatFunc k) :
    endFieldMap k L (algebraMap (RatFunc k) (endField k) r) =
      algebraMap (RatFunc L) (endField L) (ratFuncMap k L r) :=
  Subtype.ext (RingHom.congr_fun (laurentSeriesMap_comp_algebraMap k L) r)

/-- The base change of the end fields sends the uniformizer `t` to `t`. -/
theorem endFieldMap_endUniformizer (e : FourierEnd) :
    endFieldMap k L ((endUniformizer k e : endRing k) : endField k) =
      ((endUniformizer L e : endRing L) : endField L) := by
  change endFieldMap k L (algebraMap (RatFunc k) (endField k) RatFunc.X) =
    algebraMap (RatFunc L) (endField L) RatFunc.X
  rw [endFieldMap_algebraMap, ← RatFunc.algebraMap_X, ratFuncMap_algebraMap, Polynomial.map_X,
    RatFunc.algebraMap_X]

/-- The base change of the end fields sends the coordinate `t ^ ε` to `t ^ ε`. -/
theorem endFieldMap_endLineCoordinate (e : FourierEnd) :
    endFieldMap k L (endLineCoordinate k e) = endLineCoordinate L e := by
  rw [endLineCoordinate, endLineCoordinate, map_zpow₀, endFieldMap_endUniformizer]

/-- The base change of the end fields is compatible with the constants. -/
theorem endFieldMap_constant (c : k) :
    endFieldMap k L ((endRing k).subtype (endConstantHom k c)) =
      (endRing L).subtype (endConstantHom L (algebraMap k L c)) := by
  change endFieldMap k L (algebraMap (RatFunc k) (endField k) (algebraMap k (RatFunc k) c)) =
    algebraMap (RatFunc L) (endField L) (algebraMap L (RatFunc L) (algebraMap k L c))
  rw [endFieldMap_algebraMap, RatFunc.algebraMap_eq_C, RatFunc.algebraMap_eq_C,
    ← RatFunc.algebraMap_C, ratFuncMap_algebraMap, Polynomial.map_C, RatFunc.algebraMap_C]

end LaurentSeries

section Closures

variable {K₁ K₂ Ω₁ Ω₂ : Type u} [Field K₁] [Field K₂] [Field Ω₁] [Field Ω₂] [Algebra K₁ Ω₁]
  [Algebra K₂ Ω₂] [IsSepClosure K₁ Ω₁] [IsSepClosure K₂ Ω₂] (f : K₁ →+* K₂)

/-- An embedding of separable closures extending `f : K₁ → K₂`. -/
def sepClosureMap : Ω₁ →+* Ω₂ :=
  letI : Algebra K₁ Ω₂ := ((algebraMap K₂ Ω₂).comp f).toAlgebra
  haveI := IsSepClosure.sep_closed K₂ (K := Ω₂)
  (IsSepClosed.lift : Ω₁ →ₐ[K₁] Ω₂).toRingHom

theorem sepClosureMap_algebraMap (a : K₁) :
    sepClosureMap f (algebraMap K₁ Ω₁ a) = algebraMap K₂ Ω₂ (f a) := by
  let _ : Algebra K₁ Ω₂ := ((algebraMap K₂ Ω₂).comp f).toAlgebra
  have := IsSepClosure.sep_closed K₂ (K := Ω₂)
  exact (IsSepClosed.lift : Ω₁ →ₐ[K₁] Ω₂).commutes a

/-- An embedding of the algebraic closures of the separable closures extending
`sepClosureMap f`. -/
def algClosureMap : AlgebraicClosure Ω₁ →+* AlgebraicClosure Ω₂ :=
  letI : Algebra Ω₁ (AlgebraicClosure Ω₂) :=
    ((algebraMap Ω₂ (AlgebraicClosure Ω₂)).comp (sepClosureMap f)).toAlgebra
  (IsAlgClosed.lift : AlgebraicClosure Ω₁ →ₐ[Ω₁] AlgebraicClosure Ω₂).toRingHom

theorem algClosureMap_algebraMap (x : Ω₁) :
    algClosureMap f (algebraMap Ω₁ (AlgebraicClosure Ω₁) x) =
      algebraMap Ω₂ (AlgebraicClosure Ω₂) (sepClosureMap f x) := by
  let _ : Algebra Ω₁ (AlgebraicClosure Ω₂) :=
    ((algebraMap Ω₂ (AlgebraicClosure Ω₂)).comp (sepClosureMap f)).toAlgebra
  exact (IsAlgClosed.lift : AlgebraicClosure Ω₁ →ₐ[Ω₁] AlgebraicClosure Ω₂).commutes x

theorem algClosureMap_algebraMap_base (a : K₁) :
    algClosureMap f (algebraMap K₁ (AlgebraicClosure Ω₁) a) =
      algebraMap K₂ (AlgebraicClosure Ω₂) (f a) := by
  rw [IsScalarTower.algebraMap_apply K₁ Ω₁ (AlgebraicClosure Ω₁), algClosureMap_algebraMap,
    sepClosureMap_algebraMap, ← IsScalarTower.algebraMap_apply]

/-- Every automorphism of `Ω₂` over `K₂` restricts along `sepClosureMap f` to an automorphism of
`Ω₁` over `K₁`, `Ω₁` being normal over `K₁`. -/
theorem exists_sepClosureMap_comp_eq (σ' : Gal(Ω₂/K₂)) :
    ∃ σ : Gal(Ω₁/K₁), ∀ x, sepClosureMap f (σ x) = σ' (sepClosureMap f x) := by
  let _ : Algebra K₁ K₂ := f.toAlgebra
  let _ : Algebra K₁ Ω₂ := ((algebraMap K₂ Ω₂).comp f).toAlgebra
  let _ : Algebra Ω₁ Ω₂ := (sepClosureMap f).toAlgebra
  have : IsScalarTower K₁ K₂ Ω₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K₁ Ω₁ Ω₂ :=
    IsScalarTower.of_algebraMap_eq fun a => (sepClosureMap_algebraMap f a).symm
  have : Normal K₁ Ω₁ := IsGalois.to_normal (self := IsSepClosure.isGalois)
  exact ⟨(σ'.restrictScalars K₁).restrictNormal Ω₁, fun x =>
    AlgEquiv.restrictNormal_commutes (σ'.restrictScalars K₁) Ω₁ x⟩

/-- The extensions to the algebraic closures of compatible automorphisms are compatible. -/
theorem algClosureMap_fieldGaloisLift (σ : Gal(Ω₁/K₁)) (σ' : Gal(Ω₂/K₂))
    (h : ∀ x, sepClosureMap f (σ x) = σ' (sepClosureMap f x)) (z : AlgebraicClosure Ω₁) :
    algClosureMap f (fieldGaloisLift K₁ Ω₁ σ z) =
      fieldGaloisLift K₂ Ω₂ σ' (algClosureMap f z) := by
  have := IsSepClosure.sep_closed K₁ (K := Ω₁)
  have : IsPurelyInseparable Ω₁ (AlgebraicClosure Ω₁) :=
    Algebra.IsAlgebraic.isPurelyInseparable_of_isSepClosed
  have hext : ((algClosureMap f).comp (fieldGaloisLift K₁ Ω₁ σ : AlgebraicClosure Ω₁ →+*
        AlgebraicClosure Ω₁)).comp (algebraMap Ω₁ (AlgebraicClosure Ω₁)) =
      ((fieldGaloisLift K₂ Ω₂ σ' : AlgebraicClosure Ω₂ →+* AlgebraicClosure Ω₂).comp
        (algClosureMap f)).comp (algebraMap Ω₁ (AlgebraicClosure Ω₁)) := by
    ext x
    simp only [RingHom.comp_apply, RingHom.coe_coe, fieldGaloisLift_algebraMap,
      algClosureMap_algebraMap, h]
  exact RingHom.congr_fun (IsPurelyInseparable.injective_comp_algebraMap Ω₁
    (AlgebraicClosure Ω₁) (AlgebraicClosure Ω₂) hext) z

end Closures

section Line

variable (k L : Type u) [Field k] [Field L] [Algebra k L]

/-- The coordinate of the affine line pulls back along a punctured end trait to `t ^ ε`. -/
theorem puncturedEndToLine_appTop_lineCoordinate (e : FourierEnd) :
    (puncturedEndToLine k e).appTop (lineCoordinate k) =
      (Scheme.ΓSpecIso (.of (endField k))).inv (endLineCoordinate k e) := by
  rw [puncturedEndToLine, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    isoSpecPolynomial_inv_appTop_lineCoordinate, ← CommRingCat.comp_apply,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  simp

/-- A punctured end trait lies over `Spec k` through the constants. -/
theorem puncturedEndToLine_comp_over (e : FourierEnd) :
    puncturedEndToLine k e ≫ affineLine k ↘ Spec (.of k) =
      Spec.map (CommRingCat.ofHom ((endRing k).subtype.comp (endConstantHom k))) := by
  rw [puncturedEndToLine, Category.assoc, affineLine.isoSpecPolynomial_inv_over, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 2
  ext c
  simp

/-- The base change of the affine line pulls back the coordinate to the coordinate. -/
theorem lineBaseChange_appTop_lineCoordinate :
    (lineBaseChange k L).appTop (lineCoordinate k) = lineCoordinate L :=
  AffineSpace.map_appTop_coord _ _

/-- `𝔾_m` over `L` is the inverse image of `𝔾_m` over `k`. -/
theorem lineBaseChange_preimage_gmOpen : lineBaseChange k L ⁻¹ᵁ gmOpen k = gmOpen L := by
  rw [gmOpen, gmOpen, Scheme.preimage_basicOpen_top, lineBaseChange_appTop_lineCoordinate]

@[reassoc (attr := simp)]
theorem gmBaseChange_ι : gmBaseChange k L ≫ (gmOpen k).ι = (gmOpen L).ι ≫ lineBaseChange k L :=
  IsOpenImmersion.lift_fac _ _ _

/-- The base change of `𝔾_m` pulls back the coordinate to the coordinate. -/
theorem gmBaseChange_appTop_gmCoordinate :
    (gmBaseChange k L).appTop (gmCoordinate k) = gmCoordinate L := by
  rw [gmCoordinate, gmCoordinate, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    gmBaseChange_ι, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    lineBaseChange_appTop_lineCoordinate]

/-- The base change of `𝔾_m` lies over `Spec L → Spec k`. -/
theorem gmBaseChange_comp_gmStructure :
    gmBaseChange k L ≫ gmStructure k =
      gmStructure L ≫ Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
  rw [gmStructure, gmStructure, ← Category.assoc, gmBaseChange_ι, Category.assoc, lineBaseChange,
    AffineSpace.map_over, Category.assoc]

/-- **The punctured end traits and the base change of `𝔾_m`.** The square formed by the punctured
end traits at `e` over `k` and over `L`, the base change of the end fields and the base change of
`𝔾_m` commutes. -/
theorem puncturedEndToGm_comp_gmBaseChange (e : FourierEnd) :
    puncturedEndToGm L e ≫ gmBaseChange k L =
      Spec.map (CommRingCat.ofHom (endFieldMap k L)) ≫ puncturedEndToGm k e := by
  rw [← cancel_mono (gmOpen k).ι, Category.assoc, gmBaseChange_ι, ← Category.assoc,
    puncturedEndToGm, IsOpenImmersion.lift_fac, Category.assoc, puncturedEndToGm,
    IsOpenImmersion.lift_fac]
  apply AffineSpace.hom_ext
  · rw [Category.assoc, lineBaseChange, AffineSpace.map_over, ← Category.assoc,
      puncturedEndToLine_comp_over,
      Category.assoc, puncturedEndToLine_comp_over, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun c => (endFieldMap_constant k L c).symm
  · intro i
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply]
    change (puncturedEndToLine L e).appTop ((lineBaseChange k L).appTop (lineCoordinate k)) =
      (Spec.map (CommRingCat.ofHom (endFieldMap k L))).appTop
        ((puncturedEndToLine k e).appTop (lineCoordinate k))
    rw [lineBaseChange_appTop_lineCoordinate, puncturedEndToLine_appTop_lineCoordinate,
      puncturedEndToLine_appTop_lineCoordinate, ← CommRingCat.comp_apply,
      ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    exact congrArg _ (endFieldMap_endLineCoordinate k L e).symm

end Line

section Fixing

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- An automorphism fixing a set fixes the intermediate field it generates. -/
theorem AlgEquiv.eq_self_of_mem_adjoin (σ : E ≃ₐ[F] E) {S : Set E} (h : ∀ x ∈ S, σ x = x)
    {x : E} (hx : x ∈ IntermediateField.adjoin F S) : σ x = x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact σ.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

end Fixing

section FiberExtension

variable {Y : Scheme.{u}} {Ω₁ Ω₂ : Type u} [Field Ω₁] [IsSepClosed Ω₁] [Field Ω₂]

/-- **Geometric fibres do not change under an extension of separably closed fields.** Over a
geometric point `s : Spec Ω₁ → Y`, every point `Spec Ω₂ → E` of a finite étale `Y`-scheme lying
over `Spec Ω₂ → Spec Ω₁ → Y` comes from a point of the fibre at `s`: the fibre `E ×_Y Spec Ω₁` is
étale over the separably closed field `Ω₁`. -/
theorem exists_fiber_specMap_comp_eq (ψ : Ω₁ →+* Ω₂) (s : Spec (.of Ω₁) ⟶ Y) (E : Y.FiniteEtale)
    (y : Spec (.of Ω₂) ⟶ E.obj.left) (hy : y ≫ E.obj.hom = Spec.map (CommRingCat.ofHom ψ) ≫ s) :
    ∃ x : (Scheme.FiniteEtale.fiber s).obj E, Spec.map (CommRingCat.ofHom ψ) ≫ x.left = y := by
  let _ : Algebra Ω₁ Ω₂ := ψ.toAlgebra
  have : Etale E.obj.hom := E.obj.prop
  let X : (Spec (.of Ω₁)).Etale :=
    MorphismProperty.Over.mk ⊤ (pullback.snd E.obj.hom s) inferInstance
  let y' : Spec (.of Ω₂) ⟶ X.left := pullback.lift y (Spec.map (CommRingCat.ofHom ψ)) hy
  obtain ⟨z, hz⟩ := Scheme.exists_specAlgebraMap_comp_eq (K := Ω₁) (Ks := Ω₁) X y'
    (pullback.lift_snd _ _ _)
  have hz₂ : z ≫ pullback.snd E.obj.hom s = 𝟙 _ :=
    Scheme.specMap_comp_injective ψ _ ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.snd E.obj.hom s) hz).trans
        ((pullback.lift_snd _ _ _).trans (Category.comp_id _).symm)))
  exact ⟨Scheme.FiniteEtale.fiberMk s E (z ≫ pullback.fst _ _)
    ((Category.assoc _ _ _).trans ((congrArg (z ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) hz₂).trans (Category.id_comp _))))),
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _) hz).trans
      (pullback.lift_fst _ _ _))⟩

end FiberExtension

section EndClosures

variable (k L : Type u) [Field k] [Field L] [Algebra k L]

/-- The embedding of separable generic closures over the base change of the end fields. -/
abbrev endClosureMap : endGenericClosure k →+* endGenericClosure L :=
  sepClosureMap (Ω₁ := endGenericClosure k) (Ω₂ := endGenericClosure L) (endFieldMap k L)

/-- The embedding of the algebraic closures of the separable generic closures. -/
abbrev endAlgClosureMap :
    AlgebraicClosure (endGenericClosure k) →+* AlgebraicClosure (endGenericClosure L) :=
  algClosureMap (Ω₁ := endGenericClosure k) (Ω₂ := endGenericClosure L) (endFieldMap k L)

/-- The embedding of the algebraic closures extends the base change of the end fields. -/
theorem endAlgClosureMap_algebraMap (a : endField k) :
    endAlgClosureMap k L (algebraMap (endField k) (AlgebraicClosure (endGenericClosure k)) a) =
      algebraMap (endField L) (AlgebraicClosure (endGenericClosure L)) (endFieldMap k L a) :=
  algClosureMap_algebraMap_base (Ω₁ := endGenericClosure k) (Ω₂ := endGenericClosure L)
    (endFieldMap k L) a

/-- **The geometric points of the ends and the base change of `𝔾_m`.** -/
theorem gmEndPoint_comp_gmBaseChange (e : FourierEnd) :
    gmEndPoint L e ≫ gmBaseChange k L =
      Spec.map (CommRingCat.ofHom (endAlgClosureMap k L)) ≫ gmEndPoint k e := by
  have h : Scheme.specAlgebraMap (endField L) (AlgebraicClosure (endGenericClosure L)) ≫
      Spec.map (CommRingCat.ofHom (endFieldMap k L)) =
      Spec.map (CommRingCat.ofHom (endAlgClosureMap k L)) ≫
        Scheme.specAlgebraMap (endField k) (AlgebraicClosure (endGenericClosure k)) := by
    rw [Scheme.specAlgebraMap, Scheme.specAlgebraMap, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun a => (endAlgClosureMap_algebraMap k L a).symm
  calc gmEndPoint L e ≫ gmBaseChange k L
      = Scheme.specAlgebraMap (endField L) (AlgebraicClosure (endGenericClosure L)) ≫
          (puncturedEndToGm L e ≫ gmBaseChange k L) := by
        rw [gmEndPoint, fieldGeometricPoint_eq_specAlgebraMap, Category.assoc]
    _ = Spec.map (CommRingCat.ofHom (endAlgClosureMap k L)) ≫ gmEndPoint k e := by
        rw [puncturedEndToGm_comp_gmBaseChange, ← Category.assoc, h, Category.assoc, gmEndPoint,
          fieldGeometricPoint_eq_specAlgebraMap]

/-- The embedding of separable generic closures is compatible with the constants. -/
theorem endClosureMap_constant (c : k) :
    endClosureMap k L (algebraMap (endField k) (endGenericClosure k)
        ((endRing k).subtype (endConstantHom k c))) =
      algebraMap (endField L) (endGenericClosure L)
        ((endRing L).subtype (endConstantHom L (algebraMap k L c))) := by
  rw [sepClosureMap_algebraMap, endFieldMap_constant]

/-- The embedding of separable generic closures sends constants to constants. -/
theorem endClosureMap_mem_endConstants (c : endGenericClosure k) (hc : c ∈ endConstants k) :
    endClosureMap k L c ∈ endConstants L := by
  let _ : Algebra k (endGenericClosure k) := endClosureConstantAlgebra k
  let _ : Algebra L (endGenericClosure L) := endClosureConstantAlgebra L
  obtain ⟨p, hp, hpc⟩ : IsIntegral k c := hc
  change IsIntegral L (endClosureMap k L c)
  refine ⟨p.map (algebraMap k L), hp.map _, ?_⟩
  have hcomp : (algebraMap L (endGenericClosure L)).comp (algebraMap k L) =
      (endClosureMap k L).comp (algebraMap k (endGenericClosure k)) :=
    RingHom.ext fun a => (endClosureMap_constant k L a).symm
  rw [eval₂_map, hcomp, ← hom_eval₂, hpc, map_zero]

/-- The embedding of separable generic closures sends the roots of `t` to roots of `t`. -/
theorem endClosureMap_pow_eq {N : ℕ} (ϖ : endGenericClosure k)
    (h : ϖ ^ N = algebraMap (endField k) (endGenericClosure k)
      ((endUniformizer k .zero : endRing k) : endField k)) :
    endClosureMap k L ϖ ^ N = algebraMap (endField L) (endGenericClosure L)
      ((endUniformizer L .zero : endRing L) : endField L) := by
  rw [← map_pow, h, sepClosureMap_algebraMap, endFieldMap_endUniformizer]

/-- **Restriction of wild inertia.** If an automorphism `σ` of the separable generic closure over
`k` is compatible, through `endClosureMap`, with an element `σ'` of the wild inertia over `L`, then
`σ` lies in the wild inertia over `k`: it fixes the constants and the roots of `t` of order prime
to the characteristic, whose images are fixed by `σ'`. -/
theorem mem_endWildInertia_of_comp (σ : Gal(endGenericClosure k/endField k))
    (σ' : Gal(endGenericClosure L/endField L))
    (h : ∀ x, endClosureMap k L (σ x) = σ' (endClosureMap k L x))
    (hσ' : σ' ∈ endWildInertia L) : σ ∈ endWildInertia k := by
  have hfix := (IntermediateField.mem_fixingSubgroup_iff (endTameField L) σ').mp hσ'
  have key : ∀ x, endClosureMap k L x ∈ endTameField L → σ x = x := fun x hx =>
    (endClosureMap k L).injective ((h x).trans (hfix _ hx))
  rw [endWildInertia, IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  refine AlgEquiv.eq_self_of_mem_adjoin σ ?_ hz
  rintro y (hy | ⟨N, hN, hpN, hyN⟩)
  · exact key y (IntermediateField.subset_adjoin _ _
      (Or.inl (endClosureMap_mem_endConstants k L y hy)))
  · refine key y (IntermediateField.subset_adjoin _ _ (Or.inr ⟨N, hN, ?_,
      endClosureMap_pow_eq k L y hyN⟩))
    rwa [← Algebra.ringChar_eq k L]

/-- The spectra of compatible automorphisms of the algebraic closures commute with the spectrum of
`endAlgClosureMap`. -/
theorem endGaloisSpec_comp_specMap (σ : Gal(endGenericClosure k/endField k))
    (σ' : Gal(endGenericClosure L/endField L))
    (h : ∀ x, endClosureMap k L (σ x) = σ' (endClosureMap k L x)) :
    endGaloisSpec L σ' ≫ Spec.map (CommRingCat.ofHom (endAlgClosureMap k L)) =
      Spec.map (CommRingCat.ofHom (endAlgClosureMap k L)) ≫ endGaloisSpec k σ := by
  rw [endGaloisSpec, endGaloisSpec, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun z => (algClosureMap_fieldGaloisLift (endFieldMap k L) σ σ' h z).symm

/-- **Tameness and base change of the constants.** If a finite étale cover `E` of `𝔾_m` over `k`
is tame at the end `e`, so is its base change to `𝔾_m` over `L`: an element of the wild inertia
over `L` restricts to an element of the wild inertia over `k`, and the points of the fibre of the
base change come from points of the fibre of `E` (`exists_fiber_specMap_comp_eq`). -/
theorem isTameCoverAt_pullback_gmBaseChange (e : FourierEnd)
    (E : (gmOpen k : Scheme.{u}).FiniteEtale) (hE : IsTameCoverAt k e E) :
    IsTameCoverAt L e ((Scheme.FiniteEtale.pullback (gmBaseChange k L)).obj E) := by
  intro σ' hσ' x
  obtain ⟨σ, hσ⟩ := exists_sepClosureMap_comp_eq (Ω₁ := endGenericClosure k)
    (Ω₂ := endGenericClosure L) (endFieldMap k L) σ'
  have hW : σ ∈ endWildInertia k := mem_endWildInertia_of_comp k L σ σ' hσ hσ'
  apply Scheme.FiniteEtale.fiber_ext
  refine (gmLocalMonodromy_smul_left L e σ' _ x).trans ?_
  have hsnd : x.left ≫ pullback.snd E.obj.hom (gmBaseChange k L) = gmEndPoint L e :=
    Scheme.FiniteEtale.fiber_left_comp _ x
  set y := x.left ≫ pullback.fst E.obj.hom (gmBaseChange k L) with hy_def
  have hy : y ≫ E.obj.hom =
      Spec.map (CommRingCat.ofHom (endAlgClosureMap k L)) ≫ gmEndPoint k e :=
    (Category.assoc _ _ _).trans ((congrArg (x.left ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ gmBaseChange k L) hsnd).trans
        (gmEndPoint_comp_gmBaseChange k L e))))
  obtain ⟨x₀, hx₀⟩ := exists_fiber_specMap_comp_eq (endAlgClosureMap k L) (gmEndPoint k e) E y hy
  have hfix : endGaloisSpec k σ ≫ x₀.left = x₀.left :=
    (gmLocalMonodromy_smul_left k e σ E x₀).symm.trans (congrArg Over.Hom.left (hE σ hW x₀))
  apply pullback.hom_ext
  · have h1 : endGaloisSpec L σ' ≫ Spec.map (CommRingCat.ofHom (endAlgClosureMap k L)) ≫
        x₀.left = Spec.map (CommRingCat.ofHom (endAlgClosureMap k L)) ≫ x₀.left :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x₀.left)
        (endGaloisSpec_comp_specMap k L σ σ' hσ)).trans ((Category.assoc _ _ _).trans
          (congrArg (Spec.map (CommRingCat.ofHom (endAlgClosureMap k L)) ≫ ·) hfix)))
    exact (Category.assoc _ _ _).trans ((congrArg (endGaloisSpec L σ' ≫ ·) hx₀.symm).trans
      (h1.trans hx₀))
  · exact (Category.assoc _ _ _).trans ((congrArg (endGaloisSpec L σ' ≫ ·) hsnd).trans
      ((endGaloisSpec_comp_gmEndPoint L e σ').trans hsnd.symm))

end EndClosures

section KummerBaseChange

variable (k L : Type u) [Field k] [Field L] [Algebra k L] (n : ℕ) [NeZero n]
  (hn : ¬ ringChar k ∣ n)

omit [NeZero n] in
include hn in
/-- An integer prime to the characteristic of `k` is prime to that of `L`. -/
theorem not_ringChar_dvd_of_algebra : ¬ ringChar L ∣ n := by
  rwa [← Algebra.ringChar_eq k L]

/-- The map `Γ(𝔾_m)[u]/(u ^ n - x) → Γ(𝔾_m ⊗ L)[u]/(u ^ n - x)` of Kummer algebras over the base
change of `𝔾_m`, `u ↦ u`. -/
def kummerAlgebraBaseChange :
    Scheme.KummerAlgebra (gmOpen k) n (gmCoordinate k) →+*
      Scheme.KummerAlgebra (gmOpen L) n (gmCoordinate L) :=
  AdjoinRoot.map (gmBaseChange k L).appTop.hom _ _ (by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    exact dvd_of_eq (by rw [← gmBaseChange_appTop_gmCoordinate k L]))

omit [NeZero n] in
theorem kummerAlgebraBaseChange_root :
    kummerAlgebraBaseChange k L n (AdjoinRoot.root _) = AdjoinRoot.root _ :=
  AdjoinRoot.map_root _ _ _ _

omit [NeZero n] in
theorem kummerAlgebraBaseChange_comp_algebraMap :
    (kummerAlgebraBaseChange k L n).comp
        (algebraMap Γ(gmOpen k, ⊤) (Scheme.KummerAlgebra (gmOpen k) n (gmCoordinate k))) =
      (algebraMap Γ(gmOpen L, ⊤) (Scheme.KummerAlgebra (gmOpen L) n (gmCoordinate L))).comp
        (gmBaseChange k L).appTop.hom :=
  RingHom.ext fun r => by
    simp [kummerAlgebraBaseChange, AdjoinRoot.algebraMap_eq]

/-- The map of Kummer covers over the base change of `𝔾_m`. -/
def kummerCoverBaseChange :
    (gmOpen L : Scheme.{u}).kummerCover n (gmCoordinate L) ⟶
      (gmOpen k : Scheme.{u}).kummerCover n (gmCoordinate k) :=
  pullback.lift (pullback.fst _ _ ≫ gmBaseChange k L)
    (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (kummerAlgebraBaseChange k L n))) (by
      rw [Category.assoc, Scheme.toSpecΓ_naturality, ← Category.assoc, pullback.condition,
        Category.assoc, Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
      congr 2
      ext r
      exact (RingHom.congr_fun (kummerAlgebraBaseChange_comp_algebraMap k L n) r).symm)

/-- **The Kummer covers and the base change of `𝔾_m`.** The morphism from the Kummer cover
`u ^ n = x` over `L` to the base change of the Kummer cover over `k`. -/
def gmKummerCoverToPullback :
    gmKummerCover L n (not_ringChar_dvd_of_algebra k L n hn) ⟶
      (Scheme.FiniteEtale.pullback (gmBaseChange k L)).obj (gmKummerCover k n hn) :=
  ObjectProperty.homMk (MorphismProperty.Over.homMk
    (pullback.lift (kummerCoverBaseChange k L n) (pullback.fst _ _)
      (pullback.lift_fst _ _ _))
    (pullback.lift_snd _ _ _))

variable {k L n hn}

/-- The roots attached to a point of the fibre of the Kummer cover over `L` and to its image in
the fibre of the Kummer cover over `k` agree. -/
theorem kummerRoot_gmKummerCoverToPullback {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (t : Spec (.of Ω) ⟶ gmOpen L)
    (x : (Scheme.FiniteEtale.fiber t).obj (gmKummerCover L n (not_ringChar_dvd_of_algebra k L n hn))) :
    kummerRoot (gmNatCast_isUnit k hn) (gmCoordinate_isUnit k) (t ≫ gmBaseChange k L)
        ((Scheme.FiniteEtale.pullbackFiberIso (gmBaseChange k L) t).hom.app _
          ((Scheme.FiniteEtale.fiber t).map (gmKummerCoverToPullback k L n hn) x)) =
      kummerRoot (gmNatCast_isUnit L (not_ringChar_dvd_of_algebra k L n hn))
        (gmCoordinate_isUnit L) t x := by
  have h : x.left ≫ kummerCoverBaseChange k L n ≫ pullback.snd _ _ =
      (x.left ≫ pullback.snd _ _) ≫ Spec.map (CommRingCat.ofHom (kummerAlgebraBaseChange k L n)) :=
    (congrArg (x.left ≫ ·) (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _).symm
  have h2 : Spec.preimage ((x.left ≫ pullback.snd _ _) ≫
      Spec.map (CommRingCat.ofHom (kummerAlgebraBaseChange k L n))) =
      CommRingCat.ofHom (kummerAlgebraBaseChange k L n) ≫ Spec.preimage (x.left ≫ pullback.snd _ _) := by
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage]
  have hmor : ((x.left ≫ pullback.lift (kummerCoverBaseChange k L n) (pullback.fst _ _)
      (pullback.lift_fst _ _ _)) ≫ pullback.fst _ _) ≫ pullback.snd _ _ =
      (x.left ≫ pullback.snd _ _) ≫ Spec.map (CommRingCat.ofHom (kummerAlgebraBaseChange k L n)) :=
    (congrArg (· ≫ pullback.snd _ _) ((Category.assoc _ _ _).trans
      (congrArg (x.left ≫ ·) (pullback.lift_fst _ _ _)))).trans ((Category.assoc _ _ _).trans h)
  exact (congrArg (fun φ => (Spec.preimage φ).hom (AdjoinRoot.root _)) hmor).trans
    ((congrArg (fun ψ => ψ.hom (AdjoinRoot.root _)) h2).trans
      (congrArg (Spec.preimage (x.left ≫ pullback.snd _ _)).hom
        (kummerAlgebraBaseChange_root k L n)))

/-- The map of fibres induced by `gmKummerCoverToPullback` is injective. -/
theorem fiber_map_gmKummerCoverToPullback_injective {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (t : Spec (.of Ω) ⟶ gmOpen L) :
    Function.Injective ((Scheme.FiniteEtale.fiber t).map (gmKummerCoverToPullback k L n hn)) := by
  intro x y hxy
  apply kummerRoot_injective (gmNatCast_isUnit L (not_ringChar_dvd_of_algebra k L n hn))
    (gmCoordinate_isUnit L) t
  rw [← kummerRoot_gmKummerCoverToPullback (k := k) (hn := hn) t x,
    ← kummerRoot_gmKummerCoverToPullback (k := k) (hn := hn) t y, hxy]

end KummerBaseChange

end Langlands.Henniart.Laumon
