import Langlands.MathlibBase
import WeilConjectures.Mathlib.Algebra.Category.Ring.Constructions
import WeilConjectures.RingTheory.AdjoinRootBaseChangePushout
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Polynomial.Quotient

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial

namespace Langlands.Henniart.Laumon

section PolynomialZero

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The vanishing scheme of a polynomial on the affine line over `Spec R`. -/
abbrev polynomialZeroScheme (F : R[X]) : Scheme.{u} :=
  Spec (.of (AdjoinRoot F))

/-- The inclusion of the vanishing scheme in the affine line. -/
def polynomialZeroInclusion (F : R[X]) :
    polynomialZeroScheme F ⟶ Spec (.of R[X]) :=
  Spec.map (CommRingCat.ofHom (AdjoinRoot.mk F))

instance (F : R[X]) : IsClosedImmersion (polynomialZeroInclusion F) :=
  IsClosedImmersion.spec_of_surjective _ (AdjoinRoot.mk_surjective (g := F))

/-- The structural map of the vanishing scheme to the parameter scheme. -/
def polynomialZeroProjection (F : R[X]) :
    polynomialZeroScheme F ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (AdjoinRoot.of F))

/-- The map of affine lines obtained by evaluating the variable at `F`. -/
def polynomialMorphism (α : S →+* R) (F : R[X]) :
    Spec (.of R[X]) ⟶ Spec (.of S[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (Polynomial.C.comp α) F))

/-- The structure map from the affine line indexed by one polynomial variable. -/
def polynomialProjection (R : Type u) [CommRing R] :
    Spec (.of R[X]) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

theorem polynomialZeroInclusion_comp_projection (F : R[X]) :
    polynomialZeroInclusion F ≫ polynomialProjection R = polynomialZeroProjection F := by
  rw [polynomialZeroInclusion, polynomialProjection, polynomialZeroProjection, ← Spec.map_comp]
  rfl

/-- A monic polynomial has a finite vanishing scheme over its coefficient ring. -/
theorem isFinite_polynomialZeroProjection {F : R[X]} (hF : F.Monic) :
    IsFinite (polynomialZeroProjection F) := by
  rw [polynomialZeroProjection, IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr hF.finite_adjoinRoot

private theorem isPushout_polynomial_zero (α : S →+* R) (F : R[X]) :
    IsPushout (CommRingCat.ofHom (Polynomial.evalRingHom (0 : S)))
      (CommRingCat.ofHom (Polynomial.eval₂RingHom (Polynomial.C.comp α) F))
      (CommRingCat.ofHom ((AdjoinRoot.of F).comp α)) (CommRingCat.ofHom (AdjoinRoot.mk F)) := by
  let ψ := CommRingCat.ofHom (Polynomial.eval₂RingHom (Polynomial.C.comp α) F)
  let K : Ideal S[X] := Ideal.span {X - C 0}
  have hK : K.map ψ.hom = Ideal.span {F} := by
    dsimp only [K]
    rw [Ideal.map_span, Set.image_singleton]
    congr 1
    simp [ψ]
  let e := (Polynomial.quotientSpanXSubCAlgEquiv (0 : S)).toRingEquiv.toCommRingCatIso
  refine (CommRingCat.isPushout_quotient_of_map_eq ψ K hK).of_iso'
    (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · apply (cancel_mono e.hom).mp
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    simp [e, K, Polynomial.quotientSpanXSubCAlgEquiv_mk]
  · simp [ψ]
  · ext x
    change (Ideal.quotientMap _ ψ.hom (hK ▸ Ideal.le_comap_map))
        (Ideal.Quotient.mk K (Polynomial.C x)) =
      AdjoinRoot.of F (α x)
    rw [Ideal.quotientMap_mk]
    simp only [ψ, CommRingCat.hom_ofHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      RingHom.comp_apply]
    rfl
  · change CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {F})) =
      CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {F})) ≫
        𝟙 (CommRingCat.of (R[X] ⧸ Ideal.span {F}))
    exact (Category.comp_id _).symm

/-- The vanishing scheme is the pullback of the origin under the polynomial morphism. -/
theorem isPullback_polynomialZero (α : S →+* R) (F : R[X]) :
    IsPullback (polynomialZeroInclusion F)
      (Spec.map (CommRingCat.ofHom ((AdjoinRoot.of F).comp α)))
      (polynomialMorphism α F) (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : S)))) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_polynomial_zero α F)).flip

/-- The map of vanishing schemes induced by a change of coefficients. -/
def polynomialZeroMap (α : R →+* S) (F : R[X]) :
    polynomialZeroScheme (F.map α) ⟶ polynomialZeroScheme F :=
  Spec.map (CommRingCat.ofHom (AdjoinRoot.map α F (F.map α) dvd_rfl))

/-- Taking the vanishing scheme commutes with changing the coefficients. -/
theorem isPullback_polynomialZeroMap (α : R →+* S) (F : R[X]) :
    IsPullback (polynomialZeroMap α F) (polynomialZeroProjection (F.map α))
      (polynomialZeroProjection F) (Spec.map (CommRingCat.ofHom α)) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_adjoinRoot_map α F)).flip

/-- The map of affine lines induced by changing the coefficient ring. -/
def polynomialLineMap (α : R →+* S) : Spec (.of S[X]) ⟶ Spec (.of R[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom α))

/-- The affine line over the new base ring is the base change of the original line. -/
theorem isPullback_polynomialLineMap (α : R →+* S) :
    IsPullback (polynomialLineMap α) (polynomialProjection S)
      (polynomialProjection R) (Spec.map (CommRingCat.ofHom α)) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.coequifibered_polynomialC (CommRingCat.ofHom α))).flip

/-- Base change of the polynomial zero inclusion along the affine-line map. -/
theorem isPullback_polynomialZeroInclusion (α : R →+* S) (F : R[X]) :
    IsPullback (polynomialZeroMap α F) (polynomialZeroInclusion (F.map α))
      (polynomialZeroInclusion F) (polynomialLineMap α) := by
  apply IsPullback.of_bot (t := isPullback_polynomialLineMap α)
  · rw [polynomialZeroInclusion_comp_projection, polynomialZeroInclusion_comp_projection]
    exact isPullback_polynomialZeroMap α F
  · unfold polynomialZeroMap polynomialZeroInclusion polynomialLineMap
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro r
      simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
        Polynomial.coe_mapRingHom, Polynomial.map_C, AdjoinRoot.mk_C] using
        (AdjoinRoot.map_of α F (F.map α) dvd_rfl r)
    · simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
        Polynomial.coe_mapRingHom, Polynomial.map_X, AdjoinRoot.mk_X] using
        (AdjoinRoot.map_root α F (F.map α) dvd_rfl)

end PolynomialZero

section Family

variable {k : Type u} [Field k] {m : ℕ}

/-- A monic polynomial in the outer variable with roots `a i` times the inner variable. -/
def movingRootPolynomial (a : Fin m → k) : Polynomial (Polynomial k) :=
  ∏ i, (X - C (C (a i) * X))

theorem movingRootPolynomial_monic (a : Fin m → k) :
    (movingRootPolynomial a).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

theorem movingRootPolynomial_map_zero (a : Fin m → k) :
    (movingRootPolynomial a).map (Polynomial.evalRingHom 0) = (X : k[X]) ^ m := by
  rw [movingRootPolynomial, Polynomial.map_prod]
  simp [Polynomial.map_sub]

theorem movingRootPolynomial_map_one (a : Fin m → k) :
    (movingRootPolynomial a).map (Polynomial.evalRingHom 1) = ∏ i, (X - C (a i)) := by
  rw [movingRootPolynomial, Polynomial.map_prod]
  simp [Polynomial.map_sub]

/-- Evaluation at distinct roots identifies the coordinate ring of the split fibre with
the product of the residue fields. -/
def splitRootRingEquiv (a : Fin m → k) (ha : Function.Injective a) :
    AdjoinRoot (∏ i, (X - C (a i))) ≃+* (Fin m → k) := by
  let K : Fin m → Ideal k[X] := fun i ↦ Ideal.span {X - C (a i)}
  have hc : ∀ i j, i ≠ j → IsCoprime (X - C (a i)) (X - C (a j)) :=
    fun _ _ h ↦ pairwise_coprime_X_sub_C ha h
  have hK : (⨅ i, K i) = Ideal.span {∏ i, (X - C (a i))} :=
    Ideal.iInf_span_singleton hc
  have hp : Pairwise fun i j ↦ IsCoprime (K i) (K j) := fun i j h ↦
    Ideal.isCoprime_iff_sup_eq.mpr ((Ideal.sup_eq_top_iff_isCoprime _ _).mpr (hc i j h))
  exact (Ideal.quotientEquivAlgOfEq k hK.symm).toRingEquiv.trans
    ((Ideal.quotientInfRingEquivPiQuotient K hp).trans
      (RingEquiv.piCongrRight fun i ↦ (Polynomial.quotientSpanXSubCAlgEquiv (a i)).toRingEquiv))

theorem splitRootRingEquiv_mk (a : Fin m → k) (ha : Function.Injective a) (f : k[X])
    (i : Fin m) :
    splitRootRingEquiv a ha (AdjoinRoot.mk _ f) i = f.eval (a i) :=
  rfl

/-- The point component corresponding to a root of a product of distinct linear factors. -/
def splitRootComponent (a : Fin m → k) (ha : Function.Injective a) (i : Fin m) :
    Spec (.of k) ⟶ polynomialZeroScheme (∏ j, (X - C (a j))) :=
  Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Fin m ↦ k) i)) ≫
    Spec.map (splitRootRingEquiv a ha).toCommRingCatIso.hom

private def splitRootPointEquiv (a : Fin m → k) (ha : Function.Injective a) :
    (Σ _ : Fin m, Spec (.of k)) ≃ polynomialZeroScheme (∏ j, (X - C (a j))) :=
  (Equiv.ofBijective _ (PrimeSpectrum.sigmaToPi_bijective fun _ : Fin m ↦ k)).trans
    (PrimeSpectrum.comapEquiv (splitRootRingEquiv a ha)).symm.toEquiv

/-- Different factors of the split fibre give disjoint point components. -/
theorem splitRootComponent_disjoint (a : Fin m → k) (ha : Function.Injective a) :
    Pairwise fun i j ↦ Disjoint (Set.range (splitRootComponent a ha i).base)
      (Set.range (splitRootComponent a ha j).base) := by
  intro i j hij
  apply Set.disjoint_iff_forall_ne.mpr
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
  have h : (⟨i, x⟩ : Σ _ : Fin m, Spec (.of k)) = ⟨j, y⟩ :=
    (splitRootPointEquiv a ha).injective hxy
  exact hij (congrArg Sigma.fst h)

/-- The point components cover the vanishing scheme of the split polynomial. -/
theorem splitRootComponent_cover (a : Fin m → k) (ha : Function.Injective a) :
    ⋃ i, Set.range (splitRootComponent a ha i).base = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
  obtain ⟨⟨i, y⟩, h⟩ := (splitRootPointEquiv a ha).surjective x
  exact ⟨i, y, h⟩

instance isIso_splitRootRingEquiv_spec (a : Fin m → k) (ha : Function.Injective a) :
    IsIso (Spec.map (splitRootRingEquiv a ha).toCommRingCatIso.hom) :=
  (Scheme.Spec.mapIso (splitRootRingEquiv a ha).toCommRingCatIso.op).isIso_hom

/-- In the ambient affine line, the component inclusion is evaluation at its root. -/
theorem splitRootComponent_comp_inclusion (a : Fin m → k) (ha : Function.Injective a)
    (i : Fin m) :
    splitRootComponent a ha i ≫ polynomialZeroInclusion (∏ j, (X - C (a j))) =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (a i))) := by
  unfold splitRootComponent polynomialZeroInclusion
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1

end Family

end Langlands.Henniart.Laumon
