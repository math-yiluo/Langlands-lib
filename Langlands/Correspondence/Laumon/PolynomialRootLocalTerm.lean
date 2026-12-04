import Langlands.Correspondence.Laumon.PolynomialRootComponent
import Langlands.Correspondence.Laumon.PolynomialSupportSection
import Langlands.Correspondence.Laumon.RelativeClassOpenRestriction

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Polynomial
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k]
local notation "Z" f => affineSchemeOver k (AdjoinRoot f)

section Component

variable {R : Type u} [CommRing R] [Algebra k R]

private def rootComponentOver (F : R[X]) (a : R) (h : F.eval a = 0) :
    affineSchemeOver k R ⟶ Z F :=
  Over.homMk (polynomialRootComponent F a h) <| by
    change polynomialRootComponent F a h ≫ (Z F).hom = (affineSchemeOver k R).hom
    rw [← Over.w (polynomialFamilyProjection (k := k) F), polynomialFamilyProjection_left,
      ← Category.assoc, polynomialRootComponent_comp_projection, Category.id_comp]

private theorem rootComponentOver_comp_projection (F : R[X]) (a : R) (h : F.eval a = 0) :
    rootComponentOver (k := k) F a h ≫ polynomialFamilyProjection F = 𝟙 _ := by
  ext1
  change polynomialRootComponent F a h ≫ (polynomialFamilyProjection (k := k) F).left = 𝟙 _
  rw [polynomialFamilyProjection_left, polynomialRootComponent_comp_projection]

/-- The point component of a polynomial zero scheme given by a root in `k`. -/
def polynomialRootPointComponentOver (f : k[X]) (a : k) (h : f.eval a = 0) :
    point k ⟶ Z f :=
  Over.homMk (polynomialRootComponent f a h) <| by
    change (rootComponentOver (k := k) f a h).left ≫ (Z f).hom = (point k).hom
    rw [Over.w (rootComponentOver (k := k) f a h)]
    change Spec.map (CommRingCat.ofHom (RingHom.id k)) = 𝟙 _
    rw [CommRingCat.ofHom_id, Spec.map_id]

instance (f : k[X]) (a : k) (h : f.eval a = 0) :
    IsClosedImmersion (polynomialRootPointComponentOver f a h).left :=
  inferInstanceAs (IsClosedImmersion (polynomialRootComponent f a h))

private theorem eval_X_sub_C_self (a : k) : (X - C a : k[X]).eval a = 0 := by
  simp

private theorem eval_X_sub_C_mul_self (a : k) (G : k[X]) : ((X - C a) * G).eval a = 0 := by
  simp

private theorem rootPointComponent_mul_open (a : k) (G : k[X]) (h : IsUnit (G.eval a)) :
    IsOpenImmersion (polynomialRootPointComponentOver ((X - C a) * G) a (eval_X_sub_C_mul_self a G)).left :=
  isOpenImmersion_polynomialRootComponent_mul a G h

private theorem eval_map_algHom_eq_zero (F : R[X]) (a : R) (h : F.eval a = 0) (b : R →ₐ[k] k) :
    (F.map b.toRingHom).eval (b a) = 0 := by
  have h' := Polynomial.eval₂_hom (p := F) b.toRingHom a
  rw [h, map_zero] at h'
  rw [Polynomial.eval_map]
  exact h'

private theorem rootComponentOver_fibre (F : R[X]) (a : R) (h : F.eval a = 0) (b : R →ₐ[k] k) :
    IsPullback (affineAlgebraPoint b)
      (polynomialRootPointComponentOver (F.map b.toRingHom) (b a) (eval_map_algHom_eq_zero F a h b))
      (rootComponentOver F a h) (polynomialFamilyFibreInclusion b F) :=
  IsPullback.of_map_of_faithful (Over.forget _)
    (isPullback_polynomialRootComponent b.toRingHom F a h)

private theorem rootComponentOver_fibre_open (F : R[X]) (a : R) (h : F.eval a = 0)
    (b : R →ₐ[k] k) [IsOpenImmersion (rootComponentOver (k := k) F a h).left] :
    IsOpenImmersion
      (polynomialRootPointComponentOver (F.map b.toRingHom) (b a) (eval_map_algHom_eq_zero F a h b)).left :=
  MorphismProperty.of_isPullback ((rootComponentOver_fibre F a h b).map (Over.forget _))
    (show IsOpenImmersion (rootComponentOver (k := k) F a h).left from inferInstance)

private theorem rootComponentOver_structure_fibre (F : R[X]) (a : R) (h : F.eval a = 0)
    (b : R →ₐ[k] k) :
    IsPullback (affineAlgebraPoint b) (toPoint (point k))
      (rootComponentOver F a h ≫ polynomialFamilyProjection F) (affineAlgebraPoint b) := by
  rw [rootComponentOver_comp_projection, toPoint_ext (toPoint (point k)) (𝟙 _)]
  exact IsPullback.of_vert_isIso ⟨by simp⟩

end Component

variable (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]

section FibreTerms

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
  (F : R[X]) (a : R) (h : F.eval a = 0)
  [IsOpenImmersion (rootComponentOver (k := k) F a h).left]

private theorem relativeRootFibre_integral (b : R →ₐ[k] k)
    [IsOpenImmersion (polynomialRootPointComponentOver (F.map b.toRingHom) (b a) (eval_map_algHom_eq_zero F a h b)).left] :
    (relativeFibreSection ℓ (rootComponentOver_structure_fibre F a h b)
      (restrictRelativeClass ℓ (rootComponentOver F a h) (polynomialFamilyProjection F)
        (polynomialFamilyRelativeClass ℓ F))).integral =
      (polynomialZeroSection ℓ (F.map b.toRingHom)).localTerm
        (polynomialRootPointComponentOver (F.map b.toRingHom) (b a) (eval_map_algHom_eq_zero F a h b)) := by
  rw [relativeFibreSection_restrictOpen ℓ (polynomialFamilyFibreSquare b F)
    (rootComponentOver_fibre F a h b), polynomialFamilyRelativeClass_specialize]
  rfl

end FibreTerms

private theorem polynomialRootPointLocalTerm_congr {f f' : k[X]} {a a' : k}
    (hf : f = f') (ha : a = a') (h : f.eval a = 0) (h' : f'.eval a' = 0)
    [IsOpenImmersion (polynomialRootPointComponentOver f a h).left]
    [IsOpenImmersion (polynomialRootPointComponentOver f' a' h').left] :
    (polynomialZeroSection ℓ f).localTerm (polynomialRootPointComponentOver f a h) =
      (polynomialZeroSection ℓ f').localTerm (polynomialRootPointComponentOver f' a' h') := by
  subst f' a'
  rfl

private theorem polynomialRootPointLocalTerm_linear (a : k)
    [IsOpenImmersion (polynomialRootPointComponentOver (X - C a) a (eval_X_sub_C_self a)).left] :
    (polynomialZeroSection ℓ (X - C a)).localTerm
        (polynomialRootPointComponentOver (X - C a) a (eval_X_sub_C_self a)) =
      polynomialZeroIntegral ℓ (X - C a) (monic_X_sub_C a) := by
  have : IsFinite (Z (X - C a)).hom := isFinite_polynomialZeroProjection (monic_X_sub_C a)
  have : IsProper (Z (X - C a)).hom := inferInstance
  let j := polynomialRootPointComponentOver (X - C a) a (eval_X_sub_C_self a)
  have : IsIso j.left := isIso_polynomialRootComponent_linear a
  have hCover : ⋃ _ : Unit, Set.range j.left.base = Set.univ := by
    rw [Set.iUnion_const, Set.range_eq_univ]
    exact j.left.surjective
  have hDisj : Pairwise fun _ _ : Unit ↦ Disjoint (Set.range j.left.base) (Set.range j.left.base) :=
    fun m n h ↦ (h (Subsingleton.elim m n)).elim
  have hSum := BorelMooreSection.integral_eq_sum_localTerm (fun _ : Unit ↦ point k)
    (fun _ ↦ j) hDisj hCover (polynomialZeroSection ℓ (X - C a))
  simpa [polynomialZeroIntegral, j] using hSum.symm

/-- The integral at a simple root equals the degree-one integral, by deforming the
other factor while keeping the chosen root an open and closed component. -/
theorem polynomialRootPointLocalTerm_mul (a : k) (G : k[X]) (h : IsUnit (G.eval a))
    [IsOpenImmersion (polynomialRootPointComponentOver ((X - C a) * G) a (eval_X_sub_C_mul_self a G)).left] :
    (polynomialZeroSection ℓ ((X - C a) * G)).localTerm
        (polynomialRootPointComponentOver ((X - C a) * G) a (eval_X_sub_C_mul_self a G)) =
      polynomialZeroIntegral ℓ (X : k[X]) monic_X := by
  let R := rootDeformationRing a G
  let F := rootDeformationPolynomial a G
  let r : R := algebraMap k R a
  let hr : F.eval r = 0 := rootDeformationPolynomial_eval a G
  have h₀ : (rootDeformationDenominator a G).eval 0 ≠ 0 := by
    simp [rootDeformationDenominator]
  have h₁ : (rootDeformationDenominator a G).eval 1 ≠ 0 := by
    simpa [rootDeformationDenominator] using h.ne_zero
  let b₀ := rootDeformationEvaluation a G 0 h₀
  let b₁ := rootDeformationEvaluation a G 1 h₁
  have hOpen : IsOpenImmersion (rootComponentOver (k := k) F r hr).left :=
    isOpenImmersion_rootDeformationComponent a G
  have := rootComponentOver_fibre_open F r hr b₀
  have := rootComponentOver_fibre_open F r hr b₁
  have : IsOpenImmersion (polynomialRootPointComponentOver (X - C a) a (eval_X_sub_C_self a)).left :=
    have := isIso_polynomialRootComponent_linear a
    inferInstanceAs (IsOpenImmersion (polynomialRootComponent (X - C a) a (eval_X_sub_C_self a)))
  have : IsDomain R := rootDeformationRing_isDomain a G
  have : PreconnectedSpace (affineSchemeOver k R).left := inferInstanceAs (PreconnectedSpace (Spec (.of R)))
  have : IsProper ((rootComponentOver (k := k) F r hr ≫ polynomialFamilyProjection F).left) := by
    rw [rootComponentOver_comp_projection, Over.id_left]
    infer_instance
  have hFibre := relativeFibreSection_integral_eq ℓ (rootComponentOver_structure_fibre F r hr b₁)
    (rootComponentOver_structure_fibre F r hr b₀)
    (restrictRelativeClass ℓ (rootComponentOver F r hr) (polynomialFamilyProjection F)
      (polynomialFamilyRelativeClass ℓ F))
  have hLocal₀ := (relativeRootFibre_integral ℓ F r hr b₀).trans
    (polynomialRootPointLocalTerm_congr ℓ (rootDeformationPolynomial_atZero a G h₀)
      (b₀.commutes a) _ (eval_X_sub_C_self a))
  have hLocal₁ := (relativeRootFibre_integral ℓ F r hr b₁).trans
    (polynomialRootPointLocalTerm_congr ℓ (rootDeformationPolynomial_atOne a G h₁)
      (b₁.commutes a) _ (eval_X_sub_C_mul_self a G))
  exact hLocal₁.symm.trans (hFibre.trans (hLocal₀.trans
    ((polynomialRootPointLocalTerm_linear ℓ a).trans (polynomialZeroIntegral_X_sub_C ℓ a))))

section Split

variable {m : ℕ}

omit [Fact (ringChar k).Prime] in
private theorem polynomialRootPointComponentOver_split_eq (a : Fin m → k)
    (ha : Function.Injective a) (i : Fin m) :
    polynomialRootPointComponentOver (∏ j, (X - C (a j))) (a i) (by
      rw [eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp) = splitRootComponentOver a ha i := by
  ext1
  apply (cancel_mono (polynomialZeroInclusion (∏ j, (X - C (a j))))).mp
  change polynomialRootComponent _ _ _ ≫ polynomialZeroInclusion _ = _
  rw [polynomialRootComponent_comp_inclusion]
  exact (splitRootComponent_comp_inclusion a ha i).symm

private theorem polynomialZeroSection_localTerm_congr (f : k[X])
    {i j : RationalPoint (Z f)} [IsOpenImmersion i.left] [IsClosedImmersion i.left]
    [IsOpenImmersion j.left] [IsClosedImmersion j.left] (h : i = j) :
    (polynomialZeroSection ℓ f).localTerm i = (polynomialZeroSection ℓ f).localTerm j := by
  subst j
  rfl

private theorem polynomialZeroSection_split_localTerm (a : Fin m → k)
    (ha : Function.Injective a) (i : Fin m) :
    (polynomialZeroSection ℓ (∏ j, (X - C (a j)))).localTerm (splitRootComponentOver a ha i) =
      polynomialZeroIntegral ℓ (X : k[X]) monic_X := by
  obtain ⟨G, hG⟩ : ∃ G : k[X], G = ∏ j ∈ Finset.univ.erase i, (X - C (a j)) := ⟨_, rfl⟩
  have hProd : (X - C (a i)) * G = ∏ j, (X - C (a j)) := by
    rw [hG]
    exact Finset.mul_prod_erase Finset.univ (fun j ↦ X - C (a j)) (Finset.mem_univ i)
  have hUnit : IsUnit (G.eval (a i)) := by
    apply isUnit_iff_ne_zero.mpr
    rw [hG, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
      have hji := Finset.ne_of_mem_erase hj
      simpa using sub_ne_zero.mpr (ha.ne hji.symm)
  let j := polynomialRootPointComponentOver (∏ j, (X - C (a j))) (a i) (by
      rw [eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp)
  have hJ : j = splitRootComponentOver a ha i := polynomialRootPointComponentOver_split_eq a ha i
  have : IsOpenImmersion j.left := by rw [hJ]; infer_instance
  have := rootPointComponent_mul_open (a i) G hUnit
  have hLocal := polynomialRootPointLocalTerm_congr ℓ hProd (rfl : a i = a i)
    (eval_X_sub_C_mul_self (a i) G) _
  change _ = (polynomialZeroSection ℓ _).localTerm j at hLocal
  exact (polynomialZeroSection_localTerm_congr ℓ _ hJ).symm.trans
    (hLocal.symm.trans (polynomialRootPointLocalTerm_mul ℓ (a i) G hUnit))

/-- The class on the thick origin integrates to its order times the reduced-origin
integral. -/
theorem polynomialZeroIntegral_pow_eq_nsmul [Infinite k] (m : ℕ) :
    polynomialZeroIntegral ℓ ((X : k[X]) ^ m) (monic_X.pow m) =
      m • polynomialZeroIntegral ℓ (X : k[X]) monic_X := by
  let a : Fin m → k := (Infinite.natEmbedding k) ∘ Fin.val
  have h : Function.Injective a := (Infinite.natEmbedding k).injective.comp Fin.val_injective
  rw [polynomialZeroIntegral_pow_eq_sum ℓ a h]
  simp [polynomialZeroSection_split_localTerm ℓ a h]

end Split

end Langlands.Henniart.Laumon
