import Langlands.AbelianScheme.CanonicalTateLift
import Langlands.AbelianScheme.FiniteFieldQuasiLiftProof

/-! # Equivariant uniqueness of the canonical Tate section -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.CommGroupScheme

open GroupScheme.Tate.PrimeAdic

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
  (ℓ : ℕ) [Fact ℓ.Prime] {G H I : CommGroupScheme (Spec (.of k))}

local notation "b" => Spec.algebraMap k K

@[simp] theorem geometricTateMap_id (G : CommGroupScheme (Spec (.of k))) :
    geometricTateMap K ℓ (𝟙 G) = LinearMap.id := by
  rw [geometricTateMap, CategoryTheory.Functor.map_id, tateSpaceMap]
  change (rationalMap _ ℓ (𝟙 _)).baseChange _ = _
  rw [rationalMap_id, LinearMap.baseChange_id]

theorem geometricTateMap_comp (f : G ⟶ H) (g : H ⟶ I) :
    geometricTateMap K ℓ (f ≫ g) = (geometricTateMap K ℓ g).comp (geometricTateMap K ℓ f) := by
  simp only [geometricTateMap, Functor.map_comp, tateSpaceMap]
  change (rationalMap _ ℓ
    (((baseChange b).map f).toMul ≫ ((baseChange b).map g).toMul)).baseChange _ = _
  rw [rationalMap_comp, LinearMap.baseChange_comp]

theorem geometricTateMap_add (f g : G ⟶ H) :
    geometricTateMap K ℓ (f + g) = geometricTateMap K ℓ f + geometricTateMap K ℓ g := by
  simp only [geometricTateMap, Functor.map_add, tateSpaceMap]
  change (rationalMap _ ℓ
    (((baseChange b).map f).toMul * ((baseChange b).map g).toMul)).baseChange _ = _
  rw [rationalMap_mul, LinearMap.baseChange_add]

private def geometricTateMapHom : (G ⟶ H) →+
    (geometricTateSpace K ℓ G →ₗ[PadicAlgCl ℓ] geometricTateSpace K ℓ H) :=
  AddMonoidHom.mk' (geometricTateMap K ℓ) (geometricTateMap_add K ℓ)

theorem geometricTateMap_sub (f g : G ⟶ H) :
    geometricTateMap K ℓ (f - g) = geometricTateMap K ℓ f - geometricTateMap K ℓ g :=
  map_sub (geometricTateMapHom K ℓ) f g

theorem geometricTateMap_nsmul (n : ℕ) (f : G ⟶ H) :
    geometricTateMap K ℓ (n • f) = (n : PadicAlgCl ℓ) • geometricTateMap K ℓ f := by
  rw [Nat.cast_smul_eq_nsmul]
  exact map_nsmul (geometricTateMapHom K ℓ) n f

private abbrev model (G : CommGroupScheme (Spec (.of k))) :
    ((baseChange b).obj G).toGrp ≅ (Over.pullback b).mapGrp.obj G.toGrp := Iso.refl _

private theorem projection_map (f : G ⟶ H) :
    hom ((baseChange b).map f) ≫ modelProjection (model K H) =
      modelProjection (model K G) ≫ hom f := by
  have proj (D : CommGroupScheme (Spec (.of k))) :
      modelProjection (model K D) = pullback.fst D.X.hom b := Category.id_comp _
  rw [proj, proj]
  change ((Over.pullback b).map (groupHom f).hom.hom).left ≫ _ = _
  simp
  rfl

private abbrev galoisTest (σ : K ≃ₐ[k] K) : Over.mk b ⟶ Over.mk b :=
  (algSpec (.of k)).map (CommAlgCat.ofHom σ.toAlgHom).op

/-- Every homomorphism over the ground field acts equivariantly. -/
theorem geometricTateAction_naturality (f : G ⟶ H) (σ : K ≃ₐ[k] K) :
    (geometricTateMap K ℓ f).comp (geometricTateAction K ℓ G σ) =
      (geometricTateAction K ℓ H σ).comp (geometricTateMap K ℓ f) := by
  have ht := modelTateAction_natural (model K G) (model K H) ℓ
    ((baseChange b).map f).toMul (galoisTest K σ) (by
      intro x y _ _ hy
      change y ≫ hom ((baseChange b).map f) ≫ _ = _ ≫ x ≫ hom ((baseChange b).map f) ≫ _
      rw [projection_map, ← Category.assoc, hy, Category.assoc, Category.assoc])
  have ht' := congrArg (LinearMap.baseChange (PadicAlgCl ℓ)) ht
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at ht'
  exact ht'

variable [Finite k] [Algebra.IsAlgebraic k K]

/-- The arithmetic Frobenius power acts on the test scheme by its absolute Frobenius. -/
private theorem exists_test_frobenius (m : ℕ) :
    ∃ σ : K ≃ₐ[k] K, (galoisTest K σ).left = (b).absoluteFrobenius m := by
  let := Fintype.ofFinite k
  refine ⟨FiniteField.frobeniusAlgEquivOfAlgebraic k K ^ m, ?_⟩
  change Spec.map (CommRingCat.ofHom
    (FiniteField.frobeniusAlgEquivOfAlgebraic k K ^ m).toRingEquiv.toRingHom) = _
  rw [Scheme.Hom.absoluteFrobenius, Scheme.iterateFrobenius_Spec _ _ (by
    change (ringChar k : K) = 0
    simpa only [map_natCast, map_zero] using congrArg (algebraMap k K) (CharP.cast_eq_zero k (ringChar k)))]
  congr 1
  ext z
  simp only [CommRingCat.hom_ofHom, iterateFrobeniusOfPrime_apply, pow_mul,
    FiniteField.ringChar_pow_log_card, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    AlgEquiv.coe_toRingEquiv, AlgEquiv.coe_pow,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  rw [Nat.card_eq_fintype_card]

omit [Algebra.IsAlgebraic k K] in
/-- On model points, precomposition by Frobenius on the test scheme agrees
with postcomposition by Frobenius on the model. This passes to Tate spaces. -/
private theorem action_frobenius (G : CommGroupScheme (Spec (.of k))) (m : ℕ)
    (σ : K ≃ₐ[k] K) (hσ : (galoisTest K σ).left = (b).absoluteFrobenius m) :
    geometricTateAction K ℓ G σ = geometricTateMap K ℓ (cardinalFrobenius G m) := by
  let f := cardinalFrobenius G m
  have he : modelPointAction (model K G) (galoisTest K σ) =
      GroupScheme.postcompPoints (Over.mk (𝟙 _)) ((baseChange b).map f).toMul := by
    ext x : 1
    apply (modelPointsEquiv (model K G)).injective
    rw [modelPointAction_apply]
    apply Over.OverMorphism.ext
    rw [Over.comp_left, hσ, GroupScheme.postcompPoints_apply,
      modelPointsEquiv_left _ (x ≫ _), Over.comp_left, Category.assoc]
    change _ = x.left ≫ hom ((baseChange b).map f) ≫ modelProjection (model K G)
    rw [projection_map, ← Category.assoc x.left, ← modelPointsEquiv_left]
    have h := Scheme.Hom.absoluteFrobenius_naturality
      (modelPointsEquiv (model K G) x).left G.X.hom m
    rw [Over.w] at h
    exact h
  have hm := congrArg (rationalPointMap ℓ) he
  rw [rationalPointMap_postcompPoints] at hm
  exact congrArg (LinearMap.baseChange (PadicAlgCl ℓ)) hm

omit [Finite k] [Algebra.IsAlgebraic k K] in
/-- Normalizing any quasi-lift gives an equivariant linear section. -/
theorem equivariantTateSection_of_quasiLift (q : G ⟶ H) {N : ℕ} (hN : 0 < N)
    (a : H ⟶ G) (ha : a ≫ q = N • 𝟙 H) :
    IsEquivariantTateSection K ℓ q ((N : PadicAlgCl ℓ)⁻¹ • geometricTateMap K ℓ a) := by
  constructor
  · have h : (N : PadicAlgCl ℓ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [LinearMap.comp_smul, ← geometricTateMap_comp, ha, geometricTateMap_nsmul,
      geometricTateMap_id, inv_smul_smul₀ h]
  · intro σ
    rw [LinearMap.comp_smul, LinearMap.smul_comp, geometricTateAction_naturality]

/-- If `d ∘ q` is a linear polynomial in `F` and a section `s` intertwines `L`
with `F`, then `s ∘ q` fixes the image of `d`. -/
private theorem image_in_section {R U V : Type*} [Field R] [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V] (q : U →ₗ[R] V) (d s : V →ₗ[R] U)
    (F : Module.End R U) (L : Module.End R V) (u v : R)
    (hqs : q.comp s = LinearMap.id) (hf : F.comp s = s.comp L)
    (hd : d.comp q = u • (F - v • LinearMap.id)) :
    ∀ y : V, s (q (d y)) = d y := by
  have h : d = s.comp (u • (L - v • LinearMap.id)) := by
    calc
      d = (d.comp q).comp s := by rw [LinearMap.comp_assoc, hqs, LinearMap.comp_id]
      _ = _ := by rw [hd, LinearMap.smul_comp, LinearMap.sub_comp, hf,
        LinearMap.smul_comp, LinearMap.id_comp, LinearMap.comp_smul, LinearMap.comp_sub,
        LinearMap.comp_smul, LinearMap.comp_id]
  intro y
  rw [h, LinearMap.comp_apply]
  exact congrArg s (DFunLike.congr_fun hqs _)

private theorem determined_by_factorization (q : G ⟶ H) (N : ℕ) (a : H ⟶ G)
    (hN : 0 < N) (ha : a ≫ q = N • 𝟙 H) (e m : ℕ) (F : G ⟶ G) (d : H ⟶ G)
    (c : H ⟶ H) (hF : hom F = G.X.hom.absoluteFrobenius m)
    (hd : q ≫ d = (Nat.card k ^ e) • (F - (Nat.card k ^ m) • 𝟙 G)) (hac : a = c ≫ d)
    (s : geometricTateSpace K ℓ H →ₗ[PadicAlgCl ℓ] geometricTateSpace K ℓ G)
    (hs : IsEquivariantTateSection K ℓ q s) :
    s = (N : PadicAlgCl ℓ)⁻¹ • geometricTateMap K ℓ a := by
  obtain ⟨σ, hσ⟩ := exists_test_frobenius (k := k) K m
  have hd' := congrArg (geometricTateMap K ℓ) hd
  rw [geometricTateMap_comp, geometricTateMap_nsmul, geometricTateMap_sub,
    geometricTateMap_nsmul, geometricTateMap_id, eq_cardinalFrobenius hF,
    ← action_frobenius K ℓ G m σ hσ] at hd'
  have him := image_in_section _ _ _ _ _ _ _ hs.1 (hs.2 σ) hd'
  have hmul : (N : PadicAlgCl ℓ) • s = geometricTateMap K ℓ a := by
    apply LinearMap.ext
    intro y
    have hy := him (geometricTateMap K ℓ c y)
    rw [← LinearMap.comp_apply (geometricTateMap K ℓ d), ← geometricTateMap_comp,
      ← hac, ← LinearMap.comp_apply (geometricTateMap K ℓ q), ← geometricTateMap_comp,
      ha, geometricTateMap_nsmul, geometricTateMap_id, LinearMap.smul_apply,
      LinearMap.id_apply, map_smul] at hy
    exact hy
  have h : (N : PadicAlgCl ℓ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← hmul, inv_smul_smul₀ h]

end Langlands.CommGroupScheme

namespace Langlands.AbelianScheme

open CommGroupScheme

/-- The normalized Tate map of any finite-field quasi-lift is the unique
Galois-equivariant section, as in Ngô's Proposition 7.5.3. -/
theorem canonicalTateLift : CanonicalTateLiftStatement.{u} := by
  intro k _ _ P A q hfl hfp hsur ha
  obtain ⟨M, a, hM, hq, e, m, F, d, c, _, hF, hd, hac⟩ :=
    finiteFieldQuasiLift k P A q hfl hfp hsur ha
  refine ⟨⟨M, a, hM, hq⟩, ?_⟩
  intro K _ _ _ ℓ _ _ N a' hN hq' s
  -- Compare both sections with the normalization of the same factored lift.
  have hu := determined_by_factorization K ℓ q M a hM hq e m F d c hF hd hac
  have hs' := equivariantTateSection_of_quasiLift K ℓ q hN a' hq'
  constructor
  · exact fun hs => (hu s hs).trans (hu _ hs').symm
  · rintro rfl
    exact hs'

end Langlands.AbelianScheme
