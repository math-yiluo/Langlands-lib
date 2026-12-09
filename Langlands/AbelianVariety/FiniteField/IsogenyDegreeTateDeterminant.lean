import Langlands.AbelianVariety.FiniteField.IsogenyDegreePrimePart
import Langlands.AbelianScheme.FieldSurjectiveEndomorphismIsogenyProof
import Langlands.AbelianScheme.IsogenyKernelCardTateDeterminantProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.Degree
import Langlands.AbelianScheme.Tate.PrimeBaseChange
import Langlands.AbelianScheme.Tate.PrimeTestScheme
import Langlands.AbelianScheme.Tate.PrimeToCharacteristicTorsionDensity
import Langlands.AbelianScheme.TateDeterminantNonzeroSurjectiveProof
import Langlands.AlgebraicGeometry.Morphisms.FpqcFiniteDescent

/-! # Isogeny degrees and determinants on the rational Tate module -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme.Tate.PrimeAdic

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ S)
  (A : AbelianScheme S) (ℓ : ℕ) [Fact ℓ.Prime]

/-- The Tate module of a fibre at the identity test point is the Tate module at the
original geometric point. -/
def rationalFibreEquiv :
    Rational ((AbelianScheme.baseChange s).obj A) (Over.mk (𝟙 _)) ℓ ≃ₗ[ℚ_[ℓ]]
      Rational A (Over.mk s) ℓ :=
  let T := Over.mk (𝟙 (Spec (.of Ω)))
  let i : (Over.map s).obj T ≅ Over.mk s := Over.isoMk (Iso.refl _) (by simp [T])
  rationalBaseChange s A T ℓ ≪≫ₗ
    LinearEquiv.ofLinearMap (re₁₂ := RingHomInvPair.ids) (re₂₁ := RingHomInvPair.ids)
      (f := rationalTestRestrict A ℓ i.inv)
      (g := rationalTestRestrict A ℓ i.hom)
      (by rw [← GroupScheme.Tate.PrimeAdic.rationalTestRestrict_comp, i.inv_hom_id,
        GroupScheme.Tate.PrimeAdic.rationalTestRestrict_id])
      (by rw [← GroupScheme.Tate.PrimeAdic.rationalTestRestrict_comp, i.hom_inv_id,
        GroupScheme.Tate.PrimeAdic.rationalTestRestrict_id])

theorem rationalFibreEquiv_map {B : AbelianScheme S} (f : A ⟶ B)
    (x : Rational ((AbelianScheme.baseChange s).obj A) (Over.mk (𝟙 _)) ℓ) :
    rationalFibreEquiv s B ℓ (rationalMap (Over.mk (𝟙 _)) ℓ ((AbelianScheme.baseChange s).map f) x) =
      rationalMap (Over.mk s) ℓ f (rationalFibreEquiv s A ℓ x) := by
  simp only [rationalFibreEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofLinearMap]
  rw [rationalBaseChange_map]
  exact GroupScheme.Tate.PrimeAdic.rationalTestRestrict_map ℓ _ (groupHom f) _

/-- The Tate determinants of an endomorphism at a point and on the corresponding fibre agree. -/
theorem det_rationalMap_fibre (f : A ⟶ A) :
    LinearMap.det (rationalMap (Over.mk (𝟙 _)) ℓ ((AbelianScheme.baseChange s).map f)) =
      LinearMap.det (rationalMap (Over.mk s) ℓ f) := by
  let e := rationalFibreEquiv s A ℓ
  rw [← LinearMap.det_conj _ e]
  congr 1
  apply LinearMap.ext
  intro x
  change e (rationalMap (Over.mk (𝟙 _)) ℓ ((AbelianScheme.baseChange s).map f) (e.symm x)) = _
  rw [rationalFibreEquiv_map, e.apply_symm_apply]

end Langlands.AbelianScheme.Tate.PrimeAdic

namespace Langlands.AbelianScheme

open GroupScheme.Tate

variable {k : Type u} [Field k] {A : AbelianScheme (Spec (.of k))}
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- Over an algebraically closed field, invertibility of the rational Tate map implies
surjectivity on prime-power torsion, and hence surjectivity of the underlying scheme map. -/
private theorem surjective_of_rationalMap_algebraicallyClosed [IsAlgClosed k]
    (hℓ : (ℓ : k) ≠ 0) (f : A ⟶ A)
    (hsurj : Function.Surjective (Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ f)) :
    Surjective (hom f) := by
  let T := Over.mk (𝟙 (Spec (.of k)))
  have hlift (n : ℕ) (s : T ⟶ A.X) (hs : s ^ (ℓ ^ n) = 1) :
      ∃ z : T ⟶ A.X, z ≫ (groupHom f).hom.hom = s := by
    let y : Level A.toGrp T (ℓ ^ n) :=
      Additive.ofMul ⟨s, (mem_levelGroup A.toGrp T (ℓ ^ n) s).mpr hs⟩
    obtain ⟨x, hx⟩ := PrimeAdic.evaluation_surjective_of_pow A.toGrp T ℓ
      (algClosedPointDivisibility _ A k (𝟙 _) ℓ hℓ) n y
    obtain ⟨w, hw⟩ := hsurj (PrimeAdic.toRational A.toGrp T ℓ x)
    obtain ⟨m, w', hw'⟩ :=
      PrimeAdic.exists_prime_pow_nsmul_mem_integralImage A.toGrp T ℓ w
    have hmap : PrimeAdic.map T ℓ (groupHom f) w' = ((ℓ ^ m : ℕ) : ℤ_[ℓ]) • x := by
      apply PrimeAdic.toRational_injective A.toGrp T ℓ
      rw [map_smul, Nat.cast_smul_eq_nsmul]
      have h : PrimeAdic.toRational A.toGrp T ℓ (PrimeAdic.map T ℓ (groupHom f) w') =
          Tate.PrimeAdic.rationalMap T ℓ f (PrimeAdic.toRational A.toGrp T ℓ w') := rfl
      rw [h, hw', map_nsmul, hw]
    refine ⟨Additive.toMul (toSection A.toGrp T (ℓ ^ (n + m))
      (PrimeAdic.evaluation A.toGrp T ℓ (n + m) w')), ?_⟩
    change Additive.toMul (toSection A.toGrp T (ℓ ^ (n + m))
      (PrimeAdic.evaluation A.toGrp T ℓ (n + m) (PrimeAdic.map T ℓ (groupHom f) w'))) = s
    rw [hmap, PrimeAdic.evaluation_natCast_smul, map_nsmul,
      ← TateDeterminantNonzeroSurjective.toSection_evaluation_add A ℓ x n m, hx]
    rfl
  have hsub : Tate.PrimePowerTorsion.locus A ℓ ⊆ Set.range (hom f) := by
    rintro _ ⟨n, s, hs, rfl⟩
    obtain ⟨z, hz⟩ := hlift n s hs
    refine ⟨z.left (default : Spec (.of k)), ?_⟩
    rw [← hz, Over.comp_left, Scheme.Hom.comp_apply]
  have : IsProper (hom f ≫ A.X.hom) := by
    rw [show hom f ≫ A.X.hom = A.X.hom from Over.w (groupHom f).hom.hom]
    infer_instance
  have : IsProper (hom f) := .of_comp _ A.X.hom
  have hclosed : IsClosed (Set.range (hom f)) := (hom f).isClosedMap.isClosed_range
  have huniv : Set.range (hom f) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← (Tate.PrimePowerTorsion.dense_locus_of_ne_zero A ℓ hℓ).closure_eq, ← hclosed.closure_eq]
    exact closure_mono hsub
  exact ⟨Set.range_eq_univ.mp huniv⟩

private theorem norm_degree_eq_norm_det_algebraicallyClosed [IsAlgClosed k]
    (hℓ : (ℓ : k) ≠ 0) (f : A ⟶ A) (hf : IsIsogeny f) (y : A.X.left) :
    ‖((hom f).finrank y : ℚ_[ℓ])‖ =
      ‖LinearMap.det (Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ f)‖ := by
  obtain ⟨q, hq⟩ := ExpChar.exists k
  have hℓq : ¬ ℓ ∣ q := by
    cases hq with
    | zero => exact (Fact.out : ℓ.Prime).not_dvd_one
    | prime hprime =>
      intro hdvd
      have heq : ℓ = q := ((hprime.dvd_iff_eq (Fact.out : ℓ.Prime).ne_one).mp hdvd).symm
      exact hℓ (by simpa only [heq] using CharP.cast_eq_zero k q)
  obtain ⟨n, hn⟩ := isogeny_finrank_eq_pow_mul_card_kernel q f hf y (𝟙 (Spec (.of k)))
  rw [hn, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow,
    Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hℓq),
    one_pow, one_mul]
  exact isogenyKernelCardTateDeterminant k A ℓ hℓ f hf

open PolarizedFiniteLevel

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of k))

/-- The degree of an isogeny and its determinant on the rational Tate module have equal
`ℓ`-adic norms whenever `ℓ` is invertible in the field. -/
theorem norm_degree_eq_norm_det (hℓ : (ℓ : Ω) ≠ 0) (f : A ⟶ A) (hf : IsIsogeny f)
    (y : A.X.left) :
    ‖((hom f).finrank y : ℚ_[ℓ])‖ =
      ‖LinearMap.det (Tate.PrimeAdic.rationalMap (Over.mk s) ℓ f)‖ := by
  let A' := (baseChange s).obj A
  have : IsIntegral A'.X.left := field_isIntegral A'
  obtain ⟨z⟩ := (inferInstance : Nonempty A'.X.left)
  have := field_isIntegral A
  have := field_isNoetherian A
  have : IsFinite (hom f) := hf.1
  have : Flat (hom f) := hf.2.1
  have h := Scheme.Hom.finrank_of_isPullback _ _ _ _ (hom_baseChange_isPullback s f) z
  have hy := ((hom f).isLocallyConstant_finrank.apply_eq_of_preconnectedSpace y
    (pullback.fst A.X.hom s z)).trans h.symm
  rw [hy, ← Tate.PrimeAdic.det_rationalMap_fibre s A ℓ f]
  exact norm_degree_eq_norm_det_algebraicallyClosed ℓ hℓ _ (hf.baseChange s) z

/-- A non-isogeny has determinant zero on the rational Tate module. -/
theorem det_eq_zero_of_not_isogeny (hℓ : (ℓ : Ω) ≠ 0) (f : A ⟶ A) (hf : ¬ IsIsogeny f) :
    LinearMap.det (Tate.PrimeAdic.rationalMap (Over.mk s) ℓ f) = 0 := by
  rw [← Tate.PrimeAdic.det_rationalMap_fibre s A ℓ f]
  by_contra hdet
  let A' := (baseChange s).obj A
  let f' := (baseChange s).map f
  let T := Over.mk (𝟙 (Spec (.of Ω)))
  obtain ⟨g, hg⟩ := exists_hasRelativeDimension_of_field A'
  have hunit : IsUnit ((ℓ : ℕ) : Γ(Spec (.of Ω), ⊤)) := by
    simpa using (Ne.isUnit hℓ).map (Scheme.ΓSpecIso (CommRingCat.of Ω)).inv.hom
  obtain ⟨-, hfin, -⟩ := Tate.PrimeAdic.geometricPrimeAdicRank _ A' g hg ℓ hunit Ω (𝟙 _)
  have : Module.Finite ℚ_[ℓ] (Tate.PrimeAdic.Rational A' T ℓ) := hfin
  have hu : IsUnit (Tate.PrimeAdic.rationalMap T ℓ f') :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet)
  have hf' : IsIsogeny f' := fieldSurjectiveEndomorphismIsogeny Ω A' f'
    (surjective_of_rationalMap_algebraicallyClosed ℓ hℓ f' ((Module.End.isUnit_iff _).mp hu).2)
  let : Algebra k Ω := (Spec.homEquivRingHom s).toAlgebra
  have hs : Flat s ∧ Surjective s := by
    rw [← Spec.map_preimage s, flat_and_surjective_SpecMap_iff]
    exact RingHom.faithfullyFlat_algebraMap_iff.mpr (inferInstance : Module.FaithfullyFlat k Ω)
  have : Flat s := hs.1
  have : Surjective s := hs.2
  have : QuasiCompact s := by
    rw [← Spec.map_preimage s]
    infer_instance
  have hπ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      (pullback.fst A.X.hom s) := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have sq := (hom_baseChange_isPullback s f).flip
  exact hf ⟨MorphismProperty.of_isPullback_of_descendsAlong (P := @IsFinite) sq hπ hf'.1,
    MorphismProperty.of_isPullback_of_descendsAlong (P := @Flat) sq hπ hf'.2.1,
    MorphismProperty.of_isPullback_of_descendsAlong (P := @Surjective) sq hπ hf'.2.2⟩

end Langlands.AbelianScheme
