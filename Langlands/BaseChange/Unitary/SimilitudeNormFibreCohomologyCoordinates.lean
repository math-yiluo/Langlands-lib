import Langlands.Algebra.PushoutTensorNormSurjectivityProof
import Langlands.BaseChange.Unitary.SimilitudeRationalClasses
import Langlands.BaseChange.Unitary.SimilitudeTorusCohomologyProof
import Langlands.Global.NumberFieldAdeleTensorNorm

/-! # Norm quotient coordinates for the centralizer torus -/

noncomputable section

open scoped TensorProduct Classical
open Langlands.Algebra (tensorNormUnits)

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

section Splitting

universe u

variable {k K M P E : Type u}
  [Field k] [Field K] [Field M] [Field P] [Field E]
  [Algebra k K] [Algebra k M] [Algebra k P] [Algebra K P] [Algebra M P]
  [IsScalarTower k K P] [IsScalarTower k M P] [Algebra.IsPushout k M K P]
  [Algebra k E] [FiniteDimensional k M] [Algebra.IsSeparable k M]
  [FiniteDimensional K P]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Splitting the second field of the pushout makes the norm on the
centralizer algebra surjective. -/
theorem tensorNormUnits_surjective_of_splits
    (hs : ∀ m : M, ((minpoly k m).map (algebraMap k E)).Splits) :
    Function.Surjective (tensorNormUnits K P (FixedAlgebra k K E)) := by
  have hcard := AlgHom.natCard_of_splits k M E hs
  have hpos : 0 < Nat.card (M →ₐ[k] E) := hcard.symm ▸ Module.finrank_pos
  exact Langlands.Algebra.pushoutTensorNormSurjective k K M P E (FixedAlgebra k K E) hs
    (Nat.card_pos_iff.mp hpos).1

variable {F : Type u} [Field F] [Algebra k F] [Algebra F E] [IsScalarTower k F E]
  [FiniteDimensional k K]

/-- The boundary description applies over any finite Galois cover that
splits the second field of the pushout. -/
theorem torusCohomology_of_splits [CharZero F] [FiniteDimensional F E] [IsGalois F E]
    (hs : ∀ m : M, ((minpoly k m).map (algebraMap k E)).Splits) :
    Nonempty (NormQuotient k K P F ≃*
      TorusCohomology (k := k) (K := K) (P := P) (F := F) (E := E)) := by
  obtain ⟨e, _⟩ := similitudeTorusCohomology k K P F E
    (tensorNormUnits_surjective_of_splits (k := k) (K := K) (P := P) hs)
  exact ⟨e⟩

end Splitting

section FiniteCover

variable {k M F : Type u} [Field k] [Field M] [Field F] [CharZero F]
  [Algebra k M] [Algebra k F] [FiniteDimensional k M] [Algebra.IsSeparable k M]

/-- A splitting field over the coefficient field splits the original
finite separable extension after restriction of scalars. -/
theorem exists_torusNormSplittingField :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : Algebra F E)
      (_ : IsScalarTower k F E) (_ : FiniteDimensional F E) (_ : IsGalois F E),
      ∀ m : M, ((minpoly k m).map (algebraMap k E)).Splits := by
  obtain ⟨m, hm⟩ := Field.exists_primitive_element k M
  let p := (minpoly k m).map (algebraMap k F)
  let E := p.SplittingField
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨⟩, fun x => IntermediateField.splits_of_mem_adjoin k M (S := {m}) ?_ ?_⟩
  · intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    refine ⟨Algebra.IsIntegral.isIntegral m, ?_⟩
    rw [IsScalarTower.algebraMap_eq k F E, ← Polynomial.map_map]
    exact Polynomial.SplittingField.splits p
  · rw [hm]
    exact IntermediateField.mem_top

end FiniteCover

section Quotients

variable {k K P R : Type u}
  [Field k] [Field K] [Field P] [CommRing R] [Algebra k K] [Algebra K P]
  [Algebra k R] [FiniteDimensional K P]

/-- The norm divided by a scalar has the same image as the product of
the norm image and the scalar image. -/
theorem resolution_range :
    (resolution k K P R).range =
      (tensorNormUnits K P (FixedAlgebra k K R)).range ⊔
        (scalarUnits (k := k) (K := K) (R := R)).range := by
  ext a
  constructor
  · rintro ⟨⟨b, c⟩, rfl⟩
    exact Subgroup.mem_sup.mpr ⟨tensorNormUnits K P (FixedAlgebra k K R) b, ⟨b, rfl⟩,
      scalarUnits c⁻¹, ⟨c⁻¹, rfl⟩, by rw [map_inv, ← div_eq_mul_inv, resolution_apply]⟩
  · intro ha
    obtain ⟨_, ⟨b, rfl⟩, _, ⟨c, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp ha
    exact ⟨(b, c⁻¹), by rw [resolution_apply, map_inv, div_inv_eq_mul]⟩

/-- Extension of coefficients on the norm quotient. -/
def normQuotientMap {S : Type u} [CommRing S] [Algebra k S] (f : R →ₐ[k] S) :
    NormQuotient k K P R →* NormQuotient k K P S :=
  QuotientGroup.map _ _ (Units.map (fixedMap K f).toMonoidHom) <| by
    rintro a ⟨x, rfl⟩
    exact ⟨ambientMap f x, resolution_map f x⟩

/-- The coefficient norm quotient over a field uses the same
denominator as the local invariant. -/
def normQuotientEquivLocal (k K P F : Type) [Field k] [Field K] [Field P] [Field F]
    [NumberField k] [NumberField K] [NumberField P] [Algebra k K] [Algebra K P] [Algebra k F]
    [FiniteDimensional K P] : NormQuotient k K P F ≃* SimilitudeLocalNormCohomology k K P F :=
  QuotientGroup.quotientMulEquivOfEq resolution_range

end Quotients

section GlobalCoordinates

open NumberField Langlands.Global Langlands.Global.AdelicFunctoriality

private theorem map_range_of_equiv {A A' B B' : Type*}
    [Group A] [Group A'] [Group B] [Group B'] (f : A →* B) (g : A' →* B')
    (eA : A ≃* A') (eB : B ≃* B') (h : ∀ a, eB (f a) = g (eA a)) :
    f.range.map eB.toMonoidHom = g.range := by
  ext b
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨eA a, (h a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨f (eA.symm a), ⟨eA.symm a, rfl⟩, (h _).trans (congrArg g (eA.apply_symm_apply a))⟩

variable (k K P : Type) [Field k] [Field K] [Field P] [Algebra k K] [Algebra K P]
  [FiniteDimensional K P]

private abbrev rationalFixedEquiv : (FixedAlgebra k K k)ˣ ≃* Kˣ :=
  Units.mapEquiv (Algebra.TensorProduct.rid k K K).toMulEquiv

private abbrev rationalCentralizerEquiv : (CentralizerAlgebra k K P k)ˣ ≃* Pˣ :=
  Units.mapEquiv
    (((Algebra.TensorProduct.congr (AlgEquiv.refl : P ≃ₐ[K] P)
        (Algebra.TensorProduct.rid k K K)).toMulEquiv.trans
      (Algebra.TensorProduct.comm K P K).toMulEquiv).trans
      (Algebra.TensorProduct.lid K P).toMulEquiv)

private theorem rationalFixedEquiv_norm (x : (CentralizerAlgebra k K P k)ˣ) :
    rationalFixedEquiv k K (tensorNormUnits K P (FixedAlgebra k K k) x) =
      LocalClassField.normUnits K P (rationalCentralizerEquiv k K P x) := by
  let e := Algebra.TensorProduct.rid k K K
  let z := Units.map (Algebra.TensorProduct.lTensor (S := P) P e.toAlgHom).toMonoidHom x
  calc
    _ = tensorNormUnits K P K z :=
      (Langlands.Algebra.tensorNormUnits_naturality e.toAlgHom x).symm
    _ = _ := by
      apply Units.ext
      exact (Algebra.norm_eq_of_algEquiv (Algebra.TensorProduct.lid K P)
        ((Algebra.TensorProduct.comm K P K) z.val)).symm

variable [NumberField k] [NumberField K] [NumberField P]

/-- At the ground field the coefficient quotient is the quotient of
field units by the norm and scalar images. -/
def normQuotientEquivRational : NormQuotient k K P k ≃* SimilitudeRationalNormCohomology k K P :=
  QuotientGroup.congr _ _ (rationalFixedEquiv k K) <| by
    rw [resolution_range, Subgroup.map_sup]
    congr 1
    · exact map_range_of_equiv _ _ (rationalCentralizerEquiv k K P)
        (rationalFixedEquiv k K) (rationalFixedEquiv_norm k K P)
    · apply map_range_of_equiv _ _ (MulEquiv.refl _) (rationalFixedEquiv k K)
      intro x
      apply Units.ext
      simp [rationalFixedEquiv, scalarUnits, Algebra.smul_def]

private abbrev adelicFixedEquiv : (FixedAlgebra k K (Adeles k))ˣ ≃* Ideles K :=
  Units.mapEquiv (numberFieldAdeleTensorEquiv k K).toMulEquiv

private abbrev adelicCentralizerEquiv : (CentralizerAlgebra k K P (Adeles k))ˣ ≃* Ideles P :=
  Units.mapEquiv
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : P ≃ₐ[K] P)
        (numberFieldAdeleTensorEquiv k K)).toMulEquiv.trans
      (numberFieldAdeleTensorEquiv K P).toMulEquiv)

/-- Over the full adèles the coefficient quotient identifies with the
quotient of idèles by the adelic norm and scalar images. -/
def normQuotientEquivAdelic :
    NormQuotient k K P (Adeles k) ≃* SimilitudeAdelicNormCohomology k K P :=
  QuotientGroup.congr _ _ (adelicFixedEquiv k K) <| by
    rw [resolution_range, Subgroup.map_sup]
    congr 1
    · apply map_range_of_equiv _ _ (adelicCentralizerEquiv k K P) (adelicFixedEquiv k K)
      intro x
      let f := (numberFieldAdeleTensorEquiv k K).toAlgHom
      let z := Units.map (Algebra.TensorProduct.lTensor (S := P) P f).toMonoidHom x
      calc
        _ = tensorNormUnits K P (Adeles K) z :=
          (Langlands.Algebra.tensorNormUnits_naturality f x).symm
        _ = _ := numberFieldAdeleTensorNormUnits_eq K P z
    · apply map_range_of_equiv _ _ (MulEquiv.refl _) (adelicFixedEquiv k K)
      intro x
      apply Units.ext
      simp [adelicFixedEquiv, scalarUnits]

private theorem adelicFixedEquiv_extend (u : (FixedAlgebra k K k)ˣ) :
    adelicFixedEquiv k K (Units.map (fixedMap K (Algebra.ofId k (Adeles k))).toMonoidHom u) =
      IdeleGroup.unitEmbedding (𝓞 K) K (rationalFixedEquiv k K u) := by
  let f := Algebra.ofId k (Adeles k)
  let : Algebra k (Adeles K) := Algebra.compHom (Adeles K) (algebraMap k K)
  let : IsScalarTower k K (Adeles K) := IsScalarTower.of_algebraMap_eq' rfl
  have he : (numberFieldAdeleTensorEquiv k K).toAlgHom.comp (fixedMap K f) =
      (Algebra.ofId K (Adeles K)).comp (Algebra.TensorProduct.rid k K K).toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro a b
    change numberFieldAdeleTensorEquiv k K (a ⊗ₜ[k] f b) =
      algebraMap K (Adeles K) (b • a)
    simp [f, Algebra.smul_def, mul_comm]
  exact Units.ext (DFunLike.congr_fun he u.val)

open scoped NumberField

/-- In the field and idèle coordinates, coefficient extension sends a class
to the class of its principal idèle. -/
theorem normQuotientMap_rational_adelic {M : Type} [Field M] [NumberField M]
    [Algebra k M] [Algebra.IsQuadraticExtension k M] {n l : ℕ}
    (a : SimilitudeNormCohomologyMaps k K P M n l) (q : NormQuotient k K P k) :
    normQuotientEquivAdelic k K P (normQuotientMap (Algebra.ofId k (Adeles k)) q) =
      a.localization (normQuotientEquivRational k K P q) := by
  refine Quotient.inductionOn q fun u => ?_
  change QuotientGroup.mk
      (adelicFixedEquiv k K (Units.map (fixedMap K (Algebra.ofId k (Adeles k))).toMonoidHom u)) =
    a.localization (QuotientGroup.mk (rationalFixedEquiv k K u))
  rw [a.localization_mk, adelicFixedEquiv_extend]

/-- In idèle coordinates, projection to a finite place is the tensor
coordinate above that place. -/
theorem normQuotientMap_adelic_finite (v : Langlands.Global.FinitePlace k) (u : Ideles K) :
    normQuotientEquivLocal k K P (FiniteCompletion k v)
      (normQuotientMap (adeleProjection k (.inr v))
        ((normQuotientEquivAdelic k K P).symm (QuotientGroup.mk u))) =
      QuotientGroup.mk (similitudeFiniteIdeleCoordinate k K v u) := by
  have hu : (normQuotientEquivAdelic k K P).symm (QuotientGroup.mk u) =
      QuotientGroup.mk ((adelicFixedEquiv k K).symm u) := by
    apply (normQuotientEquivAdelic k K P).injective
    rw [MulEquiv.apply_symm_apply]
    change _ = QuotientGroup.mk (adelicFixedEquiv k K ((adelicFixedEquiv k K).symm u))
    rw [MulEquiv.apply_symm_apply]
  rw [hu]
  rfl

end GlobalCoordinates

section Obstruction

open NumberField Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped NumberField

variable (k K P : Type) [Field k] [NumberField k] [Field K] [NumberField K]
  [Field P] [NumberField P] [Algebra k K] [Algebra K P]

private abbrev principal := NumberField.IdeleGroup.principalSubgroup (𝓞 K) K

private abbrev adelicDenominator : Subgroup (Ideles K) :=
  (ideleNorm (K := K) (L := P)).toMonoidHom.range ⊔
    (ideleInclusion (K := k) (L := K)).toMonoidHom.range

/-- Pass from adelic cohomology to the obstruction by dividing out
principal idèles. -/
def normObstructionQuotient :
    SimilitudeAdelicNormCohomology k K P →* SimilitudeNormObstruction k K P :=
  QuotientGroup.map (adelicDenominator k K P) _ (MonoidHom.id _) <| by
    rw [sup_assoc]
    exact le_sup_right

@[simp]
theorem normObstructionQuotient_mk (u : Ideles K) :
    normObstructionQuotient k K P (QuotientGroup.mk u) = similitudeObstructionOfIdele k K P u :=
  rfl

/-- Every obstruction class has an adelic preimage. -/
theorem normObstructionQuotient_surjective :
    Function.Surjective (normObstructionQuotient k K P) := by
  intro q
  refine QuotientGroup.induction_on q fun u => ?_
  exact ⟨QuotientGroup.mk u, rfl⟩

variable [FiniteDimensional K P] {M : Type} [Field M] [NumberField M]
  [Algebra k M] [Algebra.IsQuadraticExtension k M] {n l : ℕ}

/-- A norm quotient class comes from a rational class exactly when
its obstruction is trivial. -/
theorem mem_localization_range_iff (a : SimilitudeNormCohomologyMaps k K P M n l)
    (q : SimilitudeAdelicNormCohomology k K P) :
    q ∈ a.localization.range ↔ normObstructionQuotient k K P q = 1 := by
  constructor
  · rintro ⟨r, rfl⟩
    refine QuotientGroup.induction_on r fun u => ?_
    rw [a.localization_mk, normObstructionQuotient_mk]
    apply (QuotientGroup.eq_one_iff _).2
    exact Subgroup.mem_sup_left (Subgroup.mem_sup_left ⟨u, rfl⟩)
  · refine QuotientGroup.induction_on q fun u hu => ?_
    have h : u ∈ principal K ⊔ adelicDenominator k K P := by
      rw [← sup_assoc]
      exact (QuotientGroup.eq_one_iff _).1 hu
    obtain ⟨_, ⟨b, rfl⟩, c, hc, rfl⟩ := Subgroup.mem_sup.mp h
    refine ⟨QuotientGroup.mk b, ?_⟩
    rw [a.localization_mk, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 hc]
    exact (mul_one (QuotientGroup.mk (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K b) :
      SimilitudeAdelicNormCohomology k K P)).symm

/-- The localization fibre has one element for each kernel element when
the obstruction is trivial, and is empty otherwise. -/
theorem localizationFibre_count (a : SimilitudeNormCohomologyMaps k K P M n l)
    (q : SimilitudeAdelicNormCohomology k K P) :
    Nonempty ({r // a.localization r = q} ≃
      Fin (if normObstructionQuotient k K P q = 1 then Nat.card a.localization.ker else 0)) := by
  classical
  by_cases h : normObstructionQuotient k K P q = 1
  · rw [ite_eq_left h]
    obtain ⟨r, rfl⟩ := (mem_localization_range_iff k K P a q).2 h
    let := a.finiteKernel
    let := Fintype.ofFinite a.localization.ker
    exact ⟨(a.localization.fiberEquivKer r).trans
      (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm)⟩
  · rw [ite_eq_right h]
    have : IsEmpty {r // a.localization r = q} :=
      ⟨fun ⟨r, hr⟩ => h ((mem_localization_range_iff k K P a q).1 ⟨r, hr⟩)⟩
    exact ⟨Equiv.equivOfIsEmpty _ _⟩

end Obstruction

end Langlands.BaseChange.Unitary.SimilitudeTorus
