import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.Haar
import Langlands.BaseChange.Unitary.SimilitudeChartGroup
import Langlands.AllField.LocalField.Foundation

/-! # Satake transforms of external products on the chart products

See `SimilitudeChartProductSatake.md`.
-/

noncomputable section

set_option autoImplicit false

open Topology MeasureTheory Langlands.HarmonicAnalysis

namespace Langlands.BaseChange.Unitary

open GeneralLinear (BlockShape)

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

/-- The restriction of a homomorphism on a product of monoids to the `i`-th factor, along the
inclusion `Pi.mulSingle i`. -/
def factorCharacter {ι : Type*} [DecidableEq ι] {Z : ι → Type*} [∀ i, Monoid (Z i)]
    {A : Type*} [Monoid A] (χ : (∀ i, Z i) →* A) (i : ι) : Z i →* A :=
  χ.comp (MonoidHom.mulSingle Z i)

/-- A homomorphism from a finite product of monoids to a commutative monoid is the product of
its restrictions to the factors. -/
theorem map_pi_eq_prod_mulSingle {ι : Type*} [Fintype ι] [DecidableEq ι] {Z : ι → Type*}
    [∀ i, Monoid (Z i)] {A : Type*} [CommMonoid A] (χ : (∀ i, Z i) →* A) (x : ∀ i, Z i) :
    χ x = ∏ i, χ (Pi.mulSingle i (x i)) := by
  have key : ∀ s : Finset ι,
      χ (fun i => if i ∈ s then x i else 1) = ∏ i ∈ s, χ (Pi.mulSingle i (x i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ite_false, Finset.prod_empty]
      exact map_one χ
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ← ih, ← map_mul]
      congr 1
      funext i
      by_cases hi : i = a
      · subst hi
        simp [ha]
      · simp [hi]
  simpa using key Finset.univ

/-- The external product of functions bi-invariant under subgroups of the factors is
bi-invariant under the product subgroup. -/
theorem piTensor_mem_biInvariant {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, Group (X i)]
    [∀ i, TopologicalSpace (X i)] (K : ∀ i, Subgroup (X i)) (f : ∀ i, SchwartzBruhat (X i))
    (hf : ∀ i, f i ∈ Hecke.TestFunction.biInvariant (K i) (K i)) :
    SchwartzBruhat.piTensor f ∈
      Hecke.TestFunction.biInvariant (Subgroup.pi Set.univ K) (Subgroup.pi Set.univ K) :=
  ⟨fun k x => Finset.prod_congr rfl fun i _ =>
      (hf i).1 ⟨k.val i, k.property i (Set.mem_univ i)⟩ (x i),
    fun l x => Finset.prod_congr rfl fun i _ =>
      (hf i).2 ⟨l.val i, l.property i (Set.mem_univ i)⟩ (x i)⟩

namespace SimilitudeModel

section Measure

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)

theorem sigmaFinite_torusHaar : SigmaFinite C.torusHaar := by
  let := C.secondCountableTopology_G
  have h1 : SecondCountableTopology C.T := IsEmbedding.subtypeVal.secondCountableTopology
  have h2 : BorelSpace C.T := inferInstance
  have h3 : IsTopologicalGroup C.T := inferInstance
  exact Measure.sigmaFinite_haarMeasure

theorem sigmaFinite_radicalHaar : SigmaFinite C.radicalHaar := by
  let := C.secondCountableTopology_G
  have h1 : SecondCountableTopology C.N := IsEmbedding.subtypeVal.secondCountableTopology
  have h2 : BorelSpace C.N := inferInstance
  have h3 : IsTopologicalGroup C.N := inferInstance
  exact Measure.sigmaFinite_haarMeasure

end Measure

section Family

variable {ι : Type*} [Fintype ι] {S : ι → Type*} [∀ i, CommRing (S i)]
  [∀ i, TopologicalSpace (S i)] [∀ i, IsTopologicalRing (S i)] [∀ i, T2Space (S i)]
  {n : ℕ} [NeZero n] (C : ∀ i, SimilitudeModel (S i) n)

/-- The normalized Satake integral of an external product over the product of the diagonal
tori and unipotent radicals is the product of the Satake transforms of the factors, at the
restrictions of the character to the factors. -/
theorem integral_pi_satake [DecidableEq ι] (f : ∀ i, SchwartzBruhat (C i).G)
    (χ : (∀ i, (C i).T) →* ℂˣ) :
    (∫ t : ∀ i, (C i).T,
      ((∫ u : ∀ i, (C i).N, ∏ i, f i ((t i).val * (u i).val)
          ∂Measure.pi fun i => (C i).radicalHaar) *
        ∏ i, (Real.sqrt ((C i).borelModulus (t i)) : ℂ)) * (χ t : ℂ)
      ∂Measure.pi fun i => (C i).torusHaar) =
    ∏ i, (C i).satakeTransform (f i) (factorCharacter χ i) := by
  have : ∀ i, SigmaFinite (C i).torusHaar := fun i => (C i).sigmaFinite_torusHaar
  have : ∀ i, SigmaFinite (C i).radicalHaar := fun i => (C i).sigmaFinite_radicalHaar
  let g : ∀ i, (C i).T → ℂ := fun i s =>
    (∫ u : (C i).N, f i (s.val * u.val) ∂(C i).radicalHaar) *
      ((factorCharacter χ i s : ℂˣ) : ℂ) *
      (Real.sqrt ((C i).borelModulus s) : ℝ)
  have h : ∀ t : ∀ i, (C i).T,
      ((∫ u : ∀ i, (C i).N, ∏ i, f i ((t i).val * (u i).val)
          ∂Measure.pi fun i => (C i).radicalHaar) *
        ∏ i, (Real.sqrt ((C i).borelModulus (t i)) : ℂ)) * (χ t : ℂ) =
      ∏ i, g i (t i) := by
    intro t
    rw [integral_fintype_prod_eq_prod (fun i (u : (C i).N) => f i ((t i).val * u.val)),
      map_pi_eq_prod_mulSingle χ t, Units.coe_prod, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [g, factorCharacter, MonoidHom.comp_apply, MonoidHom.mulSingle_apply]
    ring
  calc _ = ∫ t : ∀ i, (C i).T, ∏ i, g i (t i) ∂Measure.pi fun i => (C i).torusHaar := by
        congr 1
        funext t
        exact h t
    _ = _ := integral_fintype_prod_eq_prod g

end Family

end SimilitudeModel

section Chart

set_option synthInstance.maxHeartbeats 150000

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*} [Fintype I] [Nonempty I]
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} [NeZero n] (D : SimilitudeChartDatum (F₀ := F₀) F n)

namespace SimilitudeChartDatum

omit [Nonempty I] in
/-- The ordinary product Satake transform of an external product is the product of the Satake
transforms of the factors. -/
theorem satakeTransform₀_piTensor [DecidableEq I]
    (f : ∀ i, SchwartzBruhat (D.relative i).base.G) (χ : D.T₀ →* ℂˣ) :
    D.satakeTransform₀ (SchwartzBruhat.piTensor f) χ =
      ∏ i, (D.relative i).base.satakeTransform (f i)
        (factorCharacter χ i) :=
  SimilitudeModel.integral_pi_satake (fun i => (D.relative i).base) f χ

omit [Nonempty I] in
/-- The extension product Satake transform of an external product is the product of the Satake
transforms of the factors. -/
theorem satakeTransformₑ_piTensor [DecidableEq I]
    (φ : ∀ i, SchwartzBruhat (D.relative i).upper.G) (χ : D.Tₑ →* ℂˣ) :
    D.satakeTransformₑ (SchwartzBruhat.piTensor φ) χ =
      ∏ i, (D.relative i).upper.satakeTransform (φ i)
        (factorCharacter χ i) :=
  SimilitudeModel.integral_pi_satake (fun i => (D.relative i).upper) φ χ

omit [Fintype I] [Nonempty I] in
/-- The torus norm of a point supported in one factor is supported in that factor. -/
theorem torusNorm_mulSingle [DecidableEq I] (i : I) (s : (D.relative i).upper.T) :
    D.torusNorm (Pi.mulSingle i s) = Pi.mulSingle i ((D.relative i).torusNorm s) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [SimilitudeChartDatum.torusNorm]
  · simp [SimilitudeChartDatum.torusNorm, Pi.mulSingle_eq_of_ne h]

omit [Fintype I] [Nonempty I] in
theorem factorCharacter_torusNormCharacter [DecidableEq I] (χ : D.T₀ →* ℂˣ) (i : I) :
    factorCharacter (D.torusNormCharacter χ) i =
      (factorCharacter χ i).comp
        (D.relative i).torusNorm := by
  refine MonoidHom.ext fun s => ?_
  simp only [factorCharacter, SimilitudeChartDatum.torusNormCharacter, MonoidHom.comp_apply,
    MonoidHom.mulSingle_apply]
  rw [D.torusNorm_mulSingle]

omit [Fintype I] [Nonempty I] in
/-- The restriction of an unramified character of the product torus to a factor is
unramified. -/
theorem factorCharacter_unramified [DecidableEq I] (χ : D.UnramifiedProductCharacter) (i : I) :
    ∀ t ∈ (D.relative i).base.torusLevel.subgroup,
      factorCharacter χ.val i t = 1 := by
  intro t ht
  apply χ.property
  rw [SimilitudeChartDatum.K₀, Subgroup.mem_pi]
  intro j _
  by_cases h : j = i
  · subst h
    have ht' : t.val ∈ (D.relative j).base.K.subgroup := ht
    simpa [SimilitudeChartDatum.torusι₀] using ht'
  · simp [SimilitudeChartDatum.torusι₀, Pi.mulSingle_eq_of_ne h]

omit [Nonempty I] in
/-- External products of relative Satake norm pairs form a product Satake norm pair. -/
theorem isProductNormPair_piTensor (f : ∀ i, SchwartzBruhat (D.relative i).base.G)
    (φ : ∀ i, SchwartzBruhat (D.relative i).upper.G)
    (h : ∀ i, IsNormPair (D.relative i) (f i) (φ i)) :
    D.IsProductNormPair (SchwartzBruhat.piTensor f) (SchwartzBruhat.piTensor φ) := by
  classical
  refine ⟨piTensor_mem_biInvariant _ f fun i => (h i).1,
    piTensor_mem_biInvariant _ φ fun i => (h i).2.1, fun χ => ?_⟩
  rw [satakeTransform₀_piTensor, satakeTransformₑ_piTensor]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [factorCharacter_torusNormCharacter]
  exact (h i).2.2 ⟨factorCharacter χ.val i,
    D.factorCharacter_unramified χ i⟩

end SimilitudeChartDatum

end Chart

end Langlands.BaseChange.Unitary
