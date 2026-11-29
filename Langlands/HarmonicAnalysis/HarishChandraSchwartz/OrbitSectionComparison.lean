import Langlands.HarmonicAnalysis.HarishChandraSchwartz.OrbitSectionTopology
import Langlands.Representation.Plancherel.FiniteSmoothFamilyLocal

/-! # Smooth orbit sections from a fiberwise comparison

A comparison of two unitary twist orbits consists of a map `Φ` of actual
inducing representatives and, at every representative `A`, a bijective
intertwining map `T A` from the normalized product-induced coefficient fiber
at `A` to the fiber at `Φ A`, natural for actual inducing equivalences. If
`Φ` reflects equivalences and reaches every target class, the fibers glue to
a linear map of coherent sections with inverse `w ↦ (A ↦ (T A)⁻¹ (w (Φ A)))`.
Both maps commute with the full product action. In compact charts and
monomially related torus coordinates, local smoothness of the comparison and
of its inverse makes both maps preserve smooth sections and every level
`C^∞(O,P)^{H×H}`.
-/

noncomputable section

open Langlands.Aubert.General Langlands.Plancherel Langlands.Induction
open scoped NNReal

namespace Langlands.HarishChandraSchwartz

universe uG uI uI' uV uV' uJ uJ'

section Coherent

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P M U : Subgroup G} {P' M' U' : Subgroup G}
  {I : Type uI} {ν : I → (M →* ℝ≥0ˣ)}
  {π : IrreducibleAdmissibleRep.{0, uG, uV} (k := ℂ) (G := M)}
  {I' : Type uI'} {ν' : I' → (M' →* ℝ≥0ˣ)}
  {π' : IrreducibleAdmissibleRep.{0, uG, uV'} (k := ℂ) (G := M')}
  (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G))
  (h' : IsSemidirectDecomposition P' M' U') (hU' : IsClosed (U' : Set G))
  (Φ : UnitaryOrbitRepresentative ν π → UnitaryOrbitRepresentative ν' π')
  (T : ∀ A : UnitaryOrbitRepresentative ν π,
    (productInducedCoefficientObject h hU A.val.obj).representation.IntertwiningMap
      (productInducedCoefficientObject h' hU' (Φ A).val.obj).representation)
  (hcover : ∀ B : UnitaryOrbitRepresentative ν' π', ∃ A : UnitaryOrbitRepresentative ν π,
    Nonempty ((Φ A).val.obj.representation.Equiv B.val.obj.representation))

/-- A chosen source representative over a target representative. -/
def coverRepresentative (B : UnitaryOrbitRepresentative ν' π') :
    UnitaryOrbitRepresentative ν π :=
  (hcover B).choose

/-- A chosen inducing equivalence from the image of the chosen source
representative. -/
def coverEquiv (B : UnitaryOrbitRepresentative ν' π') :
    (Φ (coverRepresentative Φ hcover B)).val.obj.representation.Equiv
      B.val.obj.representation :=
  (hcover B).choose_spec.some

/-- The fiberwise comparison of all-representative sections, read at each
target representative through the chosen source representative. -/
def sectionComparison :
    ProductInducedOrbitSections ν π h hU →ₗ[ℂ] ProductInducedOrbitSections ν' π' h' hU' where
  toFun q B := productInducedCoefficientTransport h' hU' (coverEquiv Φ hcover B)
    (T (coverRepresentative Φ hcover B) (q (coverRepresentative Φ hcover B)))
  map_add' q r := by
    funext B
    simp only [Pi.add_apply, map_add]
  map_smul' c q := by
    funext B
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]

variable
  (hnat : ∀ (A B : UnitaryOrbitRepresentative ν π)
    (a : A.val.obj.representation.Equiv B.val.obj.representation),
    ∃ a' : (Φ A).val.obj.representation.Equiv (Φ B).val.obj.representation,
      ∀ v, T B (productInducedCoefficientTransport h hU a v) =
        productInducedCoefficientTransport h' hU' a' (T A v))
  (hreflect : ∀ A B : UnitaryOrbitRepresentative ν π,
    (Φ A).val.obj.representation.Equiv (Φ B).val.obj.representation →
      Nonempty (A.val.obj.representation.Equiv B.val.obj.representation))

include hnat hreflect in
/-- On a coherent section, the comparison can be read through any source
representative and any inducing equivalence from its image. -/
theorem sectionComparison_apply_of_equiv {q : ProductInducedOrbitSections ν π h hU}
    (hq : q ∈ coherentProductInducedOrbitSections ν π h hU)
    (A : UnitaryOrbitRepresentative ν π) (B : UnitaryOrbitRepresentative ν' π')
    (b : (Φ A).val.obj.representation.Equiv B.val.obj.representation) :
    sectionComparison h hU h' hU' Φ T hcover q B =
      productInducedCoefficientTransport h' hU' b (T A (q A)) := by
  set A₀ := coverRepresentative Φ hcover B
  set b₀ := coverEquiv Φ hcover B
  obtain ⟨a⟩ := hreflect A₀ A (b₀.trans b.symm)
  obtain ⟨a', ha'⟩ := hnat A₀ A a
  have hqA : q A = productInducedCoefficientTransport h hU a (q A₀) := hq A₀ A a
  change productInducedCoefficientTransport h' hU' b₀ (T A₀ (q A₀)) = _
  rw [hqA, ha', ← productInducedCoefficientTransport_trans]
  exact congrArg (fun S => S (T A₀ (q A₀)))
    (productInducedCoefficientTransport_independent h' hU' (Φ A₀).val.property.2
      (Φ A₀).val.property.1 b₀ (a'.trans b))

include hnat hreflect in
/-- The comparison of a coherent section is coherent. -/
theorem sectionComparison_coherent {q : ProductInducedOrbitSections ν π h hU}
    (hq : q ∈ coherentProductInducedOrbitSections ν π h hU) :
    sectionComparison h hU h' hU' Φ T hcover q ∈
      coherentProductInducedOrbitSections ν' π' h' hU' := by
  intro B₁ B₂ c
  rw [sectionComparison_apply_of_equiv h hU h' hU' Φ T hcover hnat hreflect hq
    (coverRepresentative Φ hcover B₁) B₂ ((coverEquiv Φ hcover B₁).trans c),
    productInducedCoefficientTransport_trans]
  rfl

include hnat hreflect in
/-- At the image of a representative, the comparison of a coherent section is
the fiber comparison of its value. -/
theorem sectionComparison_apply_map {q : ProductInducedOrbitSections ν π h hU}
    (hq : q ∈ coherentProductInducedOrbitSections ν π h hU)
    (A : UnitaryOrbitRepresentative ν π) :
    sectionComparison h hU h' hU' Φ T hcover q (Φ A) = T A (q A) := by
  rw [sectionComparison_apply_of_equiv h hU h' hU' Φ T hcover hnat hreflect hq A (Φ A)
    (Representation.Equiv.refl _), productInducedCoefficientTransport_refl]

/-- The comparison commutes with the full product action on sections. -/
theorem sectionComparison_action (x : G × G) (q : ProductInducedOrbitSections ν π h hU) :
    sectionComparison h hU h' hU' Φ T hcover (productInducedOrbitRepresentation h hU ν π x q) =
      productInducedOrbitRepresentation h' hU' ν' π' x
        (sectionComparison h hU h' hU' Φ T hcover q) := by
  funext B
  change productInducedCoefficientTransport h' hU' (coverEquiv Φ hcover B)
      (T (coverRepresentative Φ hcover B)
        ((productInducedCoefficientObject h hU (coverRepresentative Φ hcover B).val.obj).representation
          x (q (coverRepresentative Φ hcover B)))) =
    (productInducedCoefficientObject h' hU' B.val.obj).representation x
      (productInducedCoefficientTransport h' hU' (coverEquiv Φ hcover B)
        (T (coverRepresentative Φ hcover B) (q (coverRepresentative Φ hcover B))))
  rw [Representation.IntertwiningMap.isIntertwining, productInducedCoefficientTransport_action]

variable (hbij : ∀ A, Function.Bijective (T A))

/-- The inverse fiber comparison. -/
def fiberComparisonInverse (A : UnitaryOrbitRepresentative ν π) :
    productInducedCoefficientObject h' hU' (Φ A).val.obj →ₗ[ℂ]
      productInducedCoefficientObject h hU A.val.obj :=
  (LinearEquiv.ofBijective (T A).toLinearMap (hbij A)).symm.toLinearMap

theorem fiberComparisonInverse_apply (A : UnitaryOrbitRepresentative ν π) (v) :
    fiberComparisonInverse h hU h' hU' Φ T hbij A (T A v) = v :=
  (LinearEquiv.ofBijective (T A).toLinearMap (hbij A)).symm_apply_apply v

theorem apply_fiberComparisonInverse (A : UnitaryOrbitRepresentative ν π) (w) :
    T A (fiberComparisonInverse h hU h' hU' Φ T hbij A w) = w :=
  (LinearEquiv.ofBijective (T A).toLinearMap (hbij A)).apply_symm_apply w

/-- The inverse comparison of all-representative sections. -/
def sectionComparisonInverse :
    ProductInducedOrbitSections ν' π' h' hU' →ₗ[ℂ] ProductInducedOrbitSections ν π h hU where
  toFun w A := fiberComparisonInverse h hU h' hU' Φ T hbij A (w (Φ A))
  map_add' w r := by
    funext A
    simp only [Pi.add_apply, map_add]
  map_smul' c w := by
    funext A
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]

include hnat in
/-- The inverse comparison of a coherent section is coherent. -/
theorem sectionComparisonInverse_coherent {w : ProductInducedOrbitSections ν' π' h' hU'}
    (hw : w ∈ coherentProductInducedOrbitSections ν' π' h' hU') :
    sectionComparisonInverse h hU h' hU' Φ T hbij w ∈
      coherentProductInducedOrbitSections ν π h hU := by
  intro A B a
  obtain ⟨a', ha'⟩ := hnat A B a
  apply (hbij B).1
  change T B (fiberComparisonInverse h hU h' hU' Φ T hbij B (w (Φ B))) =
    T B (productInducedCoefficientTransport h hU a
      (fiberComparisonInverse h hU h' hU' Φ T hbij A (w (Φ A))))
  rw [apply_fiberComparisonInverse, ha', apply_fiberComparisonInverse]
  exact hw (Φ A) (Φ B) a'

include hnat hreflect in
theorem sectionComparisonInverse_sectionComparison {q : ProductInducedOrbitSections ν π h hU}
    (hq : q ∈ coherentProductInducedOrbitSections ν π h hU) :
    sectionComparisonInverse h hU h' hU' Φ T hbij
      (sectionComparison h hU h' hU' Φ T hcover q) = q := by
  funext A
  change fiberComparisonInverse h hU h' hU' Φ T hbij A
    (sectionComparison h hU h' hU' Φ T hcover q (Φ A)) = q A
  rw [sectionComparison_apply_map h hU h' hU' Φ T hcover hnat hreflect hq,
    fiberComparisonInverse_apply]

theorem sectionComparison_sectionComparisonInverse {w : ProductInducedOrbitSections ν' π' h' hU'}
    (hw : w ∈ coherentProductInducedOrbitSections ν' π' h' hU') :
    sectionComparison h hU h' hU' Φ T hcover
      (sectionComparisonInverse h hU h' hU' Φ T hbij w) = w := by
  funext B
  change productInducedCoefficientTransport h' hU' (coverEquiv Φ hcover B)
    (T (coverRepresentative Φ hcover B)
      (fiberComparisonInverse h hU h' hU' Φ T hbij (coverRepresentative Φ hcover B)
        (w (Φ (coverRepresentative Φ hcover B))))) = w B
  rw [apply_fiberComparisonInverse]
  exact (hw _ B (coverEquiv Φ hcover B)).symm

/-- The inverse comparison commutes with the full product action. -/
theorem sectionComparisonInverse_action (x : G × G)
    (w : ProductInducedOrbitSections ν' π' h' hU') :
    sectionComparisonInverse h hU h' hU' Φ T hbij
        (productInducedOrbitRepresentation h' hU' ν' π' x w) =
      productInducedOrbitRepresentation h hU ν π x
        (sectionComparisonInverse h hU h' hU' Φ T hbij w) := by
  funext A
  apply (hbij A).1
  change T A (fiberComparisonInverse h hU h' hU' Φ T hbij A
      ((productInducedCoefficientObject h' hU' (Φ A).val.obj).representation x (w (Φ A)))) =
    T A ((productInducedCoefficientObject h hU A.val.obj).representation x
      (fiberComparisonInverse h hU h' hU' Φ T hbij A (w (Φ A))))
  rw [apply_fiberComparisonInverse, Representation.IntertwiningMap.isIntertwining,
    apply_fiberComparisonInverse]

section Smooth

variable {J : Type uJ} [Fintype J] {J' : Type uJ'} [Fintype J']
  (e : unitaryUnramifiedCharacters ν ≃* (J → Circle))
  (e' : unitaryUnramifiedCharacters ν' ≃* (J' → Circle))
  (K : OpenSubgroup G) (hP : IsClosed (P : Set G)) (hK : IsCompact (K : Set G))
  (hν : ∀ i, Continuous (ν i)) (hr : Continuous h.projection)
  (hPK : ∀ g : G, ∃ p : P, ∃ k : K, g = (p : G) * (k : G))
  (K' : OpenSubgroup G) (hP' : IsClosed (P' : Set G)) (hK' : IsCompact (K' : Set G))
  (hν' : ∀ i, Continuous (ν' i)) (hr' : Continuous h'.projection)
  (hPK' : ∀ g : G, ∃ p : P', ∃ k : K', g = (p : G) * (k : G))

/-- The compact restriction of the fiber at a torus parameter. -/
abbrev parameterCompactRestriction (z : J → Circle) :
    productInducedCoefficientObject h hU (unitaryOrbitParameterRepresentative ν π e z).val.obj
      ≃ₗ[ℂ] ProductInducedCompactPicture h K π.obj :=
  (productInducedCompactEquiv ν h K hP hK hν hr hU hPK (unitaryTorusParameter ν e z)
    π.obj).toLinearEquiv

include hnat hreflect in
/-- If, through a parameter change `ψ` preserving finite smooth families,
the comparison is a locally smooth operator family in the compact charts,
then it maps smooth sections to smooth sections. -/
theorem sectionComparison_mem_smooth
    (ψ : (J' → Circle) → J → Circle)
    (hψ : ∀ F : (J → Circle) → ProductInducedCompactPicture h' K' π'.obj,
      F ∈ finiteSmoothFamilies J _ → F ∘ ψ ∈ finiteSmoothFamilies J' _)
    (β : ∀ z' : J' → Circle,
      (Φ (unitaryOrbitParameterRepresentative ν π e (ψ z'))).val.obj.representation.Equiv
        (unitaryOrbitParameterRepresentative ν' π' e' z').val.obj.representation)
    (Θ : (J → Circle) → ProductInducedCompactPicture h K π.obj →ₗ[ℂ]
      ProductInducedCompactPicture h' K' π'.obj)
    (hΘ : IsLocallySmoothFamily Θ)
    (hchart : ∀ z' v,
      parameterCompactRestriction h' hU' e' K' hP' hK' hν' hr' hPK' z'
        (productInducedCoefficientTransport h' hU' (β z')
          (T (unitaryOrbitParameterRepresentative ν π e (ψ z')) v)) =
      Θ (ψ z') (parameterCompactRestriction h hU e K hP hK hν hr hPK (ψ z') v))
    {q : ProductInducedOrbitSections ν π h hU}
    (hq : q ∈ productInducedSmoothOrbitSections ν π e h hU K hP hK hν hr hPK) :
    sectionComparison h hU h' hU' Φ T hcover q ∈
      productInducedSmoothOrbitSections ν' π' e' h' hU' K' hP' hK' hν' hr' hPK' := by
  refine ⟨sectionComparison_coherent h hU h' hU' Φ T hcover hnat hreflect hq.1, ?_⟩
  have hG : (fun z => Θ z (parameterCompactRestriction h hU e K hP hK hν hr hPK z
      (q (unitaryOrbitParameterRepresentative ν π e z)))) ∈ finiteSmoothFamilies J _ :=
    hΘ.apply_mem_finiteSmoothFamilies hq.2
  have heq : (fun z' => parameterCompactRestriction h' hU' e' K' hP' hK' hν' hr' hPK' z'
      (sectionComparison h hU h' hU' Φ T hcover q
        (unitaryOrbitParameterRepresentative ν' π' e' z'))) =
      (fun z => Θ z (parameterCompactRestriction h hU e K hP hK hν hr hPK z
        (q (unitaryOrbitParameterRepresentative ν π e z)))) ∘ ψ := by
    funext z'
    rw [sectionComparison_apply_of_equiv h hU h' hU' Φ T hcover hnat hreflect hq.1
      (unitaryOrbitParameterRepresentative ν π e (ψ z')) _ (β z'), hchart]
    rfl
  change (fun z' => parameterCompactRestriction h' hU' e' K' hP' hK' hν' hr' hPK' z'
      (sectionComparison h hU h' hU' Φ T hcover q
        (unitaryOrbitParameterRepresentative ν' π' e' z'))) ∈ finiteSmoothFamilies J' _
  rw [heq]
  exact hψ _ hG

include hnat in
/-- If, through a parameter change `φ` preserving finite smooth families,
the inverse comparison is a locally smooth operator family in the compact
charts, then it maps smooth sections to smooth sections. -/
theorem sectionComparisonInverse_mem_smooth
    (φ : (J → Circle) → J' → Circle)
    (hφ : ∀ F : (J' → Circle) → ProductInducedCompactPicture h K π.obj,
      F ∈ finiteSmoothFamilies J' _ → F ∘ φ ∈ finiteSmoothFamilies J _)
    (γ : ∀ z : J → Circle,
      (unitaryOrbitParameterRepresentative ν' π' e' (φ z)).val.obj.representation.Equiv
        (Φ (unitaryOrbitParameterRepresentative ν π e z)).val.obj.representation)
    (Θ : (J' → Circle) → ProductInducedCompactPicture h' K' π'.obj →ₗ[ℂ]
      ProductInducedCompactPicture h K π.obj)
    (hΘ : IsLocallySmoothFamily Θ)
    (hchart : ∀ z w,
      parameterCompactRestriction h hU e K hP hK hν hr hPK z
        (fiberComparisonInverse h hU h' hU' Φ T hbij (unitaryOrbitParameterRepresentative ν π e z)
          (productInducedCoefficientTransport h' hU' (γ z) w)) =
      Θ (φ z) (parameterCompactRestriction h' hU' e' K' hP' hK' hν' hr' hPK' (φ z) w))
    {w : ProductInducedOrbitSections ν' π' h' hU'}
    (hw : w ∈ productInducedSmoothOrbitSections ν' π' e' h' hU' K' hP' hK' hν' hr' hPK') :
    sectionComparisonInverse h hU h' hU' Φ T hbij w ∈
      productInducedSmoothOrbitSections ν π e h hU K hP hK hν hr hPK := by
  refine ⟨sectionComparisonInverse_coherent h hU h' hU' Φ T hnat hbij hw.1, ?_⟩
  have hG : (fun z' => Θ z' (parameterCompactRestriction h' hU' e' K' hP' hK' hν' hr' hPK' z'
      (w (unitaryOrbitParameterRepresentative ν' π' e' z')))) ∈ finiteSmoothFamilies J' _ :=
    hΘ.apply_mem_finiteSmoothFamilies hw.2
  have heq : (fun z => parameterCompactRestriction h hU e K hP hK hν hr hPK z
      (sectionComparisonInverse h hU h' hU' Φ T hbij w
        (unitaryOrbitParameterRepresentative ν π e z))) =
      (fun z' => Θ z' (parameterCompactRestriction h' hU' e' K' hP' hK' hν' hr' hPK' z'
        (w (unitaryOrbitParameterRepresentative ν' π' e' z')))) ∘ φ := by
    funext z
    change parameterCompactRestriction h hU e K hP hK hν hr hPK z
      (fiberComparisonInverse h hU h' hU' Φ T hbij _
        (w (Φ (unitaryOrbitParameterRepresentative ν π e z)))) = _
    rw [hw.1 _ _ (γ z), hchart]
    rfl
  change (fun z => parameterCompactRestriction h hU e K hP hK hν hr hPK z
      (sectionComparisonInverse h hU h' hU' Φ T hbij w
        (unitaryOrbitParameterRepresentative ν π e z))) ∈ finiteSmoothFamilies J _
  rw [heq]
  exact hφ _ hG

variable
  (hsm : ∀ q ∈ productInducedSmoothOrbitSections ν π e h hU K hP hK hν hr hPK,
    sectionComparison h hU h' hU' Φ T hcover q ∈
      productInducedSmoothOrbitSections ν' π' e' h' hU' K' hP' hK' hν' hr' hPK')
  (hsm' : ∀ w ∈ productInducedSmoothOrbitSections ν' π' e' h' hU' K' hP' hK' hν' hr' hPK',
    sectionComparisonInverse h hU h' hU' Φ T hbij w ∈
      productInducedSmoothOrbitSections ν π e h hU K hP hK hν hr hPK)

include hnat hreflect in
/-- The comparison of smooth sections, with the inverse comparison as its
inverse. -/
def smoothSectionComparison :
    productInducedSmoothOrbitSections ν π e h hU K hP hK hν hr hPK ≃ₗ[ℂ]
      productInducedSmoothOrbitSections ν' π' e' h' hU' K' hP' hK' hν' hr' hPK' :=
  LinearEquiv.ofLinearMap ((sectionComparison h hU h' hU' Φ T hcover).restrict hsm)
    ((sectionComparisonInverse h hU h' hU' Φ T hbij).restrict hsm')
    (LinearMap.ext fun w => Subtype.ext
      (sectionComparison_sectionComparisonInverse h hU h' hU' Φ T hcover hbij w.property.1))
    (LinearMap.ext fun q => Subtype.ext
      (sectionComparisonInverse_sectionComparison h hU h' hU' Φ T hcover hnat hreflect hbij
        q.property.1))

theorem smoothSectionComparison_apply
    (q : productInducedSmoothOrbitSections ν π e h hU K hP hK hν hr hPK) :
    (smoothSectionComparison h hU h' hU' Φ T hcover hnat hreflect hbij e e' K hP hK hν hr hPK
      K' hP' hK' hν' hr' hPK' hsm hsm' q).val = sectionComparison h hU h' hU' Φ T hcover q.val :=
  rfl

/-- At the image of each representative, the smooth comparison is the fiber
comparison. -/
theorem smoothSectionComparison_apply_map
    (q : productInducedSmoothOrbitSections ν π e h hU K hP hK hν hr hPK)
    (A : UnitaryOrbitRepresentative ν π) :
    (smoothSectionComparison h hU h' hU' Φ T hcover hnat hreflect hbij e e' K hP hK hν hr hPK
      K' hP' hK' hν' hr' hPK' hsm hsm' q).val (Φ A) = T A (q.val A) :=
  sectionComparison_apply_map h hU h' hU' Φ T hcover hnat hreflect q.property.1 A

include hsm in
/-- The comparison preserves every level `C^∞(O,P)^{H×H}`. -/
theorem sectionComparison_mem_level (H : OpenSubgroup G) {q : ProductInducedOrbitSections ν π h hU}
    (hq : q ∈ orbitSectionLevelSubmodule ν π e h hU K hP hK hν hr hPK H) :
    sectionComparison h hU h' hU' Φ T hcover q ∈
      orbitSectionLevelSubmodule ν' π' e' h' hU' K' hP' hK' hν' hr' hPK' H := by
  refine ⟨hsm q hq.1, fun x => ?_⟩
  change productInducedOrbitRepresentation h' hU' ν' π' (x : G × G)
    (sectionComparison h hU h' hU' Φ T hcover q) = _
  rw [← sectionComparison_action]
  exact congrArg _ (hq.2 x)

include hsm' in
/-- The inverse comparison preserves every level `C^∞(O,P)^{H×H}`. -/
theorem sectionComparisonInverse_mem_level (H : OpenSubgroup G)
    {w : ProductInducedOrbitSections ν' π' h' hU'}
    (hw : w ∈ orbitSectionLevelSubmodule ν' π' e' h' hU' K' hP' hK' hν' hr' hPK' H) :
    sectionComparisonInverse h hU h' hU' Φ T hbij w ∈
      orbitSectionLevelSubmodule ν π e h hU K hP hK hν hr hPK H := by
  refine ⟨hsm' w hw.1, fun x => ?_⟩
  change productInducedOrbitRepresentation h hU ν π (x : G × G)
    (sectionComparisonInverse h hU h' hU' Φ T hbij w) = _
  rw [← sectionComparisonInverse_action]
  exact congrArg _ (hw.2 x)

include hnat hreflect hsm hsm' in
/-- The comparison of a level with the corresponding target level. -/
def levelSectionComparison (H : OpenSubgroup G) :
    OrbitSectionLevel ν π e h hU K hP hK hν hr hPK H ≃ₗ[ℂ]
      OrbitSectionLevel ν' π' e' h' hU' K' hP' hK' hν' hr' hPK' H :=
  LinearEquiv.ofLinearMap
    ((sectionComparison h hU h' hU' Φ T hcover).restrict
      fun _ hq => sectionComparison_mem_level h hU h' hU' Φ T hcover e e' K hP hK hν hr hPK
        K' hP' hK' hν' hr' hPK' hsm H hq)
    ((sectionComparisonInverse h hU h' hU' Φ T hbij).restrict
      fun _ hw => sectionComparisonInverse_mem_level h hU h' hU' Φ T hbij e e' K hP hK hν hr hPK
        K' hP' hK' hν' hr' hPK' hsm' H hw)
    (LinearMap.ext fun w => Subtype.ext
      (sectionComparison_sectionComparisonInverse h hU h' hU' Φ T hcover hbij w.property.1.1))
    (LinearMap.ext fun q => Subtype.ext
      (sectionComparisonInverse_sectionComparison h hU h' hU' Φ T hcover hnat hreflect hbij
        q.property.1.1))

/-- The level comparison is the restriction of the smooth comparison. -/
theorem toSections_levelSectionComparison (H : OpenSubgroup G)
    (v : OrbitSectionLevel ν π e h hU K hP hK hν hr hPK H) :
    OrbitSectionLevel.toSections ν' π' e' h' hU' K' hP' hK' hν' hr' hPK' H
        (levelSectionComparison h hU h' hU' Φ T hcover hnat hreflect hbij e e' K hP hK hν hr hPK
          K' hP' hK' hν' hr' hPK' hsm hsm' H v) =
      smoothSectionComparison h hU h' hU' Φ T hcover hnat hreflect hbij e e' K hP hK hν hr hPK
        K' hP' hK' hν' hr' hPK' hsm hsm'
          (OrbitSectionLevel.toSections ν π e h hU K hP hK hν hr hPK H v) :=
  rfl

/-- The level comparisons commute with the inclusions of levels. -/
theorem inclusion_levelSectionComparison {H H' : OpenSubgroup G} (hle : H' ≤ H)
    (v : OrbitSectionLevel ν π e h hU K hP hK hν hr hPK H) :
    OrbitSectionLevel.inclusion ν' π' e' h' hU' K' hP' hK' hν' hr' hPK' H hle
        (levelSectionComparison h hU h' hU' Φ T hcover hnat hreflect hbij e e' K hP hK hν hr hPK
          K' hP' hK' hν' hr' hPK' hsm hsm' H v) =
      levelSectionComparison h hU h' hU' Φ T hcover hnat hreflect hbij e e' K hP hK hν hr hPK
        K' hP' hK' hν' hr' hPK' hsm hsm' H'
          (OrbitSectionLevel.inclusion ν π e h hU K hP hK hν hr hPK H hle v) :=
  rfl

end Smooth

end Coherent

end Langlands.HarishChandraSchwartz
