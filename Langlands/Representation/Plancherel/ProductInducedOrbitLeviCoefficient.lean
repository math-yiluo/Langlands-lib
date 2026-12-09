import Langlands.Representation.Plancherel.ProductInducedOrbitCoefficientSmoothness
import Langlands.Representation.Plancherel.CompactProductCoefficientBounds

/-! # Parameter smoothness of the Levi coefficients of an orbit section -/

noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open CategoryTheory MeasureTheory
open scoped NNReal TensorProduct ContDiff

namespace Langlands.Plancherel

open Aubert.General Induction CompactInduction

universe uG uI uV uJ

section Contraction

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : SmoothRep.{0, uG, uV} ℂ G)

/-- At the identity, the coefficient of a tensor is its contraction. -/
theorem coefficientTensorMap_one (t : CoefficientTensor A) :
    coefficientTensorMap A t 1 =
      TensorProduct.lift (smoothDualPairing A.representation).flip t := by
  induction t using TensorProduct.inductionOn with
  | tmul v ℓ =>
    rw [coefficientTensorMap_tmul, map_one, Module.End.one_apply]
    rfl
  | add t s ht hs => simp only [map_add, LocallyConstant.add_apply, ht, hs]

/-- The coefficient at `g` is the contraction of the tensor translated by `(g, 1)`. -/
theorem coefficientTensorMap_eq_contraction (t : CoefficientTensor A) (g : G) :
    coefficientTensorMap A t g =
      TensorProduct.lift (smoothDualPairing A.representation).flip
        (coefficientTensorAction A (g, 1) t) := by
  rw [← coefficientTensorMap_one, coefficientTensorMap_action]
  simp

end Contraction

section LeviCoefficient

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [SecondCountableTopology G]
  {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G))

/-- The coefficient on the Levi `M` of the value at `g` of a product-induced
coefficient section: `m ↦ ⟨σ(m) v(g)⟩`, read through the actual contraction of
`σ ⊗ σ̌`. -/
def productInducedLeviCoefficient (A : SmoothRep.{0, uG, uV} ℂ M)
    (v : productInducedCoefficientObject h hU A) (g : G × G) (m : M) : ℂ :=
  coefficientTensorMap A
    (Induction.eval (P.prod P)
      (inducingRepresentation (h.prod h) (hU.prod hU)
        (productLeviObject A A.contragredient)) v g) m

/-- **Levi coefficients as translated contractions**: the contraction `c` of
`σ ⊗ σ̌` at `v((m, 1) g)` is `δ_P^{1/2}(m) ⟨σ(m) v(g)⟩`. -/
theorem contraction_eval_levi_mul (A : SmoothRep.{0, uG, uV} ℂ M)
    (v : productInducedCoefficientObject h hU A) (m : M) (g : G × G) :
    TensorProduct.lift (smoothDualPairing A.representation).flip
        (Induction.eval (P.prod P)
          (inducingRepresentation (h.prod h) (hU.prod hU)
            (productLeviObject A A.contragredient)) v (((m : G), (1 : G)) * g)) =
      ((HaarModulus.closedHalfCharacter U hU P h.le_normalizer
          ⟨(m : G), h.levi_le m.2⟩ : ℂˣ) : ℂ) *
        productInducedLeviCoefficient h hU A v g m := by
  let pm : P.prod P := ⟨((m : G), (1 : G)), h.levi_le m.2, P.one_mem⟩
  have hc : Induction.eval (P.prod P)
      (inducingRepresentation (h.prod h) (hU.prod hU)
        (productLeviObject A A.contragredient)) v ((pm : G × G) * g) =
      inducingRepresentation (h.prod h) (hU.prod hU)
        (productLeviObject A A.contragredient) pm
        (Induction.eval (P.prod P)
          (inducingRepresentation (h.prod h) (hU.prod hU)
            (productLeviObject A A.contragredient)) v g) := v.1.2 pm g
  have hq := CompactInduction.contraction_inducing h hU A ⟨(m : G), h.levi_le m.2⟩
    (Induction.eval (P.prod P)
      (inducingRepresentation (h.prod h) (hU.prod hU)
        (productLeviObject A A.contragredient)) v g)
  rw [h.projection_levi] at hq
  exact (congrArg (TensorProduct.lift (smoothDualPairing A.representation).flip) hc).trans hq

/-- **Levi coefficients as translated contractions**:
`⟨σ(m) v(g)⟩ = δ_P^{-1/2}(m) · c(v((m, 1) g))`, where `c` is the contraction of
`σ ⊗ σ̌`. -/
theorem productInducedLeviCoefficient_eq (A : SmoothRep.{0, uG, uV} ℂ M)
    (v : productInducedCoefficientObject h hU A) (g : G × G) (m : M) :
    productInducedLeviCoefficient h hU A v g m =
      ((HaarModulus.closedHalfCharacter U hU P h.le_normalizer
          ⟨(m : G), h.levi_le m.2⟩ : ℂˣ) : ℂ)⁻¹ *
        TensorProduct.lift (smoothDualPairing A.representation).flip
          (Induction.eval (P.prod P)
            (inducingRepresentation (h.prod h) (hU.prod hU)
              (productLeviObject A A.contragredient)) v (((m : G), (1 : G)) * g)) := by
  rw [contraction_eval_levi_mul, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul]

end LeviCoefficient

section CompactContraction

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]
  {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U) (K : OpenSubgroup G)

/-- The fixed functional `F ↦ c(F(1, 1))` on the compact picture, where `c` is the
contraction of `σ ⊗ σ̌`. -/
def productInducedCompactContraction (A : SmoothRep.{0, uG, uV} ℂ M) :
    ProductInducedCompactPicture h K A →ₗ[ℂ] ℂ where
  toFun F := TensorProduct.lift (smoothDualPairing A.representation).flip
    (Induction.eval _ _ F (1 : K.prod K))
  map_add' _ _ := map_add (TensorProduct.lift (smoothDualPairing A.representation).flip) _ _
  map_smul' c _ := map_smul (TensorProduct.lift (smoothDualPairing A.representation).flip) c _

variable {I : Type uI} (ν : I → (M →* ℝ≥0ˣ))
  (hP : IsClosed (P : Set G)) (hK : IsCompact (K : Set G))
  (hν : ∀ i, Continuous (ν i)) (hr : Continuous h.projection) (hU : IsClosed (U : Set G))
  (hPK : ∀ g : G, ∃ p : P, ∃ k : K, g = (p : G) * (k : G))

/-- Removing an unramified twist preserves the contraction at the identity. -/
theorem productInducedCompactContraction_twist (χ : unramifiedCharacters ν)
    (A : SmoothRep.{0, uG, uV} ℂ M)
    (F : productInducedCoefficientObject h hU
      (A.twist χ.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν χ))) :
    productInducedCompactContraction h K A
        (productInducedCompactEquiv ν h K hP hK hν hr hU hPK χ A F) =
      TensorProduct.lift (smoothDualPairing
        (A.twist χ.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν χ)).representation).flip
        (Induction.eval (P.prod P) (inducingRepresentation (h.prod h) (hU.prod hU)
          (productLeviObject (A.twist χ.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν χ))
            (A.twist χ.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν χ)).contragredient))
          F ((1 : K.prod K) : G × G)) := by
  have he := productInducedCompactEquiv_eval ν h K hP hK hν hr hU hPK χ A F 1
  have hp := productCompactTwistTensorEquiv_pairing ν χ A (F.val.val ((1 : K.prod K) : G × G))
  exact (congrArg (TensorProduct.lift (smoothDualPairing A.representation).flip) he).trans hp

end CompactContraction

section Smoothness

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [SecondCountableTopology G]
  {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G))
  (K : OpenSubgroup G) (hP : IsClosed (P : Set G)) (hK : IsCompact (K : Set G))
  {I : Type uI} (ν : I → (M →* ℝ≥0ˣ)) (hν : ∀ i, Continuous (ν i))
  (hr : Continuous h.projection)
  (hPK : ∀ g : G, ∃ p : P, ∃ k : K, g = (p : G) * (k : G))
  (π : IrreducibleAdmissibleRep.{0, uG, uV} (k := ℂ) (G := M))
  {J : Type uJ} [Fintype J] (e : unitaryUnramifiedCharacters ν ≃* (J → Circle))

private theorem scalarSmooth_of_mem_finiteSmoothFamilies'
    {F : (J → Circle) → ℂ}
    (hF : F ∈ finiteSmoothFamilies J ℂ) : IsSmoothFiniteTorusFunction F := by
  obtain ⟨n, f, v, hF⟩ := (mem_finiteSmoothFamilies_iff J ℂ F).mp hF
  change ContDiff ℝ ∞ (fun θ => F (finiteTorusExp θ))
  have heq : (fun θ => F (finiteTorusExp θ)) =
      (fun θ => ∑ i, (f i).val (finiteTorusExp θ) * v i) := by
    funext θ
    simpa only [smul_eq_mul] using hF (finiteTorusExp θ)
  rw [heq]
  exact ContDiff.sum fun i _ =>
    (show ContDiff ℝ ∞ (fun θ => (f i).val (finiteTorusExp θ)) from (f i).property).mul
      contDiff_const

/-- At a torus parameter, the Levi coefficient of a smooth orbit section is
`δ_P^{-1/2}(m)` times the fixed compact contraction of the parameter restriction of
the section translated by `(m, 1) g`. -/
theorem productInducedLeviCoefficient_parameter_eq
    (he : HasLaurentUnitaryCoordinates ν e)
    (q : productInducedSmoothOrbitSections ν π e h hU K hP hK hν hr hPK)
    (g : G × G) (m : M) (z : J → Circle) :
    productInducedLeviCoefficient h hU (unitaryOrbitParameterRepresentative ν π e z).val.obj
        (q.val (unitaryOrbitParameterRepresentative ν π e z)) g m =
      ((HaarModulus.closedHalfCharacter U hU P h.le_normalizer
          ⟨(m : G), h.levi_le m.2⟩ : ℂˣ) : ℂ)⁻¹ *
        productInducedCompactContraction h K π.obj
          (productInducedFamilyRestriction ν e h K hP hK hν hr hU hPK π.obj
            (productInducedOrbitPullback ν π e h hU
              (productInducedSmoothOrbitRepresentation h hU ν π K hP hK hν hr hPK e he
                (((m : G), (1 : G)) * g) q).val) z) := by
  have h1 := productInducedCompactContraction_twist h K ν hP hK hν hr hU hPK
    (unitaryTorusParameter ν e z) π.obj
    ((productInducedSmoothOrbitRepresentation h hU ν π K hP hK hν hr hPK e he
      (((m : G), (1 : G)) * g) q).val (unitaryOrbitParameterRepresentative ν π e z))
  have h2 : Induction.eval _ _
      ((productInducedSmoothOrbitRepresentation h hU ν π K hP hK hν hr hPK e he
        (((m : G), (1 : G)) * g) q).val (unitaryOrbitParameterRepresentative ν π e z))
        ((1 : K.prod K) : G × G) =
      Induction.eval _ _ (q.val (unitaryOrbitParameterRepresentative ν π e z))
        (((m : G), (1 : G)) * g) := by
    exact congrArg (Induction.eval _ _ (q.val (unitaryOrbitParameterRepresentative ν π e z)))
      (one_mul (((m : G), (1 : G)) * g))
  refine (productInducedLeviCoefficient_eq h hU _ _ g m).trans ?_
  congr 1
  exact (congrArg (TensorProduct.lift (smoothDualPairing
    (unitaryOrbitParameterRepresentative ν π e z).val.obj.representation).flip) h2).symm.trans
    h1.symm

/-- **Parameter smoothness of Levi coefficients**: for a smooth orbit section, the
Levi coefficient `z ↦ ⟨σ_z(m) v_z(g)⟩` at fixed `g` and `m` is smooth in the torus
coordinates. -/
theorem isSmoothFiniteTorusFunction_productInducedLeviCoefficient
    (he : HasLaurentUnitaryCoordinates ν e)
    (q : productInducedSmoothOrbitSections ν π e h hU K hP hK hν hr hPK)
    (g : G × G) (m : M) :
    IsSmoothFiniteTorusFunction (fun z =>
      productInducedLeviCoefficient h hU (unitaryOrbitParameterRepresentative ν π e z).val.obj
        (q.val (unitaryOrbitParameterRepresentative ν π e z)) g m) := by
  let qx := productInducedSmoothOrbitRepresentation h hU ν π K hP hK hν hr hPK e he
    (((m : G), (1 : G)) * g) q
  have hfinite := mem_finiteSmoothFamilies_linearMap qx.property.2
    (productInducedCompactContraction h K π.obj)
  have hs := scalarSmooth_of_mem_finiteSmoothFamilies' hfinite
  have heq : (fun z =>
      productInducedLeviCoefficient h hU (unitaryOrbitParameterRepresentative ν π e z).val.obj
        (q.val (unitaryOrbitParameterRepresentative ν π e z)) g m) =
      (fun z => ((HaarModulus.closedHalfCharacter U hU P h.le_normalizer
          ⟨(m : G), h.levi_le m.2⟩ : ℂˣ) : ℂ)⁻¹ *
        productInducedCompactContraction h K π.obj
          (productInducedFamilyRestriction ν e h K hP hK hν hr hU hPK π.obj
            (productInducedOrbitPullback ν π e h hU qx.val) z)) :=
    funext (productInducedLeviCoefficient_parameter_eq h hU K hP hK ν hν hr hPK π e he q g m)
  rw [heq]
  exact contDiff_const.mul hs

end Smoothness

section Orbit

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [SecondCountableTopology G]
  {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G))

omit [SecondCountableTopology G] in
/-- Inducing equivalences preserve Levi coefficients. -/
theorem productInducedLeviCoefficient_transport {A B : SmoothRep.{0, uG, uV} ℂ M}
    (a : A.representation.Equiv B.representation)
    (v : productInducedCoefficientObject h hU A) (g : G × G) (m : M) :
    productInducedLeviCoefficient h hU B (productInducedCoefficientTransport h hU a v) g m =
      productInducedLeviCoefficient h hU A v g m := by
  have heval := productInducedCoefficientTransport_eval h hU a v g
  exact (congrArg (fun t : CoefficientTensor B => coefficientTensorMap B t m) heval).trans
    (congrArg (fun f : LocallyConstant M ℂ => f m) (coefficientTensorMap_congr a _))

variable {I : Type uI} (ν : I → (M →* ℝ≥0ˣ))
  (π : IrreducibleAdmissibleRep.{0, uG, uV} (k := ℂ) (G := M))
  (C : Subgroup M) [C.Normal] (hC : C ≤ Subgroup.center M)
  [MeasurableSpace (M ⧸ C)] (μ : Measure (M ⧸ C)) [μ.IsHaarMeasure]
  (hsq : IsSquareIntegrableModCentralSubgroup C hC π.obj.representation μ)

/-- The Levi coefficient of an orbit section at a discrete-series orbit point,
read at a representative of that point. -/
def unitaryOrbitLeviCoefficient (q : ProductInducedOrbitSections ν π h hU)
    (x : discreteSeriesOrbit C hC μ ν (discreteSeriesClass C hC μ π hsq))
    (g : G × G) (m : M) : ℂ :=
  productInducedLeviCoefficient h hU
    (Classical.choose
      (unitaryOrbitRepresentativeDiscreteSeriesOrbit_surjective ν π C hC μ hsq x)).val.obj
    (q (Classical.choose
      (unitaryOrbitRepresentativeDiscreteSeriesOrbit_surjective ν π C hC μ hsq x))) g m

omit [SecondCountableTopology G] in
/-- For a coherent section, the orbit Levi coefficient is the Levi coefficient at
any representative. -/
theorem unitaryOrbitLeviCoefficient_representative (q : ProductInducedOrbitSections ν π h hU)
    (hq : q ∈ coherentProductInducedOrbitSections ν π h hU)
    (A : UnitaryOrbitRepresentative ν π) (g : G × G) (m : M) :
    unitaryOrbitLeviCoefficient h hU ν π C hC μ hsq q
        (unitaryOrbitRepresentativeDiscreteSeriesOrbit ν π C hC μ hsq A) g m =
      productInducedLeviCoefficient h hU A.val.obj (q A) g m := by
  let B := Classical.choose (unitaryOrbitRepresentativeDiscreteSeriesOrbit_surjective
    ν π C hC μ hsq (unitaryOrbitRepresentativeDiscreteSeriesOrbit ν π C hC μ hsq A))
  have hB : unitaryOrbitRepresentativeDiscreteSeriesOrbit ν π C hC μ hsq B =
      unitaryOrbitRepresentativeDiscreteSeriesOrbit ν π C hC μ hsq A :=
    Classical.choose_spec (unitaryOrbitRepresentativeDiscreteSeriesOrbit_surjective
      ν π C hC μ hsq (unitaryOrbitRepresentativeDiscreteSeriesOrbit ν π C hC μ hsq A))
  have hclass : (Quotient.mk _ B.val : SmoothDualClass.{0, uG, uV} (k := ℂ) (G := M)) =
      Quotient.mk _ A.val := congrArg (fun y => y.val.val) hB
  let a : B.val.obj.representation.Equiv A.val.obj.representation :=
    SmoothRep.equivOfIso ((irreducibleAdmissibleProperty (k := ℂ) (G := M)).ι.mapIso
      (Classical.choice (Quotient.exact hclass)))
  have ht := productInducedLeviCoefficient_transport h hU a (q B) g m
  rw [← hq B A a] at ht
  exact ht.symm

variable (K : OpenSubgroup G) (hP : IsClosed (P : Set G)) (hK : IsCompact (K : Set G))
  (hν : ∀ i, Continuous (ν i)) (hr : Continuous h.projection)
  (hPK : ∀ g : G, ∃ p : P, ∃ k : K, g = (p : G) * (k : G))
  {J : Type uJ} [Fintype J] (e : unitaryUnramifiedCharacters ν ≃* (J → Circle))

/-- **Parameter smoothness on the orbit**: the orbit Levi coefficient of a smooth
section, pulled back to the torus coordinates, is smooth. -/
theorem isSmoothFiniteTorusFunction_unitaryOrbitLeviCoefficient
    (he : HasLaurentUnitaryCoordinates ν e)
    (q : productInducedSmoothOrbitSections ν π e h hU K hP hK hν hr hPK)
    (g : G × G) (m : M) :
    IsSmoothFiniteTorusFunction (fun z =>
      unitaryOrbitLeviCoefficient h hU ν π C hC μ hsq q.val
        (discreteSeriesOrbitMap C hC μ ν (discreteSeriesClass C hC μ π hsq) (e.symm z)) g m) := by
  have heq : (fun z =>
      unitaryOrbitLeviCoefficient h hU ν π C hC μ hsq q.val
        (discreteSeriesOrbitMap C hC μ ν (discreteSeriesClass C hC μ π hsq) (e.symm z)) g m) =
      (fun z => productInducedLeviCoefficient h hU
        (unitaryOrbitParameterRepresentative ν π e z).val.obj
        (q.val (unitaryOrbitParameterRepresentative ν π e z)) g m) :=
    funext fun z => unitaryOrbitLeviCoefficient_representative h hU ν π C hC μ hsq q.val
      q.property.1 (unitaryOrbitParameterRepresentative ν π e z) g m
  rw [heq]
  exact isSmoothFiniteTorusFunction_productInducedLeviCoefficient h hU K hP hK ν hν hr hPK π e
    he q g m

/-- **Continuity on the orbit** of the Levi coefficient of a smooth section, for
continuous torus coordinates. -/
theorem continuous_unitaryOrbitLeviCoefficient
    (he : HasLaurentUnitaryCoordinates ν e) (hec : Continuous e)
    (q : productInducedSmoothOrbitSections ν π e h hU K hP hK hν hr hPK)
    (g : G × G) (m : M) :
    Continuous (fun x : discreteSeriesOrbit C hC μ ν (discreteSeriesClass C hC μ π hsq) =>
      unitaryOrbitLeviCoefficient h hU ν π C hC μ hsq q.val x g m) := by
  apply (isOpenQuotientMap_discreteSeriesOrbitMap C hC μ ν
    (discreteSeriesClass C hC μ π hsq)).isQuotientMap.continuous_iff.mpr
  have ht := (isSmoothFiniteTorusFunction_unitaryOrbitLeviCoefficient
    h hU ν π C hC μ hsq K hP hK hν hr hPK e he q g m).continuous.comp hec
  simpa only [Function.comp_def, e.symm_apply_apply] using ht

end Orbit

end Langlands.Plancherel
