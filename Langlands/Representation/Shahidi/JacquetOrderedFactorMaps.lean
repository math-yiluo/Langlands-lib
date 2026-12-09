import Langlands.Representation.Shahidi.OrderedJacquetStages
import Langlands.Representation.Parabolic.ThreeBlockRegroupingAssembly

/-!
# Transport of the factors in ordered Jacquet evaluations

Equal block shapes give the same normalized product. An explicit family
of inner equivalences can be used before flattening the outer induction.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Parabolic

open GeneralLinear Geometric FiniteTensor

universe uF uV uW

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData)
  {N : ℕ} {B D : BlockShape N}

/-- Transport a bundled product along equality of its ordered block shape. -/
def normalizedProductShapeEquiv (h : B = D)
    (σ : letI := T.topology; ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (D.size i) F.Carrier)) :
    letI := T.topology
    Representation.Equiv
      ((T.normalizedProductInductionFunctor B).obj (h.symm ▸ σ)).representation
      ((T.normalizedProductInductionFunctor D).obj σ).representation := by
  cases h
  exact Representation.Equiv.refl _

variable (S : BlockRefinement D)
  (e : ((j : Fin D.length) × Fin (S j).length) ≃ Fin B.length)
  (hs : ∀ a, (S a.1).size a.2 = B.size (e a))
  (σ : letI := T.topology; ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (B.size i) F.Carrier))

/-- The bundled inducing factors of one block of an ordered refinement. -/
abbrev orderedRefinementInnerFamily (i : Fin D.length) :
    letI := T.topology
    ∀ j, SmoothRep.{0, uF, uV} ℂ (GeneralLinear ((S i).size j) F.Carrier) :=
  letI := T.topology
  fun j => (hs ⟨i, j⟩).symm ▸ σ (e ⟨i, j⟩)

private abbrev actualFactors := orderedRefinementTensorFactors F T B D S e hs σ

set_option maxHeartbeats 600000 in
/-- The bundled inner product has the actual block function carrier. -/
def orderedInnerObjectsEquiv (i : Fin D.length) :
    letI := T.topology
    Representation.Equiv
      ((T.normalizedProductInductionFunctor (S i)).obj
        (orderedRefinementInnerFamily F T S e hs σ i)).representation
      (RefinedInductionTensor.blockRepresentations F T D S (actualFactors F T S e hs σ) i) :=
  letI := T.topology
  T.normalizedProductInductionObjEquiv (S i) (orderedRefinementInnerFamily F T S e hs σ i)

set_option maxHeartbeats 600000 in
/-- Identify an ordered inner product using equality of the inner shape
and of the transported family. -/
def orderedInnerShapeEquiv (i : Fin D.length) {C : BlockShape (D.size i)} (h : S i = C)
    (τ : letI := T.topology; ∀ j, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (C.size j) F.Carrier))
    (hτ : letI := T.topology; orderedRefinementInnerFamily F T S e hs σ i = h.symm ▸ τ) :
    letI := T.topology
    Representation.Equiv
      ((T.normalizedProductInductionFunctor (S i)).obj (orderedRefinementInnerFamily F T S e hs σ i)).representation
      (T.normalizedProductInduced C (fun j => (τ j).representation)) :=
  letI := T.topology
  equivTrans (T.normalizedProductInductionFamilyEqEquiv (S i) hτ)
    (equivTrans (normalizedProductShapeEquiv F T h τ) (T.normalizedProductInductionObjEquiv C τ))

/-- Identify an ordered inner product with an equivalent representation
after transporting the shape and the factor family. -/
def orderedInnerEquiv (i : Fin D.length) {C : BlockShape (D.size i)} (h : S i = C)
    (τ : letI := T.topology; ∀ j, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (C.size j) F.Carrier))
    (hτ : letI := T.topology; orderedRefinementInnerFamily F T S e hs σ i = h.symm ▸ τ)
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {ω : Representation ℂ (GeneralLinear (D.size i) F.Carrier) W}
    (Q : letI := T.topology;
      Representation.Equiv (T.normalizedProductInduced C (fun j => (τ j).representation)) ω) :
    letI := T.topology
    Representation.Equiv
      ((T.normalizedProductInductionFunctor (S i)).obj (orderedRefinementInnerFamily F T S e hs σ i)).representation ω :=
  letI := T.topology
  equivTrans (orderedInnerShapeEquiv F T S e hs σ i h τ hτ) Q

private def shapePullbackForms {C C' : BlockShape N} (h : C = C')
    (τ : letI := T.topology; ∀ j, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (C'.size j) F.Carrier))
    (ℓ : letI := T.topology; ∀ j, (τ j : Type uV) →ₗ[ℂ] ℂ) :
    letI := T.topology
    ∀ j, ((h.symm ▸ τ : ∀ k, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (C.size k) F.Carrier))
      j : Type uV) →ₗ[ℂ] ℂ := by
  cases h
  exact ℓ

/-- Pull back forms through the chosen shape and family transports. -/
def orderedInnerShapeForms (i : Fin D.length) {C : BlockShape (D.size i)} (h : S i = C)
    (τ : letI := T.topology; ∀ j, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (C.size j) F.Carrier))
    (hτ : letI := T.topology; orderedRefinementInnerFamily F T S e hs σ i = h.symm ▸ τ)
    (ℓ : letI := T.topology; ∀ j, (τ j : Type uV) →ₗ[ℂ] ℂ) :
    letI := T.topology
    ∀ j, (orderedRefinementInnerFamily F T S e hs σ i j : Type uV) →ₗ[ℂ] ℂ :=
  letI := T.topology
  fun j => (congrFun hτ j).symm ▸ shapePullbackForms F T h τ ℓ j

private abbrev evaluateProduct {r : ℕ} (C : BlockShape r)
    (τ : letI := T.topology; ∀ j, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (C.size j) F.Carrier))
    (g : GeneralLinear r F.Carrier) :=
  letI := T.topology
  letI := T.generalLinearTopologicalGroup r
  Induction.FiniteProductTensorBijective.evalLinear (C.parabolic F.Carrier)
    (twist (T.parabolicHalfModulus C)
      ((C.blockTensor (fun j => (τ j).representation)).comp (C.leviProjection F.Carrier))) g

set_option maxHeartbeats 600000 in
/-- Transport across equal shapes and families commutes with the product
functional on evaluations at the same element. -/
theorem orderedInnerShapeEquiv_symm_functional_eval
    (i : Fin D.length) {C : BlockShape (D.size i)} (h : S i = C)
    (τ : letI := T.topology; ∀ j, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (C.size j) F.Carrier))
    (hτ : letI := T.topology; orderedRefinementInnerFamily F T S e hs σ i = h.symm ▸ τ)
    (ℓ : letI := T.topology; ∀ j, (τ j : Type uV) →ₗ[ℂ] ℂ)
    (g : GeneralLinear (D.size i) F.Carrier) :
    letI := T.topology
    ∀ f, productFunctional (orderedInnerShapeForms F T S e hs σ i h τ hτ ℓ)
      (evaluateProduct F T (S i) (orderedRefinementInnerFamily F T S e hs σ i) g
        ((orderedInnerShapeEquiv F T S e hs σ i h τ hτ).symm f)) =
      productFunctional ℓ (evaluateProduct F T C τ g f) := by
  cases h
  change orderedRefinementInnerFamily F T S e hs σ i = τ at hτ
  subst τ
  intro f
  rfl

set_option maxHeartbeats 600000 in
/-- Under the chosen inner equivalence, the transported form is computed
by evaluating the corresponding section of the equal-shape product. -/
theorem orderedInnerEquiv_symm_functional_eval
    (i : Fin D.length) {C : BlockShape (D.size i)} (h : S i = C)
    (τ : letI := T.topology; ∀ j, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (C.size j) F.Carrier))
    (hτ : letI := T.topology; orderedRefinementInnerFamily F T S e hs σ i = h.symm ▸ τ)
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (ω : Representation ℂ (GeneralLinear (D.size i) F.Carrier) W)
    (Q : letI := T.topology;
      Representation.Equiv (T.normalizedProductInduced C (fun j => (τ j).representation)) ω)
    (ℓ : letI := T.topology; ∀ j, (τ j : Type uV) →ₗ[ℂ] ℂ)
    (g : GeneralLinear (D.size i) F.Carrier) :
    letI := T.topology
    ∀ v, productFunctional (orderedInnerShapeForms F T S e hs σ i h τ hτ ℓ)
      (evaluateProduct F T (S i) (orderedRefinementInnerFamily F T S e hs σ i) g
        ((orderedInnerEquiv F T S e hs σ i h τ hτ (ω := ω) Q).symm v)) =
      productFunctional ℓ (evaluateProduct F T C τ g (Q.symm v)) :=
  letI := T.topology
  fun v => orderedInnerShapeEquiv_symm_functional_eval F T S e hs σ i h τ hτ ℓ g (Q.symm v)

variable (hc : ∀ i j x, D.index i ((S i).index j x) =
  B.index (e ⟨i, j⟩) (Fin.cast (hs ⟨i, j⟩) x))
variable {V : Fin D.length → Type uW} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
variable (ρ : ∀ i, Representation ℂ (GeneralLinear (D.size i) F.Carrier) (V i))

/-- Compare the specified outer factors with the actual inner sections. -/
abbrev orderedActualFactorEquiv
    (E : letI := T.topology; ∀ i, Representation.Equiv
      ((T.normalizedProductInductionFunctor (S i)).obj (orderedRefinementInnerFamily F T S e hs σ i)).representation (ρ i)) :
    letI := T.topology; ∀ i, Representation.Equiv (ρ i)
      (RefinedInductionTensor.blockRepresentations F T D S (actualFactors F T S e hs σ) i) :=
  letI := T.topology
  fun i => equivTrans (equivSymm (E i)) (orderedInnerObjectsEquiv F T S e hs σ i)

set_option maxHeartbeats 600000 in
/-- The inner evaluation forms on the supplied outer factors. -/
def orderedActualFactorForms
    (E : letI := T.topology; ∀ i, Representation.Equiv
      ((T.normalizedProductInductionFunctor (S i)).obj (orderedRefinementInnerFamily F T S e hs σ i)).representation (ρ i))
    (ℓ : letI := T.topology; ∀ j, (σ j : Type uV) →ₗ[ℂ] ℂ)
    (m : D.Levi F.Carrier) : ∀ i, V i →ₗ[ℂ] ℂ :=
  letI := T.topology
  fun i => ((productFunctional (orderedRefinementFactorForm F T B D S e hs σ ℓ i)).comp
        (orderedRefinementInnerEval F T B D S e hs σ m i)).comp
      (orderedActualFactorEquiv F T S e hs σ ρ E i).toLinearEquiv.toLinearMap

set_option maxHeartbeats 900000 in
/-- Flatten after identifying the specified factors with the actual inner products. -/
def orderedNestedToFlatWithFactors
    (E : letI := T.topology; ∀ i, Representation.Equiv
      ((T.normalizedProductInductionFunctor (S i)).obj (orderedRefinementInnerFamily F T S e hs σ i)).representation (ρ i)) :
    letI := T.topology
    Representation.Equiv (T.normalizedProductInduced D ρ)
      (T.normalizedProductInduced B (fun i => (σ i).representation)) :=
  letI := T.topology
  let A := actualFactors F T S e hs σ
  let R : Representation.Equiv (T.normalizedProductInduced D ρ)
      (T.normalizedParabolicInduced D (RefinedInductionTensor.externalRepresentation F T D S A)) :=
    T.normalizedProductInducedEquiv D (V := V) (W := RefinedInductionTensor.BlockFunctions F T D S A)
      (σ := ρ) (τ := RefinedInductionTensor.blockRepresentations F T D S A)
      (orderedActualFactorEquiv F T S e hs σ ρ E)
  equivTrans R (orderedNestedToFlat F T B D S e hs σ hc)

set_option maxHeartbeats 600000 in
/-- Scalar evaluation in the common ordered model with specified factor maps. -/
def orderedNestedScalar
    (E : letI := T.topology; ∀ i, Representation.Equiv
      ((T.normalizedProductInductionFunctor (S i)).obj (orderedRefinementInnerFamily F T S e hs σ i)).representation (ρ i))
    (ℓ : letI := T.topology; ∀ j, (σ j : Type uV) →ₗ[ℂ] ℂ)
    (f : letI := T.topology; Induction.SmoothFunctions (D.parabolic F.Carrier)
      (twist (T.parabolicHalfModulus D) ((D.blockTensor ρ).comp (D.leviProjection F.Carrier))))
    (g : GeneralLinear N F.Carrier) : ℂ :=
  letI := T.topology
  productFunctional ℓ (evaluateProduct F T B σ g
    (orderedNestedToFlatWithFactors F T S e hs σ hc ρ E f))

set_option maxHeartbeats 1200000 in
/-- Evaluation against the flattened product form after the specified factor
equivalences acts on the original outer tensor by the pullback inner forms. -/
theorem orderedNestedToFlatWithFactors_productFunctional_eval
    (E : letI := T.topology; ∀ i, Representation.Equiv
      ((T.normalizedProductInductionFunctor (S i)).obj (orderedRefinementInnerFamily F T S e hs σ i)).representation (ρ i))
    (ℓ : letI := T.topology; ∀ j, (σ j : Type uV) →ₗ[ℂ] ℂ)
    (m : D.Levi F.Carrier) (g : GeneralLinear N F.Carrier) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup N
    ∀ f : Induction.SmoothFunctions (D.parabolic F.Carrier)
        (twist (T.parabolicHalfModulus D) ((D.blockTensor ρ).comp (D.leviProjection F.Carrier))),
      orderedNestedScalar F T S e hs σ hc ρ E ℓ f (D.leviEmbedding F.Carrier m * g) =
      (T.leviHalfModulus D m : ℂ) * productFunctional (orderedActualFactorForms F T S e hs σ ρ E ℓ m)
        (Induction.eval (D.parabolic F.Carrier)
          (twist (T.parabolicHalfModulus D) ((D.blockTensor ρ).comp (D.leviProjection F.Carrier))) f g) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  intro f
  let A := actualFactors F T S e hs σ
  let E' := orderedActualFactorEquiv F T S e hs σ ρ E
  let R := T.normalizedProductInducedEquiv D (V := V) (W := RefinedInductionTensor.BlockFunctions F T D S A)
    (σ := ρ) (τ := RefinedInductionTensor.blockRepresentations F T D S A) E'
  let L := fun i => (productFunctional (orderedRefinementFactorForm F T B D S e hs σ ℓ i)).comp
    (orderedRefinementInnerEval F T B D S e hs σ m i)
  let δ : ℂ := T.leviHalfModulus D m
  let x := Induction.eval (D.parabolic F.Carrier)
    (twist (T.parabolicHalfModulus D) ((D.blockTensor ρ).comp (D.leviProjection F.Carrier))) f g
  exact (orderedNestedToFlat_productFunctional_eval F T B D S e hs σ hc ℓ m g (R f)).trans
    (congrArg (δ * ·) (productFunctional_map L (fun i => (E' i).toLinearEquiv.toLinearMap) x))

set_option maxHeartbeats 1300000 in
/-- At an outer Levi entry with half modulus one, the pulled-back inner
forms directly evaluate the original section. -/
theorem orderedNestedToFlatWithFactors_eval_of_pullback
    (E : letI := T.topology; ∀ i, Representation.Equiv
      ((T.normalizedProductInductionFunctor (S i)).obj (orderedRefinementInnerFamily F T S e hs σ i)).representation (ρ i))
    (ℓ : letI := T.topology; ∀ j, (σ j : Type uV) →ₗ[ℂ] ℂ)
    (m : D.Levi F.Carrier) (g : GeneralLinear N F.Carrier)
    (hδ : T.leviHalfModulus D m = 1) (L : ∀ i, V i →ₗ[ℂ] ℂ)
    (hL : orderedActualFactorForms F T S e hs σ ρ E ℓ m = L) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup N
    ∀ f : Induction.SmoothFunctions (D.parabolic F.Carrier)
        (twist (T.parabolicHalfModulus D) ((D.blockTensor ρ).comp (D.leviProjection F.Carrier))),
      orderedNestedScalar F T S e hs σ hc ρ E ℓ f (D.leviEmbedding F.Carrier m * g) =
      productFunctional L (Induction.eval (D.parabolic F.Carrier)
        (twist (T.parabolicHalfModulus D) ((D.blockTensor ρ).comp (D.leviProjection F.Carrier))) f g) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  intro f
  let x := Induction.eval (D.parabolic F.Carrier)
    (twist (T.parabolicHalfModulus D) ((D.blockTensor ρ).comp (D.leviProjection F.Carrier))) f g
  have h := orderedNestedToFlatWithFactors_productFunctional_eval F T S e hs σ hc ρ E ℓ m g f
  have hu : (T.leviHalfModulus D m : ℂ) = 1 := congrArg (fun u : ℂˣ => (u : ℂ)) hδ
  exact h.trans ((congrArg (· * _) hu).trans ((one_mul _).trans
    (congrArg (fun k => productFunctional k x) hL)))

end Langlands.Parabolic
