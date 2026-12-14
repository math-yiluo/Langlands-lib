import Langlands.BaseChange.Unitary.SimilitudeModelCopy
import Langlands.Algebra.BrauerSemilinear

/-! # Changing the universe of a cyclic base change datum -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
open Langlands.LocalField Langlands.Brauer Topology
open scoped TensorProduct
namespace Langlands.BaseChange.Unitary.ModelCopy
universe s r u v z w a b

-- The semilinear transport in SimilitudeGlobalRealizationCyclic, with independent universes.
section Transport

variable {F K A B : Type*} [Field F] [Field K]
  [CommRing A] [CommRing B] [Algebra F A] [Algebra K B]

/-- Transport scalar-linear automorphisms along a scalar-compatible ring equivalence. -/
def cyclicAut (α : F ≃+* K) (e : A ≃+* B)
    (he : ∀ x : F, e (algebraMap F A x) = algebraMap K B (α x)) :
    (A ≃ₐ[F] A) →* (B ≃ₐ[K] B) where
  toFun g := AlgEquiv.ofRingEquiv (f := e.symm.trans (g.toRingEquiv.trans e)) fun x => by
    change e (g (e.symm (algebraMap K B x))) = algebraMap K B x
    rw [← α.apply_symm_apply x, ← he, e.symm_apply_apply, g.commutes]
  map_one' := by
    ext x
    exact e.apply_symm_apply x
  map_mul' g h := by
    ext x
    change e (g (h (e.symm x))) = e (g (e.symm (e (h (e.symm x)))))
    rw [e.symm_apply_apply]

@[simp]
theorem cyclicAut_apply (α : F ≃+* K) (e : A ≃+* B)
    (he : ∀ x : F, e (algebraMap F A x) = algebraMap K B (α x))
    (g : A ≃ₐ[F] A) (x : B) :
    cyclicAut α e he g x = e (g (e.symm x)) := rfl

theorem cyclicAut_cyclic [Module.Finite K B] [IsReduced B]
    (α : F ≃+* K) (e : A ≃+* B)
    (he : ∀ x : F, e (algebraMap F A x) = algebraMap K B (α x))
    {g : A ≃ₐ[F] A} {l : ℕ} (hg : IsCyclicAlgebra g l) :
    IsCyclicAlgebra (cyclicAut α e he g) l := by
  have hr := Algebra.finrank_eq_of_equiv_equiv α e (RingHom.ext fun x => (he x).symm)
  refine ⟨inferInstance, hr.symm.trans hg.2.1, inferInstance, ?_, ?_⟩
  · rw [orderOf_injective _ _ g, hg.2.2.2.1]
    intro g₁ g₂ h
    ext x
    have hx := congrArg (fun t : B ≃ₐ[K] B => t (e x)) h
    exact e.injective (by simpa only [cyclicAut_apply, e.symm_apply_apply] using hx)
  · intro y hy
    have hx : g (e.symm y) = e.symm y := e.injective (by simpa using hy)
    obtain ⟨x, hx⟩ := hg.2.2.2.2 _ hx
    exact ⟨α x, (he x).symm.trans (by rw [hx, e.apply_symm_apply])⟩

end Transport

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] (X : Copy.{r,s} F)
    (P : UnramifiedEtaleCoordinates.{a,b} F) (Y : ∀ i, Copy.{b,s} (P.B i))

instance charZero : CharZero X.K := X.equiv.toRingHom.charZero

/-- Copy the component field as an algebra over the new base. -/
@[instance_reducible] def copyAlgebra (i : P.I) : Algebra X.K (Y i).K :=
  ((Y i).equiv.symm.toRingHom.comp ((algebraMap F (P.B i)).comp X.equiv.toRingHom)).toAlgebra

theorem copyAlgebra_map (i : P.I) (x : X.K) : letI := copyAlgebra X P Y i
    (Y i).equiv (algebraMap X.K (Y i).K x) = algebraMap F (P.B i) (X.equiv x) :=
  (Y i).equiv.apply_symm_apply _

/-- Product of the copied unramified fields. -/
def extension : UnramifiedEtaleCoordinates.{max a s,s} X.K where
  I := ULift.{s} P.I
  B i := (Y i.down).K
  algebra i := copyAlgebra X P Y i.down
  finiteOver i := by
    let := copyAlgebra X P Y i.down
    apply Module.finite_of_finrank_pos
    rw [Algebra.finrank_eq_of_equiv_equiv X.equiv (Y i.down).equiv
      (RingHom.ext fun x => (copyAlgebra_map X P Y i.down x).symm)]
    exact Module.finrank_pos
  localData i := LocalFieldData.ofInstances _
  unramified i x := by
    let := copyAlgebra X P Y i.down
    exact ((Y i.down).valuation_eq _).symm.trans
      ((congrArg (P.localData i.down).discreteValuation (copyAlgebra_map X P Y i.down x)).trans
      ((P.unramified i.down _).trans (X.valuation_eq x)))

/-- Multipliers on the copied extension. -/
def multiplier : (extension X P Y).L ≃+* P.L := product Y

theorem multiplier_map (x : X.K) :
    multiplier X P Y (algebraMap X.K (extension X P Y).L x) =
      algebraMap F P.L (X.equiv x) := funext fun i => copyAlgebra_map X P Y i x

theorem multiplier_symm_map (x : F) :
    (multiplier X P Y).symm (algebraMap F P.L x) =
      algebraMap X.K (extension X P Y).L (X.equiv.symm x) := by
  apply (multiplier X P Y).injective
  rw [RingEquiv.apply_symm_apply, multiplier_map, RingEquiv.apply_symm_apply]

variable {n : ℕ} (D : UnramifiedSimilitudeDatum.{u,v,w,z,a,b,r} F n)
  (A : ∀ i, Copy.{b,s} (D.extension.B i)) (B : ∀ i, Copy.{v,s} (D.base.unitary.B i))
  (C : ∀ i, Copy.{w,s} (D.upper.unitary.B i))

abbrev base := model D.base X.equiv X.continuous X.continuous_symm B
abbrev upper := model D.upper (multiplier X D.extension A) (continuous_product A)
  (continuous_product_symm A) C

def baseCoeff : (base X D B).M ≃+* D.base.M := product B
def upperCoeff : (upper X D A C).M ≃+* D.upper.M := product C

theorem baseScalar (x : X.K) : baseCoeff X D B ((base X D B).scalar x) =
    D.base.scalar (X.equiv x) := (product B).apply_symm_apply _

theorem upperScalar (x : (extension X D.extension A).L) :
    upperCoeff X D A C ((upper X D A C).scalar x) =
      D.upper.scalar (multiplier X D.extension A x) := (product C).apply_symm_apply _

def extend : (base X D B).M →+* (upper X D A C).M :=
  (upperCoeff X D A C).symm.toRingHom.comp (D.coefficientExtend.comp (baseCoeff X D B).toRingHom)

theorem extend_apply (x : (base X D B).M) : upperCoeff X D A C (extend X D A B C x) =
    D.coefficientExtend (baseCoeff X D B x) := (upperCoeff X D A C).apply_symm_apply _

/-- The copied datum with its generator and tensor coordinates conjugated by the copy maps. -/
def datum : UnramifiedSimilitudeDatum.{max u s,s,s,max z s,max a s,s,s} X.K n where
  base := base X D B
  quadratic := by
    let := (base X D B).scalar.toAlgebra
    let := D.base.scalar.toAlgebra
    exact (Algebra.finrank_eq_of_equiv_equiv X.equiv (baseCoeff X D B)
      (RingHom.ext fun x => (baseScalar X D B x).symm)).trans D.quadratic
  extension := extension X D.extension A
  degree := D.degree
  generator := cyclicAut X.equiv.symm (multiplier X D.extension A).symm
    (multiplier_symm_map X D.extension A) D.generator
  cyclic := cyclicAut_cyclic _ _ _ D.cyclic
  upper := upper X D A C
  coefficientExtend := extend X D A B C
  componentSource i := ⟨D.componentSource i.down⟩
  componentExtend i := (C i.down).equiv.symm.toRingHom.comp
    ((D.componentExtend i.down).comp (B _).equiv.toRingHom)
  coefficientExtend_apply x i := congrArg (C i.down).equiv.symm
    (D.coefficientExtend_apply (baseCoeff X D B x) i.down)
  coefficientExtend_closed := by
    let a : (base X D B).M ≃ₜ D.base.M :=
      ⟨(baseCoeff X D B).toEquiv, continuous_product B, continuous_product_symm B⟩
    let c : (upper X D A C).M ≃ₜ D.upper.M :=
      ⟨(upperCoeff X D A C).toEquiv, continuous_product C, continuous_product_symm C⟩
    exact c.symm.isClosedEmbedding.comp (D.coefficientExtend_closed.comp a.isClosedEmbedding)
  coefficientExtend_conj x := by
    apply (upperCoeff X D A C).injective
    rw [extend_apply]
    exact (congrArg D.coefficientExtend (product_conjugation D.base.unitary B x)).trans
      ((D.coefficientExtend_conj _).trans
        ((congrArg D.upper.unitary.coefficientConjugation (extend_apply X D A B C x).symm).trans
          (product_conjugation D.upper.unitary C _).symm))
  coefficientExtend_scalar x := by
    apply (upperCoeff X D A C).injective
    rw [extend_apply, baseScalar, D.coefficientExtend_scalar, upperScalar, multiplier_map]
  tensorCoordinates := by
    letI := (base X D B).scalar.toAlgebra
    letI := D.base.scalar.toAlgebra
    exact (tensorSemilinearEquiv X.equiv (multiplier X D.extension A) (baseCoeff X D B)
      (multiplier_map X D.extension A) (baseScalar X D B)).trans
        (D.tensorCoordinates.trans (upperCoeff X D A C).symm)
  tensorCoordinates_tmul x m := by
    let := D.base.scalar.toAlgebra
    apply (upperCoeff X D A C).injective
    change upperCoeff X D A C ((upperCoeff X D A C).symm
      (D.tensorCoordinates (multiplier X D.extension A x ⊗ₜ[F] baseCoeff X D B m))) = _
    rw [RingEquiv.apply_symm_apply, D.tensorCoordinates_tmul, map_mul, upperScalar, extend_apply]

end Langlands.BaseChange.Unitary.ModelCopy
