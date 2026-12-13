import Langlands.Algebra.CentralSimple.UnitaryEmbeddingNormObstruction
import Langlands.BaseChange.Unitary.SimilitudeGramNormCoordinates
import Langlands.BaseChange.Unitary.SimilitudeNormFibreCohomologyCoordinates
import Langlands.ClassFieldTheory.Global.Artin.IdeleNormComparison
import Langlands.Global.SimilitudeNormMultiplier

/-! # The obstruction of an ordinary similitude Gram -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.Algebra (tensorNormUnits)
open Langlands.CentralSimple Langlands.CentralSimple.UnitaryPoints
open Langlands.ClassFieldTheory.Global
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.GroupScheme
open Langlands.GroupScheme.SU3Root (conjugation conjugation_unique)
open Langlands.ReducedNorm Langlands.Shimura Langlands.Shimura.AlgebraInvolution.SchemeModel
open scoped CategoryTheory.MonObj IsMulCommutative TensorProduct

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

variable {k M L B K P : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  [Field K] [NumberField K] [Field P] [NumberField P]
  [Algebra k K] [Algebra K P] [Algebra M P] [Algebra k P]
  [IsScalarTower k K P] [IsScalarTower k M P] [Algebra.IsQuadraticExtension K P]
  [FiniteDimensional k K] [FiniteDimensional K P]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution

variable {g : RationalGroupPoints k (globalSimilitudeGroup D.basis D.involution.involution)}
  (C : SimilitudeRegularCentralizerFields D K P g)

private def centralizerCMEmbedding : P →ₐ[M] B where
  toRingHom := ((Subalgebra.val _).comp C.centralizer.toAlgHom).toRingHom
  commutes' := C.centralizerCM

private def cmCompositum : M ⊗[k] K ≃ₐ[M] P where
  toRingEquiv := ((Algebra.TensorProduct.comm k M K).trans C.compositum).toRingEquiv
  commutes' := C.fromCM

omit [NumberField K] [NumberField P] [Algebra.IsQuadraticExtension K P]
  [FiniteDimensional k K] [FiniteDimensional K P] in
private theorem gramFixedUnits_val_eq_tensorMap {R : Type} [CommRing R] [Algebra k R]
    (a : (FixedAlgebra k K R)ˣ) :
    (gramFixedUnits C.centralizer a).val =
      Algebra.TensorProduct.map (AlgHom.id R R)
        (((centralizerCMEmbedding D C).restrictScalars k).comp (IsScalarTower.toAlgHom k K P))
        (Algebra.TensorProduct.comm k K R a.val) := by
  let j : FixedAlgebra k K R →ₐ[K] CentralizerAlgebra k K P R := Algebra.TensorProduct.includeRight
  let f := Algebra.TensorProduct.map (AlgHom.id k R)
    (((centralizerCMEmbedding D C).restrictScalars k).comp (IsScalarTower.toAlgHom k K P))
  have h : (gramCentralizerInclusion C.centralizer).comp (j.restrictScalars k) =
      f.comp (Algebra.TensorProduct.comm k K R).toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro x r
    change gramCentralizerInclusion C.centralizer ((1 : P) ⊗ₜ[K] (x ⊗ₜ[k] r)) =
      r ⊗ₜ[k] (C.centralizer (algebraMap K P x)).val
    rw [gramCentralizerInclusion_tmul, one_mul]
  exact DFunLike.congr_fun h a.val

set_option maxHeartbeats 600000 in
omit [NumberField K] [NumberField P] [Algebra.IsQuadraticExtension K P] [FiniteDimensional K P] in
/-- The determinant norm of a fixed Gram parameter is a quadratic norm from
the centre. This holds over any commutative coefficient algebra. -/
theorem exists_tensorNorm_eq_of_ordinaryGram {R : Type} [CommRing R] [Algebra k R]
    (w : (R ⊗[k] B)ˣ) (a : (FixedAlgebra k K R)ˣ)
    (ha : gramFixedUnits C.centralizer a = ((s).baseChange R).leftGram w) :
    ∃ z : (M ⊗[k] R)ˣ, tensorNormUnits k M R z = tensorNormUnits k K R a := by
  let : FiniteDimensional M B := .of_finrank_pos (D.degree ▸ pow_pos D.rank_pos 2)
  let : Algebra.IsCentral M B := D.central
  let : IsSimpleRing B := D.simple
  let embedding := centralizerCMEmbedding D C
  let e := cmCompositum D C
  let fixedMap := IsScalarTower.toAlgHom k K P
  let : FiniteDimensional M P :=
    FiniteDimensional.of_injective embedding.toLinearMap embedding.injective
  have hP : Module.finrank M P = n := by
    rw [← e.toLinearEquiv.finrank_eq, Module.finrank_baseChange, C.rank]
  have hε (x : K) : e ((1 : M) ⊗ₜ[k] x) = fixedMap x := C.fromFixed x
  have hs (m : M) : asFirstKind (s) (algebraMap M B m) = algebraMap M B (conjugation k M m) := by
    change (s) (algebraMap M B m) = _
    rw [← conjugation_unique k M _ (cmConjugation_ne_one k M)]
    exact D.involution.onCenter m
  obtain ⟨d, hd, hn⟩ := unitaryEmbeddingNormObstruction k M B K P (asFirstKind (s)) hs
    (D.degree.trans (congrArg (fun m => m ^ 2) hP).symm) embedding e fixedMap hε 1
      (asFirstKind (s)).map_one
  have hd' : d = 1 := by
    apply Units.ext
    apply (algebraMap k M).injective
    change algebraMap k M (d : k) = algebraMap k M 1
    change algebraMap k M (d : k) = reducedNorm M B M 1 at hd
    simpa only [map_one] using hd
  let a' := Units.map (Algebra.TensorProduct.comm k K R).toMonoidHom a
  have hGram :
      ((1 : R) ⊗ₜ[k] ((1 : Bˣ) : B)) *
          Algebra.TensorProduct.map (AlgHom.id R R) ((embedding.restrictScalars k).comp fixedMap) a'.val =
        w.val * (asFirstKind (s)).baseChange R w.val := by
    change (1 : R ⊗[k] B) * _ = _
    rw [_root_.one_mul]
    exact (gramFixedUnits_val_eq_tensorMap D C a).symm.trans (congrArg Units.val ha)
  obtain ⟨z, hz⟩ := hn R a' w hGram
  refine ⟨z, Units.ext ?_⟩
  rw [hd'] at hz
  change Algebra.tensorNorm k M R z.val = Algebra.norm R a'.val
  simpa only [Units.val_one, map_one, _root_.one_mul] using hz

omit [IsTotallyReal k] [IsTotallyComplex M] [IsScalarTower k K P] [IsScalarTower k M P]
  [Algebra.IsQuadraticExtension K P] [Algebra M P] [Algebra k P] [FiniteDimensional k K] in
/-- A fixed parameter whose determinant norm is a norm from the CM centre
has trivial obstruction. -/
theorem normObstructionQuotient_eq_one_of_tensorNorm (a : SimilitudeNormCohomologyMaps k K P M n l)
    (b : (FixedAlgebra k K (Adeles k))ˣ) (z : (M ⊗[k] Adeles k)ˣ)
    (hz : tensorNormUnits k M (Adeles k) z = tensorNormUnits k K (Adeles k) b) :
    normObstructionQuotient k K P (normQuotientEquivAdelic k K P (QuotientGroup.mk b)) = 1 := by
  let u := Units.map (numberFieldAdeleTensorEquiv k K).toMonoidHom b
  let v := Units.map (numberFieldAdeleTensorEquiv k M).toMonoidHom z
  let : FiniteDimensional k M :=
    .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
  let : IsAbelianGalois k M := {
    is_comm := ⟨fun x y => (IsCyclic.commGroup (α := M ≃ₐ[k] M)).mul_comm x y⟩ }
  have heq : ideleNorm (K := k) (L := M) v = ideleNorm (K := k) (L := K) u :=
    (numberFieldAdeleTensorNormUnits_eq k M z).symm.trans
      (hz.trans (numberFieldAdeleTensorNormUnits_eq k K b))
  have hArtin : Artin.arithmeticFiniteArtin k M (QuotientGroup.mk (ideleNorm (K := k) u)) = 1 := by
    rw [← heq, ← MonoidHom.mem_ker, Artin.arithmeticFiniteArtin_ker_ideleClassNorm]
    exact ⟨QuotientGroup.mk v, ideleClassNorm_mk v⟩
  change similitudeObstructionOfIdele k K P u = 1
  apply a.cocentreInjective
  rw [a.cocentre_mk, map_one, hArtin, ite_self]

omit [Algebra.IsQuadraticExtension K P] in
/-- Every ordinary adelic Gram has trivial obstruction in the torus quotient. -/
theorem normObstructionQuotient_eq_one_of_ordinaryGram (a : SimilitudeNormCohomologyMaps k K P M n l)
    (w : (Adeles k ⊗[k] B)ˣ) (b : (FixedAlgebra k K (Adeles k))ˣ)
    (hb : gramFixedUnits C.centralizer b = ((s).baseChange (Adeles k)).leftGram w) :
    normObstructionQuotient k K P (normQuotientEquivAdelic k K P (QuotientGroup.mk b)) = 1 := by
  obtain ⟨z, hz⟩ := exists_tensorNorm_eq_of_ordinaryGram D C w b hb
  exact normObstructionQuotient_eq_one_of_tensorNorm a b z hz

end Langlands.BaseChange.Unitary.SimilitudeTorus
