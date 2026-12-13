import Langlands.BaseChange.Unitary.SimilitudeEllipticNonsplit
import Langlands.BaseChange.Unitary.SimilitudeStabilizerVariation
import Langlands.BaseChange.Unitary.SimilitudeRegularCentralizerFieldsProof
import Langlands.BaseChange.Unitary.SimilitudeRationalNormDescent

/-! # Rational classes over adelic norm classes -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Shimura.AlgebraInvolution.SchemeModel
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

open SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4200000
set_option maxRecDepth 4000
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
local notation "G" => globalSimilitudeGroup D.basis s
variable {g : RationalGroupPoints k (globalSimilitudeGroup D.basis D.involution.involution)}
  (C : SimilitudeRegularCentralizerFields D K P g)

omit [NumberField P] [IsScalarTower k M P] [FiniteDimensional k K] in
include C in
private theorem no_embedding_of_traceRepresentative
    (hg : IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g)) :
    ¬Nonempty (M →ₐ[k] K ⊗[k] (FiniteCompletion k D.v₁)) := by
  rintro ⟨j⟩
  let F := FiniteCompletion k D.v₁
  let r : K ⊗[k] M →ₐ[k] K ⊗[k] F := Algebra.TensorProduct.lift
    Algebra.TensorProduct.includeLeft j (fun _ _ => Commute.all _ _)
  let q : P →ₐ[K] K ⊗[k] F :=
    { (r.comp C.compositum.symm.toAlgHom).toRingHom with
      commutes' := fun a => by
        change r (C.compositum.symm (algebraMap K P a)) = _
        rw [← C.fromFixed, AlgEquiv.symm_apply_apply]
        simp only [r, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        rfl }
  have he : atPlace k G (.inr D.v₁) (rational k G g) =
      (G).affinePointMap (CommAlgCat.ofHom (Algebra.ofId k F)) g := by
    change (((G).affinePointMap (CommAlgCat.ofHom (adeleProjection k (.inr D.v₁)))).comp
      ((G).affinePointMap (CommAlgCat.ofHom (Algebra.ofId k (Adeles k))))) g = _
    rw [← GroupScheme.affinePointMap_comp]
    congr 2
  change IsSimilitudeRegularAt (scalarTorus D.basis s) D.v₁ true
    (atPlace k G (.inr D.v₁) (rational k G g)) at hg
  rw [he] at hg
  obtain ⟨i', hi⟩ := hg
  exact not_split_of_elliptic D.basis s (F := F) (g := g) i' hi C.centralizer C.involutionNorm q

/-- The rational norm descent and cohomological count in every regular elliptic fibre. -/
theorem similitudeAdelicNormFibreCount : SimilitudeAdelicNormFibreCount D := by
  refine ⟨similitudeRationalNormDescent D, ?_⟩
  intro x hx
  obtain ⟨K', P', _, _, _, _, _, _, _, _, _, _, _, _, _, hpush, ⟨C'⟩⟩ :=
    similitudeRegularCentralizerFieldsExistence D x hx
  exact normFibreCohomology_of_no_embedding D C' (no_embedding_of_traceRepresentative D C' hx)

end Langlands.BaseChange.Unitary
