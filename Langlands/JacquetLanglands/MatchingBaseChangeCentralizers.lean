import Langlands.Algebra.TopologicalBaseChangeCentralizer
import Langlands.JacquetLanglands.MatchingCentralizers

/-! # Matching centralizers over a scalar algebra -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped TensorProduct

namespace Langlands.JacquetLanglands

open Langlands.CentralSimple

universe u

variable {F D : Type u} [Field F] [CharZero F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D]
  {n : ℕ} {g : GeneralLinear n F} {g' : Dˣ}
  (h : Corresponds F D g g') (R : Type*) [CommRing R] [Algebra F R]

local notation "C" => Subalgebra.centralizer F (Set.singleton (Units.val g))
local notation "C'" => Subalgebra.centralizer F (Set.singleton (Units.val g'))
local notation "H" => Subgroup.centralizer (Set.singleton (extendUnit (F := F) R g))
local notation "H'" => Subgroup.centralizer (Set.singleton (extendUnit (F := F) R g'))

/-- The rational matching isomorphism extended to a commutative scalar algebra. -/
def Corresponds.baseChangeCentralizerIso : R ⊗[F] C ≃ₐ[R] R ⊗[F] C' :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) h.centralizerAlgebraEquiv

/-- Matching rational regular elements have isomorphic unit centralizers over
any commutative scalar algebra. -/
def Corresponds.baseChangeCentralizerEquiv : H ≃* H' :=
  (baseChangeElementCentralizerUnits (F := F) R g).symm.trans
    ((Units.mapEquiv (h.baseChangeCentralizerIso R).toRingEquiv.toMulEquiv).trans
      (baseChangeElementCentralizerUnits (F := F) R g'))

/-- The comparison on scalar-extended units restricts to the original rational comparison. -/
theorem Corresponds.baseChangeCentralizerEquiv_extend (x : Cˣ) :
    (h.baseChangeCentralizerEquiv R
      (baseChangeElementCentralizerUnits (F := F) R g (extendUnit (F := F) R x))).val =
      extendUnit R
        (elementCentralizerUnits (F := F) g'
          (Units.mapEquiv h.centralizerAlgebraEquiv.toRingEquiv.toMulEquiv x)).val := by
  unfold Corresponds.baseChangeCentralizerEquiv
  rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MulEquiv.trans_apply]
  have he : Units.mapEquiv (h.baseChangeCentralizerIso R).toRingEquiv.toMulEquiv (extendUnit (F := F) R x) =
      extendUnit (F := F) R (Units.mapEquiv h.centralizerAlgebraEquiv.toRingEquiv.toMulEquiv x) := by
    apply Units.ext
    rfl
  rw [he]
  exact baseChangeElementCentralizerUnits_extend R g' _

/-- The comparison identifies scalar units from the coefficient algebra. -/
theorem Corresponds.baseChangeCentralizerEquiv_scalar (t : Rˣ) (x : H)
    (hx : x.val = Units.map (algebraMap R (R ⊗[F] Matrix (Fin n) (Fin n) F)).toMonoidHom t) :
    (h.baseChangeCentralizerEquiv R x).val =
      Units.map (algebraMap R (R ⊗[F] D)).toMonoidHom t := by
  let z := Units.map (algebraMap R (R ⊗[F] C)).toMonoidHom t
  have he : x = baseChangeElementCentralizerUnits (F := F) R g z :=
    Subtype.ext (hx.trans (baseChangeElementCentralizerUnits_scalar R g t).symm)
  rw [he, Corresponds.baseChangeCentralizerEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    MulEquiv.trans_apply]
  have hs : Units.mapEquiv (h.baseChangeCentralizerIso R).toRingEquiv.toMulEquiv z =
      Units.map (algebraMap R (R ⊗[F] C')).toMonoidHom t :=
    Units.ext ((h.baseChangeCentralizerIso R).commutes t.val)
  rw [hs]
  exact baseChangeElementCentralizerUnits_scalar (F := F) R g' t

variable [TopologicalSpace R]
  [TopologicalSpace (R ⊗[F] Matrix (Fin n) (Fin n) F)]
  [IsModuleTopology R (R ⊗[F] Matrix (Fin n) (Fin n) F)]
  [TopologicalSpace (R ⊗[F] D)] [IsModuleTopology R (R ⊗[F] D)]

/-- The matching centralizer comparison is a homeomorphism for the module topologies. -/
def Corresponds.baseChangeCentralizerHomeomorph : H ≃ₜ* H' := by
  letI : TopologicalSpace (R ⊗[F] C) := moduleTopology R (R ⊗[F] C)
  letI : TopologicalSpace (R ⊗[F] C') := moduleTopology R (R ⊗[F] C')
  let : IsModuleTopology R (R ⊗[F] C) := ⟨rfl⟩
  let : IsModuleTopology R (R ⊗[F] C') := ⟨rfl⟩
  have := IsModuleTopology.toContinuousAdd R (R ⊗[F] C)
  have := IsModuleTopology.toContinuousAdd R (R ⊗[F] C')
  let e := h.baseChangeCentralizerIso R
  let t : (R ⊗[F] C) ≃ₜ* (R ⊗[F] C') :=
    { e.toRingEquiv.toMulEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }
  exact (baseChangeElementCentralizerHomeomorph (F := F) R g).symm.trans
    ((Units.mapContinuousMulEquiv t).trans (baseChangeElementCentralizerHomeomorph (F := F) R g'))

@[simp]
theorem Corresponds.baseChangeCentralizerHomeomorph_toMulEquiv :
    (h.baseChangeCentralizerHomeomorph R).toMulEquiv = h.baseChangeCentralizerEquiv R := rfl

end Langlands.JacquetLanglands
