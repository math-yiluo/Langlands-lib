import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FieldMonodromyLadicProof
import Langlands.Weil.Representation.Twist

/-! # A lisse line realizes a character twist on field monodromy -/

noncomputable section

set_option autoImplicit false

universe u

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry CategoryTheory FiniteRepresentation LocalNumerical
open scoped TensorProduct

variable (ℓ : ℕ) [Fact ℓ.Prime] {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
  [IsSepClosure K Ω]

local notation "E" => PadicAlgCl ℓ
local notation "Γ" => Ω ≃ₐ[K] Ω

/-- The lisse tensor product, with the second factor fixed in the tensor functor. -/
def fieldLisseTensor (G H : ProEtale.LisseSheaf ℓ (Spec (.of K))) :
    ProEtale.LisseSheaf ℓ (Spec (.of K)) :=
  ⟨(CategoryTheory.Mod.tensorLeft H.obj).obj G.obj, isAdicLisseSheaf_tensorLeft_field ℓ G H⟩

/-- The monodromy of the tensor with a lisse line realizing `χ` is equivalent
to the scalar twist of the monodromy of the first factor by `χ`. -/
def fieldMonodromyTensorLineEquiv (G H : ProEtale.LisseSheaf ℓ (Spec (.of K)))
    (χ : Γ →* Eˣ) (hRank : (fieldMonodromyRepresentation ℓ K Ω H).rank = 1)
    (hχ : ∀ g v, fieldMonodromy ℓ K Ω H g v = (χ g : E) • v) :
    FiniteRepresentation.Equiv
      (fieldMonodromyRepresentation ℓ K Ω (fieldLisseTensor ℓ G H))
      (FiniteRepresentation.twist χ (fieldMonodromyRepresentation ℓ K Ω G)) := by
  let A := fieldMonodromyRepresentation ℓ K Ω G
  let B := fieldMonodromyRepresentation ℓ K Ω H
  let b : B ≃ₗ[E] E := LinearEquiv.ofFinrankEq B E (hRank.trans (Module.finrank_self E).symm)
  let t : (A ⊗[E] B) ≃ₗ[E] A :=
    (TensorProduct.congr (LinearEquiv.refl E A) b).trans (TensorProduct.rid E A)
  let j := LinearEquiv.ofBijective (fieldTensorStalkMap (Ω := Ω) ℓ G H)
    (fieldTensorStalkMap_bijective (Ω := Ω) ℓ G H)
  refine Representation.Equiv.mk (j.symm.trans t) ?_
  intro g
  have ht : t.toLinearMap ∘ₗ (A.representation.tprod B.representation) g =
      (FiniteRepresentation.twist χ A).representation g ∘ₗ t.toLinearMap := by
    apply TensorProduct.ext'
    intro a v
    change b (B.representation g v) • A.representation g a =
      (χ g : E) • A.representation g (b v • a)
    rw [show B.representation g v = (χ g : E) • v from hχ g v,
      map_smul, smul_eq_mul, mul_smul, map_smul]
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := j.surjective x
  change t (j.symm (fieldMonodromy ℓ K Ω (fieldLisseTensor ℓ G H) g (j y))) =
    (χ g : E) • A.representation g (t (j.symm (j y)))
  have hj : fieldMonodromy ℓ K Ω (fieldLisseTensor ℓ G H) g (j y) =
      j ((A.representation.tprod B.representation) g y) :=
    fieldTensorStalkMap_fieldMonodromy ℓ G H g y
  calc
    _ = t ((A.representation.tprod B.representation) g y) :=
      (congrArg (fun z => t (j.symm z)) hj).trans (congrArg t (j.symm_apply_apply _))
    _ = (χ g : E) • A.representation g (t y) := LinearMap.congr_fun ht y
    _ = _ := congrArg (fun z => (χ g : E) • A.representation g (t z)) (j.symm_apply_apply y).symm

/-- Tensoring by a lisse line with the specified scalar monodromy preserves
and reflects simplicity. -/
theorem simple_fieldLisseTensor_iff (G H : ProEtale.LisseSheaf ℓ (Spec (.of K)))
    (χ : Γ →* Eˣ) (hRank : (fieldMonodromyRepresentation ℓ K Ω H).rank = 1)
    (hχ : ∀ g v, fieldMonodromy ℓ K Ω H g v = (χ g : E) • v) :
    Simple (fieldLisseTensor ℓ G H) ↔ Simple G := by
  let hs := simple_iff_isIrreducible_fieldMonodromy ℓ (fieldGaloisToAut_isHomeomorph K Ω).surjective
  refine (hs _).trans ((Representation.Equiv.isIrreducible_iff
    (fieldMonodromyTensorLineEquiv ℓ G H χ hRank hχ)).trans ?_)
  exact ((Langlands.twistSubrepresentationOrderIso χ (fieldMonodromy ℓ K Ω G)).isSimpleOrder_iff).symm.trans
    (hs G).symm

end Langlands.Henniart.Laumon
