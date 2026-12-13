import Langlands.BaseChange.Unitary.SimilitudeEllipticCocharacter
import Langlands.GroupScheme.Quaternionic.OrthogonalMoritaWeightMultiplicity
import Langlands.GroupScheme.AffineWeilUnit

/-! # The scalar constraint on centralizing involutions after base change -/

noncomputable section

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.TraceFormula
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {G : GroupScheme (Spec (CommRingCat.of k))}

local notation "R" => CommRingCat.of F
local notation "D" => (Gm (Spec (CommRingCat.of k))).toGrp
local notation "D'" => (Gm (Spec R)).toGrp
local notation "b" => GroupScheme.baseChange (Spec.algebraMap k F)
local notation "A₀" => CommAlgCat.of k k
local notation "kToF" => CommAlgCat.ofHom (Algebra.ofId k F)

local instance coeffAlgebra (A : CommAlgCat R) : Algebra k A :=
  Algebra.compHom A (algebraMap k F)
local instance coeffTower (A : CommAlgCat R) : IsScalarTower k F A :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The factorization on square-one points can be read in the original group
on extension-algebra coefficients, independently of the scalar torus comparison. -/
theorem exists_scalar_of_sq_one_baseChange {i : D ⟶ G} {g : G.affinePoints A₀}
    (i' : D' ≅ (b).obj D)
    (hg : IsSimilitudeRegular (i'.hom ≫ (b).map i) true
      (affinePointsBaseChangeMulEquiv k F F G (G.affinePointMap kToF g)))
    (u : ∀ A : CommAlgCat R, Aˣ →* G.affinePoints (CommAlgCat.of k A))
    (hu : ∀ (A B : CommAlgCat R) (f : A ⟶ B) (x : Aˣ),
      G.affinePointMap (CommAlgCat.ofHom (f.hom.restrictScalars k)) (u A x) =
        u B (Units.map f.hom.toRingHom.toMonoidHom x))
    (hc : ∀ (A : CommAlgCat R) (x : Aˣ),
      Commute (u A x) (G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId k A)) g))
    (C : CommAlgCat R) (x : Cˣ) (hx : x ^ 2 = 1) :
    ∃ z : GroupScheme.affinePoints D (CommAlgCat.of k C), z ^ 2 = 1 ∧ z ≫ i.hom.hom = u C x := by
  let E (A : CommAlgCat R) := affinePointsBaseChangeMulEquiv k F A G
  let w (A : CommAlgCat R) := (E A).toMonoidHom.comp (u A)
  have hn (A B : CommAlgCat R) (f : A ⟶ B) (y : Aˣ) :
      ((b).obj G).affinePointMap f (w A y) = w B (Units.map f.hom.toRingHom.toMonoidHom y) := by
    refine (affinePointsBaseChangeMulEquiv_naturality k F A B G f.hom (u A y)).trans ?_
    rw [hu]
    rfl
  have hw (A : CommAlgCat R) (y : Aˣ) : w A y ∈ twistedCentralizer (MonoidHom.id _)
      (((b).obj G).affinePointMap (CommAlgCat.ofHom (Algebra.ofId F A))
        (affinePointsBaseChangeMulEquiv k F F G (G.affinePointMap kToF g))) := by
    rw [mem_twistedCentralizer, MonoidHom.id_apply,
      affinePointsBaseChangeMulEquiv_naturality, ← MonoidHom.comp_apply,
      ← GroupScheme.affinePointMap_comp]
    have he := (hc A y).map (E A).toMonoidHom
    change (w A y)⁻¹ * E A (G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId k A)) g) *
      w A y = E A (G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId k A)) g)
    change Commute (w A y) (E A (G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId k A)) g)) at he
    rw [mul_assoc, ← he.eq, ← mul_assoc, inv_mul_cancel, one_mul]
  obtain ⟨z, hz, hz'⟩ := hg.exists_scalar_of_sq_one w hn hw C x hx
  let e := affinePointsBaseChangeMulEquiv k F C D
  let t := GroupScheme.affinePointsTarget D' i'.hom C
  have htz : t z ^ 2 = 1 := (map_pow t z 2).symm.trans ((congrArg t hz).trans (map_one t))
  refine ⟨e.symm (t z), (map_pow e.symm (t z) 2).symm.trans
    ((congrArg e.symm htz).trans (map_one e.symm)), ?_⟩
  apply (affinePointsBaseChangeMulEquiv k F C G).injective
  rw [affinePointsBaseChangeMulEquiv_comp]
  change e (e.symm (t z)) ≫ ((b).map i).hom.hom = _
  rw [MulEquiv.apply_symm_apply, show t z = z ≫ i'.hom.hom.hom from rfl, Category.assoc]
  exact hz'

end Langlands.BaseChange.Unitary
