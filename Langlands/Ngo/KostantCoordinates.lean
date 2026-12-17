import Langlands.Ngo.KostantSection
import Langlands.Ngo.PrincipalDecomposition
import Langlands.Ngo.ToralDilation
import Langlands.GroupScheme.Lie.VectorSchemeProof
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.GroupScheme.Lie.FiniteDimensional

/-! # Weighted coordinates from the graded principal centralizer -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Ngo

section

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)

/-- Nonnegative principal degrees through the maximum root height, including
zero also when the root set is empty. -/
abbrev KostantDegree := ULift.{u} (Fin (coxeterBound p.base - 1 + 1))

def kostantWeight (j : KostantDegree p) : ℕ := j.down.val + 1

theorem kostantWeight_pos (j : KostantDegree p) : 0 < kostantWeight p j := Nat.succ_pos _

def kostantRank (j : KostantDegree p) : ℕ :=
  Module.finrank k (principalCentralizerGrade p j.down.val)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
/-- The same basis in each degree is used over every test algebra. -/
def kostantBasis (j : KostantDegree p) :
    Module.Basis (Fin (kostantRank p j)) k (principalCentralizerGrade p j.down.val) := by
  letI : Smooth G.X.hom := p.isConnectedReductive.smooth
  letI : FiniteDimensional k (Additive (lieKernel G k)) := Lie.finiteDimensional_lieKernel G
  exact Module.finBasis k _

abbrev KostantTuple (A : Type u) := ∀ j : KostantDegree p, Fin (kostantRank p j) → A

variable {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- The affine translate of the linear combination of the homogeneous basis. -/
def kostantVector (v : KostantTuple p A) : Additive (lieKernel G A) :=
  lieKernelMapLinear G (Algebra.ofId k A) (principalMinus p) +
    ∑ j, ∑ i, v j i • lieKernelMapLinear G (Algebra.ofId k A) (kostantBasis p j i).val

theorem kostantVector_mem (v : KostantTuple p A) : InKostantSlice p (kostantVector p v) := by
  unfold InKostantSlice kostantVector
  rw [add_sub_cancel_left]
  refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun i _ => ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, (kostantBasis p j i).property.2, rfl⟩)

theorem kostantVector_map (f : A →ₐ[k] B) (v : KostantTuple p A) :
    lieKernelMapLinear G f (kostantVector p v) = kostantVector p (fun j i => f (v j i)) := by
  simp only [kostantVector, map_add, map_sum, map_smulₛₗ, Lie.lieKernelMapLinear_base]
  rfl

/-- The weight on the centralizer part of principal degree `j` is `j+1`. -/
def kostantScale (t : Aˣ) (v : KostantTuple p A) : KostantTuple p A :=
  fun j i => t.val ^ kostantWeight p j * v j i

variable (χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum)

def kostantPoint (v : KostantTuple p A) :
    (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A)) ⟶ toralBase k p.rootDatum :=
  Lie.vectorPoints G A (kostantVector p v) ≫ χ

theorem kostantPoint_map (f : A →ₐ[k] B) (v : KostantTuple p A) :
    kostantPoint p χ (fun j i => f (v j i)) =
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op ≫ kostantPoint p χ v := by
  unfold kostantPoint
  rw [← kostantVector_map, ← Category.assoc, ← Lie.vectorPoints_naturality]
  rfl

theorem kostantPoint_section {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (hε : IsKostantSection p χ ε) (v : KostantTuple p A) :
    kostantPoint p χ v ≫ ε = Lie.vectorPoints G A (kostantVector p v) :=
  (hε.2 A _).mp (kostantVector_mem p v)

/-- Bijectivity and homogeneity on every affine test. -/
def IsKostantCoordinates (δ : ToralDilation k p.rootDatum) : Prop :=
  ∀ (C : Type u) [CommRing C] [Algebra k C],
    Function.Bijective (kostantPoint p χ (A := C)) ∧
    ∀ (t : Cˣ) (v : KostantTuple p C),
      δ.baseAction.act ((Gm.affinePointsEquiv (R := CommRingCat.of C)
        ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k C))).hom).symm t)
          (kostantPoint p χ v) = kostantPoint p χ (kostantScale p t v)

end

/-- Weighted polynomial coordinates on the full split characteristic base. -/
def KostantCoordinatesStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
    ∀ δ : ToralDilation k p.rootDatum, IsKostantCoordinates p χ δ ∧
      ∑ j : KostantDegree p, kostantRank p j = Module.finrank ℤ (characterLattice p.torus)

end Langlands.Ngo
