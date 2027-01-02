import Langlands.GroupScheme.AffineWeilEmbeddingProduct
import Langlands.GroupScheme.CentralIsogeny.CommutingLifts
import Langlands.GroupScheme.CommutingFamilyMultiplication
import Langlands.GroupScheme.Reductive.SemisimpleFiniteProduct
import Langlands.GroupScheme.Reductive.SimpleFactorPoints
import Langlands.GroupScheme.SimplyConnected.AlgebraicExtensionReflection
import Langlands.GroupScheme.SimplyConnected.AlmostSimpleConjugateProductGalois
import Langlands.GroupScheme.SimplyConnected.HomLift
import Langlands.GroupScheme.SimplyConnected.SimplyConnectedFieldExtensionProof

/-! # Simple connectedness of finite products and separable Weil restrictions -/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- A finite product of simply connected semisimple groups is simply connected. -/
theorem IsSimplyConnected.pi {k I : Type u} [Field k] [Finite I]
    (H : I → GroupScheme (Spec (CommRingCat.of k)))
    (hH : ∀ i, IsSimplyConnected (H i)) : IsSimplyConnected (pi H) := by
  have hP := IsSemisimple.pi H (fun i => (hH i).isSemisimple)
  refine ⟨hP, ?_⟩
  intro C q hC hq
  let := hP.isConnectedReductive.isAffineHom
  let := hq.kernel_isFinite
  let a (i : I) : H i ⟶ C := SimplyConnectedHomLift.liftHom (piFactorInclusionHom H i)
    q hq (hH i) hC.isConnectedReductive (by infer_instance)
  have ha (i : I) : a i ≫ q = piFactorInclusionHom H i :=
    SimplyConnectedHomLift.liftHom_comp _ _ _ _ _ _
  have hc (T : Over (Spec (CommRingCat.of k))) : Pairwise fun i j =>
      ∀ (x : T ⟶ (H i).X) (y : T ⟶ (H j).X),
        Commute (x ≫ (a i).hom.hom) (y ≫ (a j).hom.hom) := by
    intro i j hij
    apply commute_of_finiteKernel q (a i) (a j) (hH i).isSemisimple.isConnectedReductive
      (hH j).isSemisimple.isConnectedReductive _ T
    intro U x y
    rw [ha, ha]
    exact SimpleFactor.commute_piFactorInclusionHom H hij x y
  let s := CommutingFamily.multiplication H a hc
  have hs : s ≫ q = 𝟙 (GroupScheme.pi H) := by
    unfold s
    apply pi_hom_ext_of_factorInclusion H
    intro i
    rw [← Category.assoc, CommutingFamily.inclusion_multiplication, ha, Category.comp_id]
  refine ⟨⟨s, ?_, hs⟩⟩
  apply hq.cancel_of_connectedReductive hC.isConnectedReductive
  rw [Category.assoc, hs, Category.comp_id, Category.id_comp]

/-- Weil restriction along a finite separable field extension preserves simple connectedness. -/
theorem AffineWeil.isSimplyConnected (k K : Type u) [Field k] [Field K] [Algebra k K]
    [FiniteDimensional k K] [Algebra.IsSeparable k K]
    (H : GroupScheme (Spec (CommRingCat.of K))) [IsAffine H.X.left]
    [LocallyOfFiniteType H.X.hom] (hH : IsSimplyConnected H) :
    IsSimplyConnected (AffineWeil.groupScheme k K H) := by
  apply IsSimplyConnected.of_algebraicExtension (K := AlgebraicClosure k)
  apply IsSimplyConnected.of_iso
    (AffineWeil.embeddingProductIso k K (AlgebraicClosure k) (fun _ => IsAlgClosed.splits _) H)
  apply IsSimplyConnected.pi
  intro τ
  let : Algebra K (AlgebraicClosure k) := τ.toRingHom.toAlgebra
  exact isSimplyConnectedFieldExtension K (AlgebraicClosure k) H hH

end Langlands.GroupScheme
