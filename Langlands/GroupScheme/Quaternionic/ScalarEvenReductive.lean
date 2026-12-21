import Langlands.GroupScheme.Quaternionic.ScalarNormOneSplitRank
import Langlands.GroupScheme.CliffordSpin.ScalarNormOneConnectedness
import Langlands.GroupScheme.OrthogonalMatrix.Comparison
import Langlands.GroupScheme.OrthogonalMatrix.Reductive
import Langlands.GroupScheme.OrthogonalMatrix.Roots
import Langlands.GroupScheme.Lie.SmoothFibreRanks
import Langlands.GroupScheme.Nilpotent.EmptyRoots
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.GroupScheme.Reductive.NormalSubgroup
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof
import Langlands.GroupScheme.IdentityComponent.AlmostSimpleDescent
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.AffineCartierSmoothProof

/-! # Reductivity of even scalar special orthogonal groups -/

noncomputable section
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.GroupScheme
universe u

namespace OrthogonalMatrix
variable (l : Type) [Fintype l] [DecidableEq l] (k : Type u) [Field k]
local notation "O" => groupScheme l (CommRingCat.of k)

/-- For at most one hyperbolic pair there are no roots and the whole
identity component is the diagonal torus. -/
theorem isIso_identityTorus_of_subsingleton [Subsingleton l] : IsIso (identityTorus l k) := by
  have hT := SymplecticMatrix.isSplitTorus_diagonalTorus l k
  let := hT.smooth
  let := hT.isAffineHom
  let := hT.connectedSpace
  have := (isClosedSubgroup_identityTorus l k).mono_overHom
  have he : roots (identityTorus l k) = ∅ := by
    rw [roots_identityTorus]
    apply Set.eq_empty_of_forall_notMem
    intro χ hχ
    obtain ⟨x, y, hne, -⟩ := (mem_roots_iff χ).mp hχ
    exact hne (Subsingleton.elim _ _)
  have hz := weightSpace_zero_eq_top_of_roots_eq_empty hT (identityTorus l k) he
  apply Lie.isIso_of_mono_of_dimension_eq
  have hd : Module.finrank k (weightSpace (identityTorus l k) 0) = Fintype.card l := by
    rw [identityTorus, IdentityComponent.finrank_weightSpace, finrank_weightSpace_zero]
  rw [hz, finrank_top] at hd
  have ht := splitTorus.finrank_lieKernel (ULift.{u} l) k
  rw [Nat.card_ulift, Nat.card_eq_fintype_card] at ht
  exact ht.trans hd.symm

/-- Connected reductivity of split even special orthogonal groups in all ranks. -/
theorem reductive_identityComponent : IsConnectedReductive (identityComponent (O)) := by
  cases subsingleton_or_nontrivial l with
  | inl h =>
    let := isIso_identityTorus_of_subsingleton l k
    exact IsConnectedReductive.of_iso (asIso (identityTorus l k)).symm
      (SymplecticMatrix.isSplitTorus_diagonalTorus l k).isConnectedReductive
  | inr h => exact isConnectedReductive_identityComponent l k

end OrthogonalMatrix

namespace Quaternionic.FirstKindInvolution
variable {K : Type u} [Field K] [CharZero K] {m : ℕ} [NeZero (2*m)]
  (q : (scalar K).QuadraticForms (Fin (2*m)))
local notation "O" => FirstKindInvolution.isometryGroup (scalar K) q
local notation "SO" => FirstKindInvolution.normOneIsometryGroup (scalar K) q
local notation "j" => FirstKindInvolution.normOneIsometryGroupι (scalar K) q

omit [CharZero K] [NeZero (2*m)] in
/-- Split the even form after extending scalars and descend connected
reductivity of the identity component. -/
theorem reductive_scalarEven_identityComponent [Smooth (O).X.hom]
    (hq : (scalar K).IsNondegenerateQuadratic q) : IsConnectedReductive (identityComponent (O)) := by
  obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [isNondegenerateQuadratic_scalar_mk_iff] at hq
  obtain ⟨e⟩ := OrthogonalMatrix.nonempty_splittingIso (L := AlgebraicClosure K) (m := m)
    (Fintype.card_fin _) Q hq
  apply IsConnectedReductive.of_fieldExtension (K := AlgebraicClosure K)
  apply IsConnectedReductive.of_iso (IdentityComponent.baseChangeIso _ (algebraMap K (AlgebraicClosure K)))
  exact IdentityComponent.isConnectedReductive_of_iso e
    (OrthogonalMatrix.reductive_identityComponent (Fin m) (AlgebraicClosure K))

/-- The determinant-one group of a regular even scalar quadratic form in
characteristic zero is connected reductive, including the binary case. -/
theorem reductive_scalarEven_normOne (hq : (scalar K).IsNondegenerateQuadratic q) :
    IsConnectedReductive (SO) := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let : ConnectedSpace (SO).X.left := CliffordSpin.connectedSpace_scalarNormOne q hq
  let : Smooth (SO).X.hom := affineCartierSmooth K _ inferInstance inferInstance
  have hft : LocallyOfFiniteType (O).X.hom := by
    have : IsClosedImmersion ((scalar K).isometryGroupι q).hom.hom.left :=
      (scalar K).isClosedSubgroup_isometryGroupι q
    rw [← ((scalar K).isometryGroupι q).hom.hom.w]
    infer_instance
  let : Smooth (O).X.hom := affineCartierSmooth K _ inferInstance hft
  let i := identityComponentι (O)
  let f := IdentityComponent.factor (O) j
  have hf : f ≫ i = j := IdentityComponent.factor_identityComponentι _ _
  have hc : IsClosedSubgroup f := IsClosedSubgroup.of_comp
    (IdentityComponent.isClosedSubgroup_identityComponentι (O))
    (by rw [hf]; exact (scalar K).isClosedSubgroup_normOneIsometryGroupι q)
  apply (reductive_scalarEven_identityComponent q hq).of_normalSubgroup f hc
  have he : SubgroupFunctor.range f = (SubgroupFunctor.range j).comap i := by
    refine SubgroupFunctor.ext fun T => Subgroup.ext fun x => ?_
    rw [SubgroupFunctor.mem_comap, ← hf, SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
    simp only [Grp.comp_hom_hom, ← Category.assoc, cancel_mono]
  rw [he]
  apply SubgroupFunctor.IsNormal.comap
  intro T g x _ hx
  rw [mem_range_normOneIsometryGroupι_iff, ← Grp.comp_hom_hom] at hx ⊢
  rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, hx, mul_one, mul_inv_cancel]

end Quaternionic.FirstKindInvolution
end Langlands.GroupScheme
