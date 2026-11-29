import Langlands.AbelianScheme.Basic
import Langlands.GroupScheme.CentralIsogeny.FiniteKernelQuotient
import Langlands.GroupScheme.Commutative.MultiplicativePartExistence
import Langlands.GroupScheme.Derived.CentralIntersection.AlgClosed
import Langlands.GroupScheme.FieldHomImage
import Langlands.GroupScheme.FiniteTypeIdentityComponent
import Langlands.GroupScheme.KernelCoreQuotientDimension

/-! # The reduced identity component of a kernel and its proper quotient -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits (comp_zero zero_comp)
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

open GroupScheme
open GroupScheme.SchematicImageOver

variable {k : Type u} [Field k]

private theorem noetherian_of_finiteType (G : GroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom] : IsNoetherian G.X.left := by
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : CompactSpace G.X.left := QuasiCompact.compactSpace_of_compactSpace G.X.hom
  exact {}

local instance {L A : GroupScheme (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType L.X.hom] [IsSeparated A.X.hom] (f : L ⟶ A) :
    LocallyOfFiniteType (kernel f).X.hom := by
  rw [← Over.w (kernelι f).hom.hom]
  infer_instance

section Kernel

variable [PerfectField k] {L A : GroupScheme (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType L.X.hom] [IsSeparated A.X.hom]

/-- The identity component of the reduction of the full scheme-theoretic kernel. -/
abbrev reducedKernelIdentityComponent (f : L ⟶ A) : GroupScheme (Spec (CommRingCat.of k)) :=
  finiteTypeIdentityComponent (reducedSubgroup (kernel f))

private abbrev toKernel (f : L ⟶ A) : reducedKernelIdentityComponent f ⟶ kernel f :=
  finiteTypeIdentityComponentι (reducedSubgroup (kernel f)) ≫ reducedSubgroupι (kernel f)

/-- The reduced kernel identity component included as a subgroup of the source. -/
def reducedKernelIdentityComponentι (f : L ⟶ A) : reducedKernelIdentityComponent f ⟶ L :=
  toKernel f ≫ kernelι f

private instance (f : L ⟶ A) :
    IsClosedImmersion (reducedKernelIdentityComponentι f).hom.hom.left := by
  change IsClosedImmersion
    ((finiteTypeIdentityComponentι (reducedSubgroup (kernel f))).hom.hom.left ≫
      (reducedSubgroupι (kernel f)).hom.hom.left ≫ _)
  rw [← Category.assoc]
  infer_instance

private theorem smooth_reducedKernelIdentityComponent (f : L ⟶ A) :
    Smooth (reducedKernelIdentityComponent f).X.hom := by
  rw [← Over.w (finiteTypeIdentityComponentι (reducedSubgroup (kernel f))).hom.hom]
  infer_instance

private theorem isOpen_range_toKernel (f : L ⟶ A) :
    IsOpen (Set.range (toKernel f).hom.hom.left) := by
  change IsOpen (Set.range
    ((finiteTypeIdentityComponentι (reducedSubgroup (kernel f))).hom.hom.left ≫
      ReducedSubgroup.redι (kernel f).X.left))
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  exact ReducedSubgroup.isOpen_image_redι _
    (IsOpenImmersion.isOpen_range (finiteTypeIdentityComponentι (reducedSubgroup (kernel f))).hom.hom.left)

private theorem reducedKernelIdentityComponentι_comp (f : L ⟶ A) :
    reducedKernelIdentityComponentι f ≫ f = 0 := by
  rw [reducedKernelIdentityComponentι, Category.assoc, kernelι_comp_eq_zero, comp_zero]

end Kernel

variable [IsAlgClosed k]

private theorem isProper_of_reducedKernelIdentityComponent_quotient
    {L A : GroupScheme (Spec (CommRingCat.of k))} [LocallyOfFiniteType L.X.hom] (f : L ⟶ A)
    [Smooth A.X.hom] [IsProper A.X.hom] [Surjective f.hom.hom.left]
    {R : GroupScheme (Spec (CommRingCat.of k))} (r : L ⟶ R)
    (hr : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (reducedKernelIdentityComponentι f)) r)
    [LocallyOfFiniteType R.X.hom] [QuasiCompact R.X.hom] [Smooth r.hom.hom.left] :
    IsProper R.X.hom := by
  have hjr : reducedKernelIdentityComponentι f ≫ r = 0 :=
    CommutativeDecomposition.comp_eq_zero_of_range_le hr.2.2.2.ge
  have hkrf : kernelι r ≫ f = 0 := by
    apply AffineQuotient.kernelι_comp_eq_zero
    rw [hr.2.2.2]
    intro T x hx
    obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    exact SubgroupFunctor.mem_range.mpr ⟨a ≫ (toKernel f).hom.hom, Category.assoc _ _ _⟩
  have : Surjective r.hom.hom.left := hr.2.1
  let g := FppfHomDescent.hom r f hkrf
  have hfac : r ≫ g = f := FppfHomDescent.fac r f hkrf
  let m := FactoredKernel.map f r g hfac
  have hm : toKernel f ≫ m = 0 := by
    apply eq_zero_of_comp_kernelι_eq_zero g
    rw [Category.assoc, FactoredKernel.map_comp, ← Category.assoc]
    exact hjr
  have hopen := m.hom.hom.left.isOpenMap _ (isOpen_range_toKernel f)
  rw [← Set.range_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base,
    ← Over.comp_left, ← Grp.comp_hom_hom, hm, range_zero_hom] at hopen
  have : QuasiCompact (kernel g).X.hom := by
    rw [← Over.w (kernelι g).hom.hom]
    infer_instance
  have : CompactSpace (kernel g).X.left :=
    QuasiCompact.compactSpace_of_compactSpace (kernel g).X.hom
  have : Finite (kernel g).X.left :=
    CentralIntersection.finite_of_isOpen_singleton _ (isClosed_singleton_identityPoint _) hopen
  have : LocallyQuasiFinite (kernel g).X.hom :=
    LocallyQuasiFinite.of_finite_preimage_singleton _ fun _ => Set.toFinite _
  have : IsFinite (kernel g).X.hom := IsFinite.of_locallyQuasiFinite _
  have : IsNoetherian R.X.left := noetherian_of_finiteType R
  have : QuasiCompact g.hom.hom.left := inferInstance
  have : LocallyOfFiniteType g.hom.hom.left := by
    have : LocallyOfFiniteType (g.hom.hom.left ≫ A.X.hom) := by
      rw [Over.w]
      infer_instance
    exact locallyOfFiniteType_of_comp g.hom.hom.left A.X.hom
  have : Surjective g.hom.hom.left := by
    have : Surjective (r.hom.hom.left ≫ g.hom.hom.left) := by
      change Surjective (r ≫ g).hom.hom.left
      rw [hfac]
      infer_instance
    exact Surjective.of_comp r.hom.hom.left g.hom.hom.left
  have : IsDominant g.hom.hom.left := ⟨g.hom.hom.left.surjective.denseRange⟩
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsReduced A.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ A.X.hom
  have : Flat g.hom.hom.left := DominantHomFlat.flat_of_isDominant g
  have : IsFinite g.hom.hom.left := GroupScheme.isFinite_of_finite_kernel g
  rw [← Over.w g.hom.hom]
  infer_instance

/-- A nonzero homomorphism to an abelian scheme produces a smooth connected closed
subgroup with strictly smaller underlying range. Any supplied smooth fppf quotient
by it is proper under the stated finiteness hypotheses. -/
theorem exists_chevalleyKernelIdentityComponent {L : GroupScheme (Spec (CommRingCat.of k))}
    [IsCommMonObj L.X] [Smooth L.X.hom] [QuasiCompact L.X.hom]
    {B : AbelianScheme (Spec (CommRingCat.of k))} (ψ : L ⟶ B.toGrp) (hψ : ψ ≠ 0) :
    ∃ (H : GroupScheme (Spec (CommRingCat.of k))) (j : H ⟶ L),
      IsClosedSubgroup j ∧ Smooth H.X.hom ∧ ConnectedSpace H.X.left ∧
      (SubgroupFunctor.range j).IsNormal ∧ j ≫ ψ = 0 ∧
      Set.range j.hom.hom.left ≠ Set.univ ∧
      ∀ (R : GroupScheme (Spec (CommRingCat.of k))) (r : L ⟶ R),
        RelativeRoot.IsFppfQuotient (SubgroupFunctor.range j) r →
        IsSeparated R.X.hom → LocallyOfFiniteType R.X.hom → QuasiCompact R.X.hom →
        Smooth r.hom.hom.left → IsProper R.X.hom := by
  have : IsNoetherian L.X.left := noetherian_of_finiteType L
  have : QuasiCompact ψ.hom.hom.left := inferInstance
  have : Smooth (fieldGroup ψ).X.hom := smooth_fieldGroup ψ
  have : IsProper (fieldGroup ψ).X.hom := by
    rw [← Over.w (fieldGroupInclusion ψ).hom.hom]
    infer_instance
  let f := fieldGroupProjection ψ
  let j := reducedKernelIdentityComponentι f
  have hj : j ≫ ψ = 0 := calc
    j ≫ ψ = j ≫ f ≫ fieldGroupInclusion ψ :=
      congrArg (j ≫ ·) (fieldGroupProjection_inclusion ψ).symm
    _ = 0 := by
      rw [← Category.assoc]
      change (reducedKernelIdentityComponentι f ≫ f) ≫ _ = _
      rw [reducedKernelIdentityComponentι_comp, zero_comp]
  have hjClosed : IsClosedSubgroup j :=
    inferInstanceAs (IsClosedImmersion (reducedKernelIdentityComponentι f).hom.hom.left)
  have hconnected : ConnectedSpace (reducedKernelIdentityComponent f).X.left :=
    IdentityComponent.FiniteType.connectedSpace_identityComponent (reducedSubgroup (kernel f))
  refine ⟨reducedKernelIdentityComponent f, j, hjClosed,
    smooth_reducedKernelIdentityComponent f, hconnected,
    CommutativeDecomposition.range_isNormal_of_comm j, hj, ?_, ?_⟩
  · intro hrange
    have : Surjective j.hom.hom.left := ⟨Set.range_eq_univ.mp hrange⟩
    have : IsReduced L.X.left :=
      Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ L.X.hom
    have : IsIso j.hom.hom.left := isIso_of_isClosedImmersion_of_surjective _
    apply hψ
    apply Grp.hom_ext
    apply Over.OverMorphism.ext
    apply (cancel_epi j.hom.hom.left).mp
    change (j ≫ ψ).hom.hom.left = (j ≫ 0).hom.hom.left
    rw [hj, comp_zero]
  · intro R r hr _ _ _ _
    have : Surjective f.hom.hom.left := (fieldGroupProjection_fppf ψ).2.1
    exact isProper_of_reducedKernelIdentityComponent_quotient f r hr

end Langlands.AbelianScheme
