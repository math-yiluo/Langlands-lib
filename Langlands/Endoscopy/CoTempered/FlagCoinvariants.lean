import Langlands.Representation.Exponents.LeviDynamicFunctorComparison
import Langlands.Representation.LanglandsClassification.OppositeLeviParabolic
import Langlands.Representation.Geometric.RepresentedGeometricLemmaStatement

/-! # The Jacquet chart obtained from the inducing chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Support
open GroupScheme Aubert.General Aubert.General.RepresentedParabolic
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

section
variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {P M N P' M' N' : Subgroup G}

private def inductionChart (s : IsSemidirectDecomposition P M N) (c : IsClosed (N : Set G))
    (s' : IsSemidirectDecomposition P' M' N') (c' : IsClosed (N' : Set G))
    (hP : P = P') (hM : M = M') (hN : N = N')
    (W : SmoothRep.{0,u,max u v} ℂ M) (B : SmoothRep.{0,u,max u v} ℂ M')
    (d : Representation.Equiv (W.representation.comp
      (subgroupCongrContinuous hM).symm.toMonoidHom) B.representation) :
    (normalizedInductionFunctor s c).obj W ≅ (normalizedInductionFunctor s' c').obj B := by
  subst P' M' N'
  exact (normalizedInductionFunctor s c).mapIso (SmoothRep.mkIso (A := W) (B := B)
    (Representation.Equiv.mk d.toLinearEquiv fun m => d.isIntertwining' m))

/-- The quotient action is unchanged when the literal radical and Levi
are identified and the new Levi coordinate is the same ambient point. -/
private def quotientChart (hM : M = M') (hN : N = N')
    (c : IsClosed (N : Set G)) (h : M ≤ Subgroup.normalizer (N : Set G))
    (c' : IsClosed (N' : Set G)) (h' : M' ≤ Subgroup.normalizer (N' : Set G))
    (f : M' →* M) (hf : ∀ x, (f x).val = x.val) (X : SmoothRep.{0,u,max u v} ℂ G) :
    Representation.Equiv (((normalizedJacquetFunctor N M c h).obj X).representation.comp f)
      ((normalizedJacquetFunctor N' M' c' h').obj X).representation := by
  subst M' N'
  exact Representation.Equiv.mk (LinearEquiv.refl ℂ _) (fun x => by
    rw [MonoidHom.comp_apply, show f x = x from Subtype.ext (hf x)]
    rfl)

end

variable {k : Type u} [Field k] [TopologicalSpace k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance ambientSpace : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  {P M N : GroupScheme (Spec (CommRingCat.of k))}
  {p : P ⟶ G} {l : M ⟶ P} {r : N ⟶ P}
  (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
  (hr : LeviSubgroup.IsGeometricUnipotentRadical r) (hmul : IsIso (subgroupMultiplication l r))
  (O : OppositeLeviParabolicData p l)
  {P₀ L N₀ P₁ N₁ : Subgroup (rationalPoints G)}

/-- Compare the rational points of the represented Levi with a prescribed
subgroup, using its actual inclusion. -/
def leviChart (hL : pointImage (l ≫ p) = L) :
    letI := leviPointTopology l hl
    rationalPoints M ≃ₜ* L :=
  letI := leviPointTopology l hl
  (leviPointsEquiv p l hp hl).trans (subgroupCongrContinuous hL)

/-- Applying induction and then opposite Jacquet restriction requires only
one inducing chart. No separate identification of the Jacquet modules is used. -/
def jacquetChart (hP : pointImage p = P₀) (hL : pointImage (l ≫ p) = L)
    (hN : pointImage (r ≫ p) = N₀) (hR : pointImage (O.unipotent ≫ O.inclusion) = N₁)
    (s : IsSemidirectDecomposition P₀ L N₀) (c : IsClosed (N₀ : Set (rationalPoints G)))
    (op : IsSemidirectDecomposition P₁ L N₁) (c' : IsClosed (N₁ : Set (rationalPoints G))) :
    letI := leviPointTopology l hl
    ∀ (W : SmoothRep.{0,u,max u v} ℂ (rationalPoints M)) (B : SmoothRep.{0,u,max u v} ℂ L),
      Representation.Equiv (W.representation.comp (leviChart hp hl hL).symm.toMonoidHom)
        B.representation →
      Representation.Equiv (((leviJacquetInductionFunctor p l r hp hr hl hmul
        O.inclusion O.levi O.unipotent O.isParabolic O.isRadical O.isLevi O.multiplication).obj W).ρ.comp
          (leviChart hp hl hL).symm.toMonoidHom)
        ((Aubert.General.jacquetFunctor op c').obj
          ((normalizedInductionFunctor s c).obj B)).representation := by
  let := leviPointTopology l hl
  intro W B d
  let e := leviChart hp hl hL
  let f := leviPointsEquiv O.inclusion O.levi O.isParabolic O.isLevi
  let A := (SmoothRep.pullbackFunctor (leviPointsEquiv p l hp hl).symm).obj W
  let b := inductionChart (isSemidirectDecomposition_pointImage p l r hp.isClosedSubgroup hr hmul)
    (isClosed_pointImage_comp p r hp.isClosedSubgroup hr.1.isClosedSubgroup) s c hP hL hN A B
    (Representation.Equiv.mk d.toLinearEquiv (fun m => d.isIntertwining' m))
  let J := Aubert.General.jacquetFunctor.{u,max u v} op c'
  have hL' : pointImage (O.levi ≫ O.inclusion) = L := by rw [O.levi_comp, hL]
  have hf : ∀ x : L, (f (e.symm x)).val = x.val := by
    intro x
    change rationalPoints.map (O.levi ≫ O.inclusion) (e.symm x) = x.val
    rw [O.levi_comp]
    exact congrArg Subtype.val (e.apply_symm_apply x)
  let a := quotientChart hL' hR (isClosed_pointImage_comp O.inclusion O.unipotent
      O.isParabolic.isClosedSubgroup O.isRadical.1.isClosedSubgroup)
    (pointImage_le_normalizer O.inclusion O.levi O.unipotent O.isRadical) c' op.levi_le_normalizer
    (f.toMonoidHom.comp e.symm.toMonoidHom) hf ((leviInductionFunctor p l r hp hr hl hmul).obj W)
  exact a.trans (SmoothRep.equivOfIso (J.mapIso b))

end Langlands.Endoscopy.CoTempered.MainDiagram.Support
