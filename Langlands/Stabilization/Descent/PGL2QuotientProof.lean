import Langlands.Stabilization.Descent.PGL2Quotient
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Absolute.QuotientSubgroupImageProof
import Langlands.GroupScheme.Adjoint.ExistenceProof
import Langlands.GroupScheme.Derived.GeneralLinearCenter
import Langlands.GroupScheme.Rational.SplitTorusFppfImage
import Langlands.GroupScheme.Rational.TorusCentralizerQuasiSplit
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Langlands.GroupScheme.Reductive.GeneralLinearIsConnectedReductiveProof
import Langlands.GroupScheme.Reductive.GeneralLinearMaximal
import Langlands.GroupScheme.Torus.InducedQuotientPointSurjectivityProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof

/-! # The split adjoint quotient of GL₂ and its projective field coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme Matrix

namespace PGL2Involution

local notation "S" => Spec (CommRingCat.of ℚ)

/-- The closed split image of a split maximal torus is still maximal among all tori.
Check this after extension to the algebraic closure. -/
private theorem split_image {H G : OverQ} {q : H ⟶ G} (hq : IsAdjointQuotient q)
    {T : CommGroupScheme S} (i : T.toGrp ⟶ H) (ht : IsSplitTorus T.toGrp)
    (hi : IsMaximalTorus i) : HasSplitMaximalTorus G := by
  have hG := hq.isAdjoint.isSemisimple.isConnectedReductive
  let : IsAffineHom H.X.hom := hq.isConnectedReductive.isAffineHom
  let : Smooth H.X.hom := hq.isConnectedReductive.smooth
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  let E := ht.fppfImage (i ≫ q)
  have hd := E.isSplitSubtorus.1
  have hj := E.isSplitSubtorus.2
  refine ⟨E.torus, E.inclusion, hd, ?_⟩
  let K := AlgebraicClosure ℚ
  let b := algebraBaseMap ℚ K
  let F := GroupScheme.baseChange b
  let Fc := CommGroupScheme.baseChange b
  apply (maximalTorusBaseChange ℚ K G E.torus E.inclusion hd.isTorus hj).mpr
  have hH' : IsConnectedReductive (F.obj H) :=
    connectedReductiveFieldExtensionStatement ℚ K H hq.isConnectedReductive
  have hG' : IsConnectedReductive (F.obj G) :=
    connectedReductiveFieldExtensionStatement ℚ K G hG
  let : Smooth (F.obj H).X.hom := hH'.smooth
  let : IsAffineHom (F.obj H).X.hom := hH'.isAffineHom
  let : ConnectedSpace (F.obj H).X.left := hH'.connectedSpace
  let : Smooth (F.obj G).X.hom := hG'.smooth
  let : IsAffineHom (F.obj G).X.hom := hG'.isAffineHom
  let : ConnectedSpace (F.obj G).X.left := hG'.connectedSpace
  have hf : Flat (F.map q).hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @Flat) b q.hom.hom hq.flat
  have hs : Surjective (F.map q).hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @Surjective) b q.hom.hom hq.surjective
  let p := CommGroupScheme.groupHom E.projection
  have hp : Surjective (F.map p).hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @Surjective) b p.hom.hom E.surjective
  have hsq : F.map i ≫ F.map q = F.map p ≫ F.map E.inclusion := by
    rw [← F.map_comp, ← F.map_comp, E.factorization]
  exact (algClosedQuotientSubgroupImage K (F.obj H) (F.obj G) (F.map q) hf hs).2.1
    (Fc.obj T) (Fc.obj E.torus) (F.map i) (F.map E.inclusion) (Additive.ofMul (F.map p))
    (hj.baseChange b) (hd.baseChange b).smooth hp hsq
    ((maximalTorusBaseChange ℚ K H T i hi.1 hi.2.1).mp hi)

/-- The scalar torus is induced using the trivial splitting extension. -/
private theorem induced_scalar : IsInducedTorus (Gm S) := by
  let U := (CommGroupScheme.baseChange (algebraBaseMap ℚ ℚ)).obj (Gm S)
  have hs : IsSplitTorus U.toGrp := isSplitTorus_gm.baseChange _
  let : Module.Free ℤ (characterLattice U) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite hs).1
  refine ⟨ℚ, inferInstance, inferInstance, inferInstance, inferInstance, hs,
    _, Module.Free.chooseBasis ℤ (characterLattice U), ?_⟩
  intro σ i
  have hσ : σ = 1 := Subsingleton.elim _ _
  exact ⟨i, by rw [hσ, map_one]; rfl⟩

variable {G : OverQ} {q : GLscheme ⟶ G}

/-- Quotient by the scalar centre is surjective on points over each field extension. -/
private theorem field_surjective (hq : IsAdjointQuotient q) (k : Type) [Field k] [Algebra ℚ k] :
    Function.Surjective (GLscheme.affinePointsTarget q (CommAlgCat.of ℚ k)) := by
  refine inducedTorusQuotientPointSurjectivity ℚ k (Gm S) GLscheme G
    (GeneralLinear.scalarTorus (Fin 2) (CommRingCat.of ℚ)) q induced_scalar
    (GeneralLinear.isClosedSubgroup_scalarTorus _ _) GeneralLinear.isCentral_scalarTorus
    hq.isConnectedReductive hq.isAdjoint.isSemisimple.isConnectedReductive
    ⟨hq.flat, hq.surjective, hq.locallyOfFinitePresentation, ?_⟩
  exact hq.kernel_range_eq_center.trans (GeneralLinear.range_scalarTorus_eq_center _ _).symm

/-- For GL₂, centrality in the group of points already implies centrality after
all changes of test scheme, since a central matrix is scalar. -/
private theorem center_points (T : Over S) (x : T ⟶ GLscheme.X) :
    x ∈ Subgroup.center (T ⟶ GLscheme.X) ↔ x ∈ (center GLscheme).carrier T := by
  constructor
  · intro hx
    have hm : GeneralLinear.pointsEquiv (Fin 2) (CommRingCat.of ℚ) T x ∈
        Subgroup.center (GL (Fin 2) Γ(T.left, ⊤)) :=
      MulEquivClass.apply_mem_center _ hx
    rw [GeneralLinearGroup.center_eq_range_scalar] at hm
    obtain ⟨a, ha⟩ := hm
    exact (GeneralLinear.mem_center_iff_scalar _ _ T x).mpr
      ⟨a, (congrArg Units.val ha).symm⟩
  · intro hx
    exact Subgroup.mem_center_iff.mpr fun y => (commute_of_mem_center hx y).eq.symm

private theorem coordinates_of_quotient (hq : IsAdjointQuotient q)
    (k : Type) [Field k] [Algebra ℚ k] : Coordinates q k := by
  let R := CommAlgCat.of ℚ k
  let e : GLscheme.affinePoints R ≃* GL2 k :=
    GeneralLinear.affinePointsEquiv (Fin 2) (CommRingCat.of ℚ) R
  let f := (GLscheme.affinePointsTarget q R).comp e.symm.toMonoidHom
  have hs : Function.Surjective f := (field_surjective hq k).comp e.symm.surjective
  have hk : Subgroup.center (GL2 k) = f.ker := by
    apply Subgroup.ext
    intro g
    have he : e.symm g ∈ Subgroup.center (GLscheme.affinePoints R) ↔
        g ∈ Subgroup.center (GL2 k) := MulEquivClass.apply_mem_center_iff e.symm
    exact he.symm.trans ((center_points _ (e.symm g)).trans
      (hq.mem_center_iff_comp_eq_one _ (e.symm g)))
  let d : PGL2 k ≃* G.affinePoints R := QuotientGroup.liftEquiv _ hs hk
  refine ⟨d.symm, fun x => d.symm_apply_eq.mpr ?_⟩
  change GLscheme.affinePointsTarget q R x = GLscheme.affinePointsTarget q R (e.symm (e x))
  rw [e.symm_apply_apply]

end PGL2Involution

open PGL2Involution

/-- Existence and structure of the adjoint quotient, with the map on every
field of coefficients identified with projection to projective classes. -/
theorem pgl2Quotient : PGL2QuotientStatement := by
  refine ⟨adjointQuotientExistence ℚ GLscheme
    (GeneralLinear.isConnectedReductiveStatement ℚ (Fin 2)), ?_⟩
  intro G q hq
  have hs := split_image hq (GeneralLinear.diagonalTorus (Fin 2) (CommRingCat.of ℚ))
    (isSplitTorus_splitTorus _) (GeneralLinear.isMaximalTorus_diagonalTorus ℚ)
  refine ⟨hs, ?_, coordinates_of_quotient hq⟩
  obtain ⟨T, i, ht, hi⟩ := hs
  have hG := hq.isAdjoint.isSemisimple.isConnectedReductive
  have hZ : (torusCentralizer i).IsRepresentedBy i := by
    let : IsClosedImmersion i.hom.hom.left := hi.2.1
    exact ⟨Over.mono_of_mono_left _, (maximalTorusCentralizer ℚ G hG T i hi).symm⟩
  exact ht.isQuasiSplit_of_torusCentralizer hG i i hZ hi.1

end Langlands.Stabilization.Descent
