import Langlands.Ngo.Hitchin.InducedReductionAtlasArbitraryOrderReduction
import Langlands.Ngo.Hitchin.StackFamilyAtlas
import Langlands.Ngo.Hitchin.RegularNormFibresProof
import Langlands.GroupScheme.TorsorTwistProof

/-! # Lifted charts for the norm and differences from bundle charts: proof of the reduction -/

noncomputable section
universe u v w e
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.AlgebraicGeometry

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

/-- Coordinates for a power of a power: `W ≅ K ^ G` and `K ≅ J ^ I` give `W ≅ J ^ (I × G)`. -/
def PowerCoordinates.comp {S : Scheme.{u}} {J K W : CommGroupScheme S}
    {I : Type w} [Fintype I] {G : Type v} [Fintype G]
    (D : PowerCoordinates J K I) (Q : PowerCoordinates K W G) :
    PowerCoordinates J W (I × G) where
  proj x := Q.proj x.2 ≫ D.proj x.1
  single x := D.single x.1 ≫ Q.single x.2
  diag x := by
    rw [Category.assoc, ← Category.assoc (Q.single x.2), Q.diag, Category.id_comp, D.diag]
  offDiag x y h := by
    rw [Category.assoc, ← Category.assoc (Q.single x.2)]
    by_cases hg : x.2 = y.2
    · rw [hg, Q.diag, Category.id_comp]
      exact D.offDiag _ _ (fun hi => h (Prod.ext hi hg))
    · rw [Q.offDiag _ _ hg, Limits.zero_comp, Limits.comp_zero]
  total := by
    rw [Fintype.sum_prod_type_right]
    have h (g : G) : ∑ i, (Q.proj g ≫ D.proj i) ≫ D.single i ≫ Q.single g =
        Q.proj g ≫ Q.single g := by
      calc ∑ i, (Q.proj g ≫ D.proj i) ≫ D.single i ≫ Q.single g
          = Q.proj g ≫ (∑ i, D.proj i ≫ D.single i) ≫ Q.single g := by
            rw [Preadditive.sum_comp, Preadditive.comp_sum]
            simp only [Category.assoc]
        _ = Q.proj g ≫ Q.single g := by rw [D.total, Category.id_comp]
    simp only [h]
    exact Q.total

/-- A smooth surjective presentation of the target stack by a family of torsors receiving
an equivariant map from a family of source torsors gives a reduction atlas. -/
def ReductionAtlas.ofPresentation {k : Type u} [Field k] {X : Over (Spec (.of k))}
    {J K : CommGroupScheme X.left} {i : J ⟶ K} {U : Over (Spec (.of k))}
    [LocallyOfFiniteType U.hom] (P : Bun X J.toGrp U) (Q : Bun X K.toGrp U)
    (a : Along ((GroupScheme.baseChange (family X U).hom).map (CommGroupScheme.groupHom i)) P Q)
    (h : Stacks.IsSmoothSurjectivePresentation (bunStack X K.toGrp)
      ((bunStackEquivalence X K.toGrp U).functor.obj Q)) :
    ReductionAtlas X i where
  atlas := familyAtlasOfPresentation h
  lft := ‹_›
  source := P
  target := Q
  along := a
  obj := rfl

/-- The pulled back group on a curve family is affine for an affine group. -/
private theorem familyGroup_affine {k : Type u} [Field k] (X : Over (Spec (.of k)))
    (H : CommGroupScheme X.left) [IsAffineHom H.X.hom] (V : Over (Spec (.of k))) :
    IsAffineHom (familyGroup X H.toGrp V).X.hom := by
  change IsAffineHom (Limits.pullback.snd H.X.hom (family X V).hom)
  exact isAffineHom_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback H.X.hom (family X V).hom) ‹IsAffineHom H.X.hom›

/-- The pulled back group on a curve family is smooth for a smooth group. -/
private theorem familyGroup_smooth {k : Type u} [Field k] (X : Over (Spec (.of k)))
    (H : CommGroupScheme X.left) [Smooth H.X.hom] (V : Over (Spec (.of k))) :
    Smooth (familyGroup X H.toGrp V).X.hom := by
  change Smooth (Limits.pullback.snd H.X.hom (family X V).hom)
  infer_instance

/-- A locally finite type presentation of the source stack, extension of torsors along a
smooth surjection with geometric lifting, and affineness give a reduction atlas. -/
private theorem reductionAtlas_of_source {k : Type u} [Field k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    {J K : CommGroupScheme X.left} [IsAffineHom J.X.hom] [Smooth J.X.hom]
    [IsAffineHom K.X.hom] [Smooth K.X.hom] (i : J ⟶ K)
    (h2 : ExtensionPresentationStatement.{u})
    (hs : Smooth (CommGroupScheme.groupHom i).hom.hom.left)
    (hp : Surjective (CommGroupScheme.groupHom i).hom.hom.left)
    (hl : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (c : Spec (.of Ω) ⟶ Spec (.of k))
      (R : Bun X K.toGrp (Over.mk c)), ∃ P : Bun X J.toGrp (Over.mk c),
        Nonempty (Along ((GroupScheme.baseChange (family X (Over.mk c)).hom).map
          (CommGroupScheme.groupHom i)) P R))
    (ha : Stacks.HasLocallyFiniteTypeSmoothSchemeAtlas (bunStack X J.toGrp)) :
    Nonempty (ReductionAtlas X i) := by
  obtain ⟨U, ξ, hU, hξ⟩ := ha
  let P := (bunStackEquivalence X J.toGrp U).inverse.obj ξ
  have := familyGroup_affine X J U
  have := familyGroup_affine X K U
  have := familyGroup_smooth X K U
  obtain ⟨R, ⟨a⟩⟩ := Along.exists_extension twistedTorsorStatement
    ((GroupScheme.baseChange (family X U).hom).map (CommGroupScheme.groupHom i)) P
  exact ⟨ReductionAtlas.ofPresentation P R a (h2 X i hs hp hl P R ⟨a⟩ hξ)⟩

/-- Proof of `InducedReductionAtlasArbitraryOrderReductionStatement`. -/
theorem inducedReductionAtlasArbitraryOrderReduction :
    InducedReductionAtlasArbitraryOrderReductionStatement.{u, v, w, e} := by
  intro h1 h1' h2 h3 k _ _ X _ _ _ Z p hp J K W _ _ _ G _ _ I _ N _ E σ D b ρ Q O _ hO hσ A
  have := hp.finite
  have := hp.flat
  have := hp.presentation
  have := hp.onto
  have := D.affine
  have := D.smooth
  have := Q.affine
  have := Q.smooth
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have : ConnectedSpace X.left := GeometricallyConnected.connectedSpace_of_subsingleton X.hom
  have : IrreducibleSpace X.left := irreducibleSpace_of_smooth_connected X.hom
  have : AlgebraicGeometry.IsNoetherian X.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian X.hom
      __ := QuasiCompact.compactSpace_of_compactSpace X.hom }
  have hdim : topologicalKrullDim X.left ≤ 1 := by
    exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension X.hom 1
  have hc := regularNormFibres E σ D b ρ Q O hσ
  have hF := A.neutral_fixed hdim hO (fun y hy => (hc y hy).1)
  have hK := A.neutral_kernel hdim hO (fun y hy => (hc y hy).2)
  have := Q.normKernel_affine (E.inducedAction σ D b ρ)
  have : IsAffineHom A.fixed.group.X.hom := hF.affine
  have : IsAffineHom A.kernel.group.X.hom := hK.affine
  have hL := h3 X hp E σ D b ρ Q O hO hσ A
  exact ⟨reductionAtlas_of_source X A.norm h2 A.norm_smooth A.norm_quotient.2.1
      (fun Ω _ _ c => (hL Ω c).1) (h1 X p E D),
    reductionAtlas_of_source X A.diff h2 A.diff_smooth A.diff_quotient.2.1
      (fun Ω _ _ c => (hL Ω c).2) (h1' X p E (D.comp Q))⟩

end Langlands.Ngo.Hitchin
