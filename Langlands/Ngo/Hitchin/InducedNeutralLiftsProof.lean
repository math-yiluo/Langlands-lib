import Langlands.Ngo.Hitchin.InducedNeutralLifts
import Langlands.Ngo.Hitchin.InducedNeutralTori
import Langlands.Ngo.Hitchin.CurveTorsorCharts
import Langlands.Ngo.Hitchin.RegularNormFibresProof
import Langlands.Ngo.Hitchin.NeutralAffine
import Langlands.AbelianScheme.Tate.BaseChangeCoherence
import Langlands.AbelianScheme.KernelBaseChange
import Langlands.GroupScheme.CentralIsogeny.FpqcReflection
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # Geometric lifts for the norm and the differences -/

noncomputable section
universe u v w e
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

/-- Apply the curve lifting argument after extending the field of constants.
The kernel of the new quotient is the pullback of the old kernel. -/
private theorem geometric_lift {k : Type u} [Field k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    {H G : CommGroupScheme X.left} [IsAffineHom H.X.hom] [Smooth H.X.hom]
    [IsAffineHom G.X.hom] [Smooth G.X.hom] (i : H ⟶ G)
    (hs : Smooth (CommGroupScheme.groupHom i).hom.hom.left)
    (hq : Surjective (CommGroupScheme.groupHom i).hom.hom.left)
    {O : X.left.Opens} (ho : (O : Set X.left).Nonempty)
    (ht : ∀ {F : Type u} [Field F] (x : Spec (.of F) ⟶ X.left),
      Set.range x ⊆ (O : Set X.left) → ToricFibre (CommGroupScheme.groupHom i) x)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (c : Spec (.of Ω) ⟶ Spec (.of k))
    (R : Bun X G.toGrp (Over.mk c)) : ∃ P : Bun X H.toGrp (Over.mk c),
      Nonempty (Along ((baseChange (family X (Over.mk c)).hom).map
        (CommGroupScheme.groupHom i)) P R) := by
  let b := (family X (Over.mk c)).hom
  let f := projection X (Over.mk c)
  let q := CommGroupScheme.groupHom i
  have : Surjective c := ⟨fun x => ⟨IsLocalRing.closedPoint Ω, Subsingleton.elim _ x⟩⟩
  have : Surjective b := inferInstanceAs (Surjective (pullback.snd c X.hom))
  have : SmoothOfRelativeDimension 1 f :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst c X.hom))
  have : IsProper f := inferInstanceAs (IsProper (pullback.fst c X.hom))
  have : GeometricallyConnected f := inferInstanceAs (GeometricallyConnected (pullback.fst c X.hom))
  have : IsAffineHom ((baseChange b).obj H.toGrp).X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback H.X.hom b) ‹IsAffineHom H.X.hom›
  have : IsAffineHom ((baseChange b).obj G.toGrp).X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback G.X.hom b) ‹IsAffineHom G.X.hom›
  have : Smooth ((baseChange b).obj H.toGrp).X.hom :=
    inferInstanceAs (Smooth (pullback.snd H.X.hom b))
  have : Smooth ((baseChange b).obj G.toGrp).X.hom :=
    inferInstanceAs (Smooth (pullback.snd G.X.hom b))
  have : Smooth ((baseChange b).map q).hom.hom.left :=
    MorphismProperty.of_isPullback (baseChange_map_isPullback b q).flip hs
  have hq' : Surjective ((baseChange b).map q).hom.hom.left :=
    MorphismProperty.of_isPullback (baseChange_map_isPullback b q).flip hq
  have ho' : (↑(b ⁻¹ᵁ O) : Set (family X (Over.mk c)).left).Nonempty := by
    obtain ⟨z, hz⟩ := ho
    obtain ⟨y, rfl⟩ := b.surjective z
    exact ⟨y, hz⟩
  refine CurveTorsorLifting.lift f R ((baseChange b).map q) hq' ho' ?_
  intro F _ x hx
  obtain ⟨hH, hG, hK⟩ := ht (x ≫ b) (by rintro _ ⟨y, rfl⟩; exact hx ⟨y, rfl⟩)
  exact ⟨IsTorus.of_iso (baseChangeCompIso b x H.toGrp).symm hH,
    IsTorus.of_iso (baseChangeCompIso b x G.toGrp).symm hG,
    IsTorus.of_iso (((baseChange x).mapIso (kernelBaseChangeIso b q).symm) ≪≫
      (baseChangeCompIso b x (GroupScheme.kernel q)).symm) hK⟩

/-- Both neutral presentations lift torsors on every geometric fibre of the curve. -/
theorem inducedNeutralLifts : InducedNeutralLiftsStatement.{u,v,w,e} := by
  intro k _ _ X _ _ _ Z p hp J K W _ _ _ G _ _ I _ N _ E σ D b ρ Q O _ hO hσ A Ω _ _ c
  have := hp.finite
  have := hp.flat
  have := hp.presentation
  have := hp.onto
  have := D.affine
  have := D.smooth
  have := Q.affine
  have := Q.smooth
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have : IsIntegral X.left := Langlands.AlgebraicGeometry.isIntegral_of_smooth_geometricallyConnected X.hom
  have : AlgebraicGeometry.IsNoetherian X.left := isNoetherian_of_locallyOfFiniteType X.hom
  have hdim : topologicalKrullDim X.left ≤ 1 := by
    exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension X.hom 1
  have hc := regularNormFibres E σ D b ρ Q O hσ
  have hF := A.neutral_fixed hdim hO (fun y hy => (hc y hy).1)
  have hK := A.neutral_kernel hdim hO (fun y hy => (hc y hy).2)
  have := Q.normKernel_affine (E.inducedAction σ D b ρ)
  have : IsAffineHom A.fixed.group.X.hom := hF.affine
  have : IsAffineHom A.kernel.group.X.hom := hK.affine
  exact ⟨geometric_lift X A.norm A.norm_smooth A.norm_quotient.2.1 hO
      (fun x hx => (inducedNeutralTori X hp E σ D b ρ Q O hO hσ A x hx).1) c,
    geometric_lift X A.diff A.diff_smooth A.diff_quotient.2.1 hO
      (fun x hx => (inducedNeutralTori X hp E σ D b ρ Q O hO hσ A x hx).2) c⟩

end Langlands.Ngo.Hitchin
