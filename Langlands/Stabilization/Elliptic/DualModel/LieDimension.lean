import Langlands.Group.DiagonalTorusRoots
import Langlands.Group.MatrixGroupCentralRadical
import Langlands.Stabilization.Elliptic.DualModel
import Langlands.Stabilization.Elliptic.DualRealization.Assembly
import Langlands.GroupScheme.Lie.IdentityComponentWeights
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.Endoscopy.Data.OutProof

/-! # The dimension of the dual group of a dual model -/

noncomputable section

universe u

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Langlands.Group.AlgebraicMatrixPowers Langlands.Group.MatrixGroupLieAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme

variable {R : CommRingCat.{u}} {H G : GroupScheme (Spec R)} {T : CommGroupScheme (Spec R)}
  [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]

/-- Composing a torus map with an isomorphism of group schemes does not change its roots. -/
theorem roots_comp_of_isIso (f : H ⟶ G) [IsIso f] (i : T.toGrp ⟶ H) :
    roots (i ≫ f) = roots i := by
  have : IsIso f.hom.hom := inferInstance
  have hs : Smooth f.hom.hom.left := inferInstance
  ext α
  exact and_congr Iff.rfl (not_congr (by
    simpa only [Submodule.subsingleton_iff_eq_bot] using
      (smoothMonoWeightEquiv f hs i α).toEquiv.subsingleton_congr.symm))

end Langlands.GroupScheme

namespace Langlands.Stabilization.Elliptic

variable {F : Type} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

/-- The geometric cocharacter lattice of a chosen maximal torus is free. -/
theorem Choice.free_lattice [PerfectField F] (a : Choice F G) : Module.Free ℤ (a.lattice K) :=
  (isSplitTorus_baseChange_of_isSepClosure a.torus a.isMaximal.1).free_finite_cocharacterLattice.1

namespace DualModel

variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

/-- The dual torus of a dual embedding is polynomially defined: it is its own centralizer in the
polynomially defined dual group. -/
theorem isPolynomiallyDefined_range_embed (M : DualModel F G L) (a : Choice F G) :
    IsPolynomiallyDefined (M.embed a).range := by
  rw [← (M.isDual a).2.2.2.1]
  exact isPolynomiallyDefined_inf_centralizer (Endoscopy.Data.isPolynomiallyDefined_dual M.algebraic) _

/-- The dimension of the Lie algebra of the dual group of a dual model is the rank of the
geometric cocharacter lattice plus the number of dual roots. -/
theorem finrank_lieAlgebra_dual [PerfectField F] (M : DualModel F G L) (a : Choice F G) :
    Module.finrank ℂ (lieAlgebra L.dual (Endoscopy.Data.isPolynomiallyDefined_dual M.algebraic)) =
      Module.finrank ℂ (a.lattice K →+ ℂ) + Nat.card {x // IsDualRoot a L (M.embed a) x} := by
  have := Choice.free_lattice a
  obtain ⟨hj, hSG, ⟨p, w, hp⟩, hcent, -, -⟩ := M.isDual a
  have := hasCentralRadical (hG := Endoscopy.Data.isPolynomiallyDefined_dual M.algebraic)
    L.connected M.reductive
  exact Group.DiagonalTorusLie.finrank_lieAlgebra_eq (M.embed a) _ hj hp
    (isPolynomiallyDefined_range_embed M a) hcent hSG

/-- The dual roots of a dual embedding are as many as the roots of the geometric maximal torus. -/
theorem card_dualRoots (M : DualModel F G L) (a : Choice F G)
    [IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom] :
    Nat.card {x // IsDualRoot a L (M.embed a) x} =
      Nat.card (roots (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
        ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion)) := by
  obtain ⟨-, -, -, -, ⟨h, J, hJ, P, hP, -, hco⟩, -⟩ := M.isDual a
  have h1 : Nat.card {x // IsDualRoot a L (M.embed a) x} = Nat.card (Set.range P.coroot) := by
    rw [hco]
    rfl
  rw [h1, Nat.card_congr (Equiv.ofInjective _ P.coroot.injective).symm,
    Nat.card_congr (Equiv.ofInjective _ P.root.injective), hP.2.1]

/-- Dual models of isomorphic connected reductive groups have dual groups of the same
dimension. -/
theorem finrank_lieAlgebra_dual_eq_of_iso [PerfectField F]
    {L' : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F G L)
    (M' : DualModel F H L') (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (e : G ≅ H) :
    Module.finrank ℂ (lieAlgebra L.dual (Endoscopy.Data.isPolynomiallyDefined_dual M.algebraic)) =
      Module.finrank ℂ
        (lieAlgebra L'.dual (Endoscopy.Data.isPolynomiallyDefined_dual M'.algebraic)) := by
  obtain ⟨a⟩ := nonempty_choice F G hG
  obtain ⟨c⟩ := nonempty_choice F H hH
  let a' := DualRealization.transportChoice a e c
  obtain ⟨-, -, -, -, ⟨hGK, -⟩, -⟩ := M.isDual a
  obtain ⟨-, -, -, -, ⟨hHK, -⟩, -⟩ := M'.isDual a'
  have := hGK.isAffineHom
  have := hHK.isAffineHom
  rw [M.finrank_lieAlgebra_dual a, M'.finrank_lieAlgebra_dual a', M.card_dualRoots a,
    M'.card_dualRoots a']
  have hmap : (GroupScheme.baseChange (algebraBaseMap F K)).map a'.inclusion =
      (GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map e.hom :=
    Functor.map_comp _ _ _
  rw [hmap, roots_comp_of_isIso]
  rfl

end DualModel

end Langlands.Stabilization.Elliptic
