import Langlands.Endoscopy.Global.ZDual
import Langlands.Endoscopy.Global.ZDualPinning
import Langlands.Endoscopy.Global.ZDualTori
import Langlands.Endoscopy.Global.ZDualKernel
import Langlands.Group.MatrixTorusExtensionProof
import Langlands.Endoscopy.Global.ZDualProjectionProof
import Langlands.GroupScheme.Torus.SplitSubtorusRetract

/-! # Realizing the dual of a quasi-split z-extension -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Data Langlands.Endoscopy.TwistedTransferFactor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Global.ZDual

section

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {D : S.Datum}
  (R : Realization D) (z : ZExtension R.group.G)
  {L : MatrixLGroup (Field.absoluteGaloisGroup F)} (M : DualModel F z.H L)

local notation "K" => AlgebraicClosure F

omit [NumberField F] in
theorem isChart {G : GroupScheme (Spec (CommRingCat.of F))}
    (N : DualModel F G L) (a : Choice F G) :
    Langlands.Group.MatrixTorusExtension.IsChart L.dual (N.embed a) :=
  ⟨N.algebraic, L.connected, N.reductive, (N.isDual a).1, (N.isDual a).2.1,
    (N.isDual a).2.2.1, (N.isDual a).2.2.2.1⟩

/-- Apply an extension result on the complex groups to the map on the tori.
Only the comparison of conjugations on the image torus enters the action argument. -/
theorem matrixInclusion_of_extension
    (extend : Langlands.Group.MatrixTorusExtension.ExtensionStatement) :
    Nonempty (MatrixInclusion R z M) := by
  let a := reference R z
  let b₀ := chosenChoice F R.group.G z.isZExtension.target_reductive
  obtain ⟨b, r, hr⟩ := a.exists_torusFactorization b₀ z.p
  obtain ⟨ha, fa⟩ := (a.geometric_isSplitTorus K).free_finite_cocharacterLattice
  obtain ⟨hb, fb⟩ := (b.geometric_isSplitTorus K).free_finite_cocharacterLattice
  obtain ⟨i, hclosed, hi, ht, hgen, hact⟩ :=
    extend (Y := b.lattice K) (Y₁ := a.lattice K) R.galoisL.dual L.dual
      (R.dualModel.embed b) (M.embed a) (isChart R.dualModel b) (isChart M a)
      (a.torusLatticeMap b K ((CommGroupScheme.baseChange (algebraBaseMap F K)).map r))
      (torus_surjective z a b r hr) (dual_roots_bijOn z R.dualModel M a b r hr)
      (dual_normalizers z R.dualModel M a b r hr)
  exact ⟨⟨i, hclosed, hi, hgen,
    intertwines_of_tori R.dualModel M a b r i hi hgen hact, b, r, hr.symm, ht⟩⟩

end

/-- With the matrix inclusions available, the pinned model gives all the
coordinates, and its section extends the central projection to the Weil pullback. -/
theorem of_matrixInclusions
    (incl : ∀ {F : Type} [Field F] [NumberField F] {S : Setting F} {D : S.Datum}
      (R : Realization D) (z : ZExtension R.group.G)
      {L : MatrixLGroup (Field.absoluteGaloisGroup F)} (M : DualModel F z.H L),
        Nonempty (MatrixInclusion R z M)) :
    Realization.ZDualStatement := by
  intro F _ _ S _ D R z hqs
  obtain ⟨L, M, s, hs⟩ := exists_pinned_model hqs
  obtain ⟨A⟩ := incl R z M
  let d := realization R z M A s hs
  have hsec : ∀ w, (d.s w).val = (s (S.projection w), w) := fun _ => rfl
  have hg := realization_galois R z M A s hs
  have hx := realization_lift R z M A s hs
  have ht : ∃ (a : Choice F z.H) (b : Choice F R.group.G) (r : a.torus ⟶ b.torus),
      CommGroupScheme.groupHom r ≫ b.inclusion = a.inclusion ≫ z.p ∧
      ∀ (x : TorusDualPoints b) (hx : (R.dualModel.embed b x, (1 : S.W)) ∈ D.datum.group),
        (d.i ⟨⟨_, hx⟩, rfl⟩).val.1 = M.embed a (dualPullback a b
          ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map r) x) :=
    ⟨reference R z, A.torus, A.r, A.square, realization_torus R z M A s hs⟩
  have hnew : let a₀ := reference R z
              ∀ χ, (d.new χ).val.1 = M.embed a₀
                (χ.comp (a₀.projection (AlgebraicClosure F)).toAddMonoidHom.toMultiplicative) :=
    fun _ => rfl
  obtain ⟨P, hPs, hPi⟩ := Realization.zDualProjection R z M d s hs hsec hg ht hnew hx
  exact ⟨L, M, d, s, P, hs, hsec, hg, hPs, hPi, ht, fun _ => rfl, hx⟩

end Langlands.Endoscopy.Global.ZDual

namespace Langlands.Endoscopy.Global.Realization

theorem zDual_of_extension (extend : Langlands.Group.MatrixTorusExtension.ExtensionStatement) :
    ZDualStatement := by
  refine ZDual.of_matrixInclusions ?_
  intro F _ _ S D R z L M
  exact ZDual.matrixInclusion_of_extension R z M extend

/-- A compatible dual realization for a quasi-split z-extension. -/
theorem zDual : ZDualStatement :=
  zDual_of_extension Langlands.Group.MatrixTorusExtension.extension

end Langlands.Endoscopy.Global.Realization
