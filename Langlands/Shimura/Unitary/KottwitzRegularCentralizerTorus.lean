import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange
import Langlands.GroupScheme.Adjoint.ExistenceProof
import Langlands.GroupScheme.Adjoint.InnerAction
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.Torus.WeilRestrictionGaloisPoints
import Langlands.Shimura.Unitary.KottwitzOrbitalCentralizer
import Mathlib.RingTheory.Etale.Field

/-! # The quasi-split model for a finite étale unit group -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzLocal

open GroupScheme

private theorem isBorelSubgroup_id_of_commutative {F : Type} [Field F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsCommMonObj G.X]
    (hG : IsConnectedReductive G) : IsBorelSubgroup (𝟙 G) := by
  refine ⟨?_, hG.smooth, hG.connectedSpace, isSolvableGroupScheme_of_isCommMonObj G, ?_⟩
  · change IsClosedImmersion (𝟙 G.X.left)
    infer_instance
  · intro B i f hi _ _ _ hf
    have : IsClosedImmersion i.hom.hom.left := hi
    have : Mono i.hom.hom := Over.mono_of_mono_left _
    refine ⟨⟨i, hf, Grp.hom_ext _ _ ?_⟩⟩
    apply (cancel_mono i.hom.hom).mp
    rw [← Grp.comp_hom_hom, Category.assoc, hf, Category.comp_id, Grp.id_hom_hom,
      Category.id_comp]

/-- The unit group of a finite étale algebra is a torus, split by the algebraic closure. -/
theorem isTorus_weilGm_of_etale (F B : Type) [Field F] [CommRing B]
    [Algebra F B] [Module.Finite F B] [Algebra.Etale F B] :
    IsTorus (WeilGm.groupScheme (CommRingCat.of F) B) := by
  let L := AlgebraicClosure F
  let C := L ⊗[F] B
  let e : C ≃ₐ[L] PrimeSpectrum C → L := Algebra.FormallyEtale.equivPiOfIsSepClosed L C
  have : IsArtinianRing C := isArtinian_of_tower L inferInstance
  have : Finite (PrimeSpectrum C) := inferInstance
  exact ⟨L, inferInstance, inferInstance, PrimeSpectrum C, inferInstance,
    ⟨(WeilGm.algebraBaseChangeIso (CommRingCat.of F) (CommRingCat.of L) B).trans
      ((WeilGm.congrIso e).trans (WeilGm.splitIso (CommRingCat.of L) (PrimeSpectrum C)))⟩⟩

/-- A connected reductive commutative field group is its own geometric Borel. -/
theorem isQuasiSplit_of_commutative {F : Type} [Field F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsCommMonObj G.X]
    (hG : IsConnectedReductive G) : IsQuasiSplit G := by
  let b := toAlgebraicClosure F
  let Gbar := (GroupScheme.baseChange b).obj G
  have : IsCommMonObj Gbar.X := Functor.isCommMonObj_obj (F := Over.pullback b) (M := G.X)
  refine ⟨hG, G, 𝟙 G, isBorelSubgroup_id_of_commutative G hG, ?_⟩
  change IsBorelSubgroup ((GroupScheme.baseChange b).map (𝟙 G))
  rw [(GroupScheme.baseChange b).map_id]
  exact isBorelSubgroup_id_of_commutative Gbar hG.baseChange_toAlgebraicClosure

/-- A quasi-split field group with its full-centre quotient and the induced action. -/
def QuasiSplitCentralizer.ofGroup {p : ℕ} [Fact p.Prime]
    (G : GroupScheme (Spec (CommRingCat.of (BaseField p))))
    (hG : IsQuasiSplit G) : QuasiSplitCentralizer p := by
  let h := adjointQuotientExistence _ G hG.isConnectedReductive
  let q := h.choose_spec.choose
  let hq := h.choose_spec.choose_spec
  refine ⟨G, hG, h.choose, q, ⟨hq.flat, hq.surjective, hq.locallyOfFinitePresentation,
    hq.kernel_range_eq_center⟩, hq.innerAction, ?_⟩
  apply AutomorphicAction.ext_act
  intro T x y
  rw [AutomorphicAction.restrict_act, hq.innerAction_act_lift]
  simp only [AutomorphicAction.conjugation_act, Grp.id_hom_hom, Category.comp_id]

end Langlands.Shimura.KottwitzLocal
