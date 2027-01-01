import Langlands.Endoscopy.LieTrace.Sl2DilationProof
import Langlands.Endoscopy.Weighted.GeometricLie
import Langlands.Endoscopy.Generic.SemisimpleTwistedChart
import Langlands.GroupScheme.KillingPositiveIndexTransport
import Langlands.GroupScheme.Lie.SubgroupTangent
import Langlands.GroupScheme.Reductive.AdjointOuterFiniteOrder

/-! # Twisted fixed subgroups and rational weight dilations -/

noncomputable section
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj
namespace Langlands.Endoscopy.Generic.Transverse
open GroupScheme Weighted Weighted.RationalLie Langlands.Algebra SimultaneousTransfer
open scoped GroupScheme.Lie.FieldLie Weighted.RationalLie

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]

/-- Move the inner factor to the other side so that the ordinary coordinates
can be translated on the left by `s`. -/
theorem turn (α : G ≅ G) (s : rationalPoints G) (hs : (adjointDifferential α s).IsSemisimple) :
    ∃ b : G ≅ G, (∀ k, rationalPoints.map α.hom (MulAut.conj s k) = rationalPoints.map b.hom k) ∧
      Module.End.IsSemisimple (lieKernelLieEquivOfIso b F).toLinearMap := by
  refine ⟨G.innerIso s ≪≫ α,?_,?_⟩
  · intro k
    rw [MulAut.conj_apply,← rationalPoints_map_innerIso_hom,rationalPoints.map_apply,
      rationalPoints.map_apply,rationalPoints.map_apply,Iso.trans_hom,Grp.comp_hom_hom,Category.assoc]
  · refine (LinearEquiv.isSemisimple_iff _ _ (lieKernelLieEquivOfIso (G.innerIso s) F).toLinearEquiv ?_).mpr hs
    apply LinearMap.ext
    intro x
    change Lie.targetMapLinear (G.innerIso s).hom F
      (Lie.targetMapLinear ((G.innerIso s) ≪≫ α).hom F x) =
        Lie.targetMapLinear (α ≪≫ G.innerIso s).hom F (Lie.targetMapLinear (G.innerIso s).hom F x)
    rw [Iso.trans_hom,Iso.trans_hom,Lie.targetMapLinear_comp,Lie.targetMapLinear_comp]
    rfl

variable (b : G ≅ G)
local notation "L" => Space G
local notation "T" => lieKernelLieEquivOfIso b F
local notation "Y" => lieEquivFixedSubalgebra T

/-- The differential of a point fixed by `b` commutes with its tangent action. -/
theorem commutes [LocallyOfFiniteType G.X.hom] (k : rationalPoints G)
    (hk : rationalPoints.map b.hom k = k) (v : L) :
    T (conjugation G k v) = conjugation G k (T v) := by
  have h := GeometricLie.target_smul G b.hom k v
  rw [hk] at h
  exact h

open private Langlands.Endoscopy.LieTrace.Sl2Weights.map_triple from
  Langlands.Endoscopy.LieTrace.Sl2DilationProof

set_option maxHeartbeats 1200000 in
/-- Apply the rational weight dilation theorem in the represented fixed
subgroup, and map the resulting point back to the ambient group. -/
theorem dilation [CharZero F] [LocallyOfFiniteType G.X.hom]
    {h z w : Y} (ht : IsSl2Triple h z w) (t : Fˣ) :
    ∃ k : rationalPoints G, rationalPoints.map b.hom k = k ∧
      ∀ (y : Y) (m : ℤ), ⁅h,y⁆ = (m : F) • y → conjugation G k y = (t.val ^ m) • (y : L) := by
  obtain ⟨C,i,hi,hic⟩ := endomorphismFixedSubgroup_isClosedRepresentable b.hom
  have : IsClosedImmersion i.hom.hom.left := hic
  have : IsAffineHom C.X.hom := by rw [← Over.w i.hom.hom]; infer_instance
  have : Mono i.hom.hom := hi.1
  let j := Lie.targetMapLinear i F
  have hi' : Function.Injective j := Lie.targetMapLinear_injective i F
  have hf (x : L) : x ∈ (Y).toSubmodule ↔ ∃ y : Space C, j y = x := by
    have he : T x = x ↔ x ∈ (endomorphismFixedSubgroup b.hom).lie F := by
      constructor
      · intro h
        exact congrArg (fun z : L => z.toMul.val) h
      · intro h
        exact Additive.toMul.injective (Subtype.ext h)
    rw [SubgroupFunctor.lie_eq_range _ F i hi] at he
    exact (mem_lieEquivFixedSubalgebra_iff T x).trans he
  let j' := j.codRestrict (Y).toSubmodule (fun x => (hf _).mpr ⟨x,rfl⟩)
  have hj : Function.Bijective j' := by
    refine ⟨fun _ _ he => hi' (congrArg Subtype.val he),?_⟩
    intro y
    obtain ⟨x,hx⟩ := (hf _).mp y.property
    exact ⟨x,Subtype.ext hx⟩
  let e : Space C ≃ₗ⁅F⁆ Y := { LinearEquiv.ofBijective j' hj with
    map_lie' := fun {x y} => Subtype.ext (Lie.targetMapLinear_lie i x y) }
  have he (y : Y) : j (e.symm y) = y := congrArg Subtype.val (e.apply_symm_apply y)
  obtain ⟨k,hk⟩ := LieTrace.sl2Dilation C
    (Langlands.Endoscopy.LieTrace.Sl2Weights.map_triple e.symm ht) t
  refine ⟨rationalPoints.map i k,?_,?_⟩
  · apply (mem_endomorphismFixedSubgroup b.hom _).mp
    rw [← hi.2]
    exact ⟨k,rfl⟩
  · intro y m hy
    have hm : ⁅e.symm h,e.symm y⁆ = (m : F) • e.symm y := by rw [← e.symm.map_lie,hy,map_smul]
    have hh := congrArg j (hk (e.symm y) m hm)
    rw [j.map_smul,he] at hh
    have hact : j (k • e.symm y) = rationalPoints.map i k • j (e.symm y) :=
      GeometricLie.target_smul C i k _
    rw [hact,he] at hh
    exact hh

end Langlands.Endoscopy.Generic.Transverse
