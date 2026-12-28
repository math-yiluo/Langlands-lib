import Langlands.Endoscopy.LieKernel.OrdinaryChangeDetection
import Langlands.Endoscopy.LieKernel.OrdinaryImageIsometry
import Langlands.Endoscopy.LieKernel.InnerIsometry
import Langlands.Endoscopy.TransferFactor.TorusIsoTransport

/-! # The two root identifications and their Lie values -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieTrace

open TransferFactor AlgebraicFundamentalGroup LieKernel Weighted Weighted.RationalLie
open scoped GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

set_option backward.isDefEq.respectTransparency false

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G S H}

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "CBC" => CommGroupScheme.baseChange (algebraBaseMap F K)

private local instance (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom] :
    IsAffineHom ((BC).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

/-- The differential of a geometric character at a rational Lie coordinate. -/
def chartValue {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (t : lieKernel T.toGrp F) (α : splitCharacters F K T) : K :=
  let w := (Lie.kernelBaseChangeEquiv F K T.toGrp K).symm
    (lieKernelMap T.toGrp (Algebra.ofId F K) t)
  (Lie.characterValue α w.val : DualNumber K).snd

theorem chartValue_pullback {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom T.toGrp.X.hom] [IsAffineHom U.toGrp.X.hom]
    (a : T ≅ U) {t : lieKernel T.toGrp F} {u : lieKernel U.toGrp F}
    (ht : Lie.targetMap (CommGroupScheme.groupHom a.hom) F t = u) (α : splitCharacters F K U) :
    chartValue (T := T) t (splitCharactersCongr K a.symm α) = chartValue (T := U) u α := by
  subst u
  have h := congrArg Additive.toMul
    (baseChange_targetMapLinear (K := K) (CommGroupScheme.groupHom a.hom) (Additive.ofMul t))
  let x := (Lie.kernelBaseChangeEquiv F K T.toGrp K).symm (lieKernelMap T.toGrp (Algebra.ofId F K) t)
  change (Lie.kernelBaseChangeEquiv F K U.toGrp K).symm
    (lieKernelMap U.toGrp (Algebra.ofId F K) (Lie.targetMap (CommGroupScheme.groupHom a.hom) F t)) =
    Lie.targetMap (CommGroupScheme.groupHom ((CBC).map a.hom)) K x at h
  unfold chartValue
  dsimp only
  rw [h]
  exact congrArg (fun z : (DualNumber K)ˣ => (z : DualNumber K).snd)
    (Lie.characterValue_comp ((CBC).map a.hom) α x.val)

namespace OrdinaryContext

variable [IsSepClosure F K] {y : Space H} {x : Space G} {z : Space S}

set_option maxHeartbeats 900000 in
theorem ImageAt.roots_iff (D : C.ImageAt y z) (hS : IsConnectedReductive S)
    (hH : IsConnectedReductive H) (hroot : C.CarriesRoots) (α : splitCharacters F K D.Z.T) :
    splitCharactersCongr K D.a.symm α ∈ rootFinset K D.Y.i ↔
      α ∈ rootFinsetFrom K D.Z.i D.Y.i D.a.hom := by
  classical
  have hf := roots_baseChange_finite hH D.Y.i
    (isSplitTorus_baseChange_of_isSepClosure (E := K) _ D.Y.maximal.1)
  rw [rootFinsetFrom, Finset.mem_filter, ← mem_rootFinset hf]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  obtain ⟨g, e, gH, eH, he, heH, hy⟩ := D.admissible
  obtain ⟨k, hk⟩ := (mem_roots_iff_transported hH D.Y.maximal heH _).mp h
  obtain ⟨i, _, hr⟩ := hroot k
  refine (mem_roots_iff_transported hS D.Z.maximal he _).mpr ⟨i, ?_⟩
  exact (splitCharactersCongr K D.a.symm).injective ((D.root_pullback e eH hy k i hr).trans hk)

omit [LocallyOfFiniteType G.X.hom] in
set_option maxHeartbeats 900000 in
theorem Diagram.roots_iff [IsAlgClosed K] (d : C.Diagram y x) (hG : IsConnectedReductive G)
    (hS : IsConnectedReductive S) (α : splitCharacters F K d.target.Z.T) :
    splitCharactersCongr K d.b.symm α ∈ rootFinset K d.X.i ↔ α ∈ rootFinset K d.target.Z.i := by
  have := d.X.smooth
  have := d.X.isReduced_baseChange K
  obtain ⟨φ, hφ⟩ := C.algebraic
  let c := coverPoints F K C.sc d.lift
  let f := φ ≪≫ ((BC).obj S).innerIso (GeometricLie.sectionOver K c)
  have h := baseChange_map_eq_comp_innerIso φ C.twist hφ d.X.i
    (CommGroupScheme.groupHom d.b.hom ≫ d.target.Z.i) c (fun t => by
      rw [← show affinePointsTarget _ d.target.Z.i (CommAlgCat.of F K)
          (affinePointsTarget _ (CommGroupScheme.groupHom d.b.hom) (CommAlgCat.of F K) t) =
        c * C.twist (affinePointsTarget _ d.X.i (CommAlgCat.of F K) t) * c⁻¹ from d.inner t]
      simp only [affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc])
  rw [Functor.map_comp] at h
  have hsq : (BC).map d.X.i ≫ f.hom =
      CommGroupScheme.groupHom ((CBC).map d.b.hom) ≫ (BC).map d.target.Z.i := h.symm
  have hfG := roots_baseChange_finite hG d.X.i
    (isSplitTorus_baseChange_of_isSepClosure (E := K) _ d.X.maximal.1)
  have hfS := roots_baseChange_finite hS d.target.Z.i
    (isSplitTorus_baseChange_of_isSepClosure (E := K) _ d.target.Z.maximal.1)
  rw [mem_rootFinset hfG, mem_rootFinset hfS]
  have he : splitCharactersCongr K d.b '' rootSet K d.X.i = rootSet K d.target.Z.i :=
    roots_image_of_transport ((CBC).mapIso d.b) f hsq
  rw [← he]
  change (splitCharactersCongr K d.b).symm α ∈ rootSet K d.X.i ↔ _
  constructor
  · exact fun ha => ⟨_, ha, AddEquiv.apply_symm_apply _ _⟩
  · rintro ⟨β, hβ, rfl⟩
    rwa [AddEquiv.symm_apply_apply]

end OrdinaryContext
end Langlands.Endoscopy.LieTrace
