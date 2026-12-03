import Langlands.AlgebraicGeometry.AlgebraicSpace.ProperSchemeCover.ChowCoverProof
import Langlands.AlgebraicGeometry.FiberGeneralization
import Langlands.AlgebraicGeometry.GenericPointAvoidance

/-! # Generic residue fields of the weak Chow cover -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.AlgebraicSpace.ProperSchemeCover

private theorem exists_preimage_of_generic_of_denseRange
    {E Q : Scheme.{u}} [NoetherianSpace E] (r : E ⟶ Q) (hr : DenseRange r)
    {x : Q} (hx : x ∈ genericPoints Q) : ∃ z, r z = x := by
  have : Finite (irreducibleComponents E) := NoetherianSpace.finite_irreducibleComponents
  let Z : irreducibleComponents E → Set Q := fun C => closure (r '' C.val)
  have hclosed : IsClosed (⋃ C, Z C) := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hsub : Set.range r ⊆ ⋃ C, Z C := by
    rintro _ ⟨z, rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨irreducibleComponent z,
      irreducibleComponent_mem_irreducibleComponents z⟩,
      subset_closure ⟨z, mem_irreducibleComponent, rfl⟩⟩
  have hcover := closure_minimal hsub hclosed
  rw [hr.closure_eq] at hcover
  obtain ⟨C, hC⟩ := Set.mem_iUnion.mp (hcover (Set.mem_univ x))
  let η : E := C.property.1.genericPoint
  have hη : IsGenericPoint η C.val :=
    C.property.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C.val C.property)
  have hZ : Z C = closure {r η} := calc
    Z C = closure (r '' closure ({η} : Set E)) :=
      congrArg (fun t => closure (r '' t)) hη.def.symm
    _ = closure {r η} := by rw [closure_image_closure r.continuous, Set.image_singleton]
  exact ⟨η, GenericPointAvoidance.mem_genericPoints_iff.mp hx _
    (specializes_iff_mem_closure.mpr (hZ ▸ hC))⟩

private theorem finite_left_of_comp_finite {K L M : Type u}
    [Field K] [Field L] [Field M] (f : K →+* L) (g : L →+* M)
    (h : (g.comp f).Finite) : f.Finite := by
  let : Algebra K L := f.toAlgebra
  let : Algebra K M := (g.comp f).toAlgebra
  have : Module.Finite K M := h
  let φ : L →ₐ[K] M := { toRingHom := g, commutes' := fun _ => rfl }
  exact Module.Finite.of_injective φ.toLinearMap g.injective

private theorem quasiCompact_spacePullbackSnd
    {S : Scheme.{u}} {X : AlgebraicSpace S} (hX : IsSeparated X)
    {A B : Over S} [QuasiCompact A.hom]
    (a : (schemeYoneda S).obj A ⟶ X.presheaf) (b : (schemeYoneda S).obj B ⟶ X.presheaf) :
    QuasiCompact (spacePullbackSnd a b).left := by
  let m := lift (spacePullbackFst a b) (spacePullbackSnd a b)
  have : _root_.AlgebraicGeometry.IsClosedImmersion m.left :=
    isClosedImmersion_spacePullbackLift a b hX
  rw [show (spacePullbackSnd a b).left = m.left ≫ (snd A B).left from
    congrArg CommaMorphism.left (lift_snd (spacePullbackFst a b) (spacePullbackSnd a b)).symm]
  rw [Over.snd_left]
  infer_instance

/-- Every finite power of a quasi-compact chart of a separated space remains
quasi-compact over the base. -/
theorem quasiCompact_chartFibrePower_fin
    {S : Scheme.{u}} {X : AlgebraicSpace S} (hX : IsSeparated X)
    {W : Over S} [QuasiCompact W.hom]
    {π : (schemeYoneda S).obj W ⟶ X.presheaf} (hπ : IsEtale π) (n : ℕ) :
    QuasiCompact (ChartFibrePower.fin hπ.1 n).obj.hom := by
  induction n with
  | zero => exact inferInstanceAs (QuasiCompact W.hom)
  | succ n ih =>
    let P := ChartFibrePower.fin hπ.1 n
    let p : ChartFibrePower.succObj hπ.1 P ⟶ P.obj := ChartFibrePower.succSnd hπ.1 P
    have : QuasiCompact p.left := quasiCompact_spacePullbackSnd hX π P.toBase
    change QuasiCompact (ChartFibrePower.succObj hπ.1 P).hom
    rw [← Over.w p]
    exact inferInstanceAs (QuasiCompact (p.left ≫ P.obj.hom))

namespace ChowData

variable {S : Scheme.{u}} {X : AlgebraicSpace S} (D : ChowData X)

/-- Over a locally Noetherian base, finite type of the affine chart and its
fibre power ensure finite residue field extensions at the generic points of
the proper projection `D.q₂`. -/
theorem finite_residueFieldMap_q₂ [IsLocallyNoetherian S] [IsAffine S]
    [IsAffine D.W.left] [LocallyOfFiniteType D.W.hom] [QuasiCompact D.P.obj.hom]
    (h₀ : Etale (D.P.pr 0).left) :
    ∀ x ∈ genericPoints D.Q.left, (D.q₂.left.residueFieldMap x).hom.Finite := by
  let a : D.Gbar ⟶ D.W := D.gbar ≫ D.P.pr 0
  let t := spacePullbackFst D.π D.π
  let s := spacePullbackSnd D.π D.π
  let E := Limits.pullback t a
  let v : E ⟶ spacePullback D.π D.π := pullback.fst t a
  let e : E ⟶ D.Gbar := pullback.snd t a
  let w : E ⟶ D.W := v ≫ s
  have hPB : IsPullback ((schemeYoneda S).map w) ((schemeYoneda S).map e)
      D.π ((schemeYoneda S).map D.εU ≫ D.φ) := by
    rw [D.εU_φ]
    change IsPullback ((schemeYoneda S).map (v ≫ s)) _ D.π
      ((schemeYoneda S).map a ≫ D.π)
    rw [Functor.map_comp]
    exact ((IsPullback.of_hasPullback t a).map (schemeYoneda S)).paste_horiz
      (spacePullback_isPullback D.π D.π).flip
  have h : (schemeYoneda S).map (e ≫ D.εU) ≫ D.φ =
      (schemeYoneda S).map w ≫ D.π := by
    rw [Functor.map_comp_assoc]
    exact hPB.w.symm
  let r : E ⟶ D.Q := spacePullbackLift (e ≫ D.εU) w h
  have hr₁ : r ≫ D.q₁ = e ≫ D.εU := spacePullbackLift_fst _ _ _
  have hr₂ : r ≫ D.q₂ = w := spacePullbackLift_snd _ _ _
  have hrsq : IsPullback r.left e.left D.q₁.left D.εU.left := by
    have hcomp : (schemeYoneda S).map r ≫ (schemeYoneda S).map D.q₁ =
        (schemeYoneda S).map e ≫ (schemeYoneda S).map D.εU := by
      rw [← Functor.map_comp, ← Functor.map_comp, hr₁]
    have hwhole : IsPullback ((schemeYoneda S).map r ≫ (schemeYoneda S).map D.q₂)
        ((schemeYoneda S).map e) D.π ((schemeYoneda S).map D.εU ≫ D.φ) := by
      rw [← Functor.map_comp, hr₂]
      exact hPB
    have hrmap : IsPullback ((schemeYoneda S).map r) ((schemeYoneda S).map e)
        ((schemeYoneda S).map D.q₁) ((schemeYoneda S).map D.εU) :=
      hwhole.of_right hcomp (spacePullback_isPullback D.φ D.π).flip
    exact (IsPullback.of_map_of_faithful (F := schemeYoneda S) hrmap).map (Over.forget S)
  have hrange : DenseRange r.left := by
    have hd : Dense (D.q₁.left ⁻¹' Set.range D.εU.left) :=
      (D.dense_εU_image.mono (Set.image_subset_range _ _)).preimage D.q₁.left.isOpenMap
    apply hd.mono
    rintro y ⟨z, hz⟩
    obtain ⟨x, hx, -⟩ := Scheme.exists_preimage_of_isPullback hrsq y z hz.symm
    exact ⟨x, hx⟩
  have : _root_.AlgebraicGeometry.IsClosedImmersion D.gbar.left :=
    inferInstanceAs (_root_.AlgebraicGeometry.IsClosedImmersion
      (reducedOverι D.P.obj (Closeds.closure D.G)).left)
  have hv : IsPullback v.left e.left t.left a.left :=
    (IsPullback.of_hasPullback t a).map (Over.forget S)
  have : LocallyQuasiFinite (D.P.pr 0).left :=
    Langlands.AlgebraicGeometry.locallyQuasiFinite_of_etale _
  have : LocallyQuasiFinite a.left :=
    inferInstanceAs (LocallyQuasiFinite (D.gbar.left ≫ (D.P.pr 0).left))
  have : LocallyQuasiFinite v.left :=
    MorphismProperty.of_isPullback (P := @LocallyQuasiFinite) hv.flip inferInstance
  have : Etale s.left := etale_spacePullbackSnd D.π D.π D.etale
  have : LocallyQuasiFinite s.left := Langlands.AlgebraicGeometry.locallyQuasiFinite_of_etale _
  have : LocallyQuasiFinite w.left := inferInstanceAs (LocallyQuasiFinite (v.left ≫ s.left))
  have : LocallyOfFiniteType a.left :=
    inferInstanceAs (LocallyOfFiniteType (D.gbar.left ≫ (D.P.pr 0).left))
  have : LocallyOfFiniteType v.left :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hv.flip inferInstance
  have : LocallyOfFiniteType w.left := inferInstanceAs (LocallyOfFiniteType (v.left ≫ s.left))
  have : QuasiCompact D.Gbar.hom := by rw [← Over.w D.gbar]; infer_instance
  have : QuasiCompact (a.left ≫ D.W.hom) := by rw [Over.w a]; infer_instance
  have : QuasiCompact a.left := QuasiCompact.of_comp a.left D.W.hom
  have : QuasiCompact v.left :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hv.flip inferInstance
  have : QuasiCompact s.left := quasiCompact_spacePullbackSnd D.separated D.π D.π
  have : QuasiCompact w.left := inferInstanceAs (QuasiCompact (v.left ≫ s.left))
  have : CompactSpace D.W.left := QuasiCompact.compactSpace_of_compactSpace D.W.hom
  have : CompactSpace E.left := QuasiCompact.compactSpace_of_compactSpace w.left
  have : IsLocallyNoetherian D.W.left := LocallyOfFiniteType.isLocallyNoetherian D.W.hom
  have : IsLocallyNoetherian E.left := LocallyOfFiniteType.isLocallyNoetherian w.left
  have : IsNoetherian E.left := {}
  intro x hx
  obtain ⟨z, rfl⟩ := exists_preimage_of_generic_of_denseRange r.left hrange hx
  have hfin : ((r.left ≫ D.q₂.left).residueFieldMap z).hom.Finite := by
    rw [← Over.comp_left, hr₂]
    exact FiberGeneralization.finite_residueFieldMap_of_quasiFiniteAt _ (w.left.quasiFiniteAt z)
  rw [Scheme.residueFieldMap_comp] at hfin
  change ((r.left.residueFieldMap z).hom.comp
    (D.q₂.left.residueFieldMap (r.left z)).hom).Finite at hfin
  exact finite_left_of_comp_finite _ _ hfin

end ChowData

end Langlands.AlgebraicGeometry.AlgebraicSpace.ProperSchemeCover
