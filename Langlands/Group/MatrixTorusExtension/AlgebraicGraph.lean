import Langlands.Group.MatrixTorusExtension.RationalGeneration
import Langlands.GroupScheme.Rational.ClassFunctionsTorusDensity
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.KernelTriviality
import Langlands.GroupScheme.Unipotent.GeometricPointsProof
import Langlands.GroupScheme.HomImageEmbedding
import Langlands.GroupScheme.Reductive.DirectProductProof
import Langlands.GroupScheme.InnerAutomorphism

/-! # Algebraicity from the restriction to a maximal torus -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

namespace Langlands.Group.MatrixTorusExtension

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
variable {H G L : GroupScheme (Spec (CommRingCat.of k))}

/-- In characteristic zero, pointwise bijectivity detects an isomorphism here. -/
theorem isIso_of_bijective_points [Smooth H.X.hom] [IsAffineHom H.X.hom]
    [ConnectedSpace H.X.left] [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (p : H ⟶ G) (hp : Function.Bijective (rationalPoints.map p)) : IsIso p := by
  have : IsClosedImmersion (kernelι p).hom.hom.left := inferInstance
  have : IsAffineHom (kernel p).X.hom := by rw [← Over.w (kernelι p).hom.hom]; infer_instance
  have : LocallyOfFiniteType (kernel p).X.hom := by
    rw [← Over.w (kernelι p).hom.hom]
    infer_instance
  have := AffineCartierSmoothProof.isReduced (kernel p)
  have : IsIso η[(kernel p).X].left := by
    apply isIso_of_forall_rationalPoint_factors (kernel p) _ _ (kernelUnit_isClosedSubgroup _)
    intro g
    have hg : g = 1 := by
      apply (kernelPointsEquiv p _).injective
      apply Subtype.ext
      apply hp.1
      exact ((kernelPointsEquiv p _ g).property).trans ((kernelPointsEquiv p _ 1).property).symm
    exact ⟨𝟙 _, by rw [Category.id_comp,hg]; rfl⟩
  have : IsIso (kernel p).X.hom := isIso_of_hom_comp_eq_id η[(kernel p).X].left η[(kernel p).X].w
  have := mono_of_kernel_hom_isIso p
  have := AffineCartierSmoothProof.isReduced G
  have : IsIso p.hom.hom.left := by
    apply isIso_of_forall_rationalPoint_factors G _ _ (HomImage.isClosedSubgroup_of_mono p)
    intro g
    obtain ⟨x,hx⟩ := hp.2 g
    exact ⟨x.left, congrArg Over.Hom.left hx⟩
  have : IsIso ((Over.forget _).map p.hom.hom) := ‹IsIso p.hom.hom.left›
  have : IsIso p.hom.hom := isIso_of_reflects_iso _ (Over.forget _)
  have : IsIso ((Mon.forget _).map p.hom) := ‹IsIso p.hom.hom›
  have : IsIso p.hom := isIso_of_reflects_iso _ (Mon.forget _)
  have : IsIso ((Grp.forget₂Mon _).map p) := ‹IsIso p.hom›
  exact isIso_of_reflects_iso p (Grp.forget₂Mon _)

variable {T : CommGroupScheme (Spec (CommRingCat.of k))}

omit [CharZero k] in
private theorem surj_of_conjugates (hG : IsConnectedReductive G)
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) (hT : IsSplitTorus T.toGrp)
    (p : H ⟶ G) (hc : ∀ (x : rationalPoints G) (t : rationalPoints T.toGrp),
      x * rationalPoints.map i t * x⁻¹ ∈ (rationalPoints.map p).range) :
    Function.Surjective (rationalPoints.map p) := by
  have := hG.smooth
  have := hG.connectedSpace
  have := hG.isAffineHom
  have hprod := smoothConnectedAffineGeometry.2 k G T.toGrp hG.smooth hG.isAffineHom
    hG.connectedSpace hT.smooth hT.isAffineHom hT.isConnectedReductive.connectedSpace
  have := hprod.1
  have := hprod.2.1
  intro g
  obtain ⟨a,b,h⟩ := two_factors (G := G) (TorusConjugation.conjugation i)
    ⟨TorusConjugation.denseRange_conjugation i hG hi hT⟩ g
  rw [h,TorusConjugation.comp_conjugation,TorusConjugation.comp_conjugation]
  exact (rationalPoints.map p).range.mul_mem (hc _ _) (hc _ _)

omit [IsAlgClosed k] [CharZero k] in
private theorem map_composite (a : H ⟶ G) (b : G ⟶ L) (x : rationalPoints H) :
    rationalPoints.map (a ≫ b) x = rationalPoints.map b (rationalPoints.map a x) :=
  (Category.assoc x a.hom.hom b.hom.hom).symm

omit [IsAlgClosed k] [CharZero k] in
private theorem map_inner (x y : rationalPoints G) :
    rationalPoints.map (G.innerIso x).hom y = x * y * x⁻¹ := by
  change y ≫ (G.innerIso x).hom.hom.hom = _
  rw [G.comp_innerIso_hom,G.constantPoint_self]

/-- A homomorphism on rational points of connected reductive groups which is
algebraic on a split maximal torus is algebraic on the entire group. -/
theorem algebraic_of_torus (hG : IsConnectedReductive G) (hL : IsConnectedReductive L)
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) (hT : IsSplitTorus T.toGrp)
    (b : T.toGrp ⟶ L) (m : rationalPoints G →* rationalPoints L)
    (hm : ∀ t, m (rationalPoints.map i t) = rationalPoints.map b t) :
    ∃ a : G ⟶ L, ∀ x, rationalPoints.map a x = m x := by
  have hprod := DirectProduct.isConnectedReductive_tensor hG hL
  have := hprod.smooth
  have := hprod.isAffineHom
  have := hG.smooth
  have := hG.isAffineHom
  have := hT.smooth
  have := hT.isAffineHom
  have := hT.isConnectedReductive.connectedSpace
  let S := MonoidHom.eqLocus (rationalPoints.map (snd G L)) (m.comp (rationalPoints.map (fst G L)))
  obtain ⟨H,j,hs,ha,hc,hj,hS,hall⟩ := connected_part (G := G ⊗ L) S
  let p := j ≫ fst G L
  let r := j ≫ snd G L
  have hgraph (x : rationalPoints H) : rationalPoints.map r x = m (rationalPoints.map p x) := by
    rw [map_composite j (snd G L), map_composite j (fst G L)]
    exact hS ⟨x,rfl⟩
  have hinj : Function.Injective (rationalPoints.map p) := by
    have : IsClosedImmersion j.hom.hom.left := hj
    have : Mono j.hom.hom := Over.mono_of_mono_left _
    intro x y h
    have h' : rationalPoints.map r x = rationalPoints.map r y := by rw [hgraph,hgraph,h]
    apply (cancel_mono j.hom.hom).mp
    apply (productPointsEquiv G L _).injective
    apply Prod.ext
    · rwa [map_composite j (fst G L),map_composite j (fst G L)] at h
    · rwa [map_composite j (snd G L),map_composite j (snd G L)] at h'
  have hsurj : Function.Surjective (rationalPoints.map p) := by
    apply surj_of_conjugates hG i hi hT
    intro x t
    let q := lift (i ≫ (G.innerIso x).hom) (b ≫ (L.innerIso (m x)).hom)
    have hfst (v : rationalPoints T.toGrp) :
        rationalPoints.map (fst G L) (rationalPoints.map q v) = x * rationalPoints.map i v * x⁻¹ := by
      rw [← map_composite, show q ≫ fst G L = _ from lift_fst _ _,map_composite,map_inner]
    have hq : (rationalPoints.map q).range ≤ S := by
      rintro _ ⟨v,rfl⟩
      change rationalPoints.map (snd G L) (rationalPoints.map q v) =
        m (rationalPoints.map (fst G L) (rationalPoints.map q v))
      rw [hfst,← map_composite,show q ≫ snd G L = _ from lift_snd _ _,map_composite,map_inner,
        map_mul,map_mul,map_inv,hm]
    obtain ⟨z,hz⟩ := hall _ q hq (show rationalPoints.map q t ∈ (rationalPoints.map q).range from ⟨_,rfl⟩)
    exact ⟨z,by rw [map_composite j (fst G L),hz,hfst]⟩
  have := isIso_of_bijective_points p ⟨hinj,hsurj⟩
  refine ⟨inv p ≫ r,fun x => ?_⟩
  rw [map_composite,hgraph,← map_composite,IsIso.inv_hom_id]
  exact congrArg m (Category.comp_id x)

end Langlands.Group.MatrixTorusExtension
