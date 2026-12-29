import Langlands.Stabilization.Geometric.RegularLocalOrbits
import Langlands.AlgebraicGeometry.PointTopology.SubmersiveOpenMap
import Langlands.TraceFormula.TwistedOrbitClosedEmbedding

/-! # Regular orbits over complete normed fields -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Langlands.GroupScheme Langlands.Global Langlands.TraceFormula
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Endoscopy.Weighted.TorusFixedOrbit
open Langlands.Endoscopy.SimultaneousTransfer
open scoped CategoryTheory.MonObj Classical

universe u
namespace Langlands.Stabilization.Geometric

namespace CompleteOrbit
variable {k : Type u} [NontriviallyNormedField k] [CompleteSpace k] [CharZero k]

/-- A neighborhood of a smooth image point, relative to the kernel equations. -/
theorem image_neighborhood {A C : Type u} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] [CommRing C] [Algebra k C] [Algebra.FiniteType k C]
    (φ : C →ₐ[k] A) :
    ∃ f : A, f ≠ 0 ∧ ∃ U : Set (AlgPoint k C k), IsOpen U ∧
      (∀ p : AlgPoint k A k, p f ≠ 0 → AlgPoint.precomp φ p ∈ U) ∧
      ∀ q ∈ U, (∀ u, φ u = 0 → q u = 0) → q ∈ Set.range (AlgPoint.precomp φ) := by
  let B := φ.range
  have sur := φ.rangeRestrict_surjective
  have : Algebra.FiniteType k B := Algebra.FiniteType.of_surjective φ.rangeRestrict sur
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have : FaithfulSMul B A := by
    rw [faithfulSMul_iff_algebraMap_injective]
    exact Subtype.val_injective
  obtain ⟨f,hf,hs⟩ := exists_smooth_away_of_charZero (K := k) (A := A) (B := B)
  let L := Localization.Away f
  let a := Algebra.algHom k A L
  let ψ : B →ₐ[k] L := a.comp B.val
  have hψ : (ψ : B →+* L).Smooth := by
    convert (@RingHom.smooth_algebraMap B L _ _ OreLocalization.instAlgebra).mpr hs using 1
    ext b
    change algebraMap A L (b : A) = _
    rw [@IsScalarTower.algebraMap_apply B A L _ _ _ _ OreLocalization.instAlgebra]
    rfl
  obtain ⟨U,hU,hu⟩ := (AlgPoint.isEmbedding_precomp_of_surjective (S := k) φ.rangeRestrict
    sur).isInducing.isOpen_iff.mp (SubmersiveOpen.isOpenMap_precomp_of_smooth ψ hψ).isOpen_range
  refine ⟨f,hf,U,hU,?_,?_⟩
  · intro p hp
    have hm : p ∈ Set.range (AlgPoint.precomp (S := k) a) := by
      unfold a
      rw [AlgPoint.range_precomp_localization (Submonoid.powers f)]
      exact (AlgPoint.unit_powers_iff f p).mpr (isUnit_iff_ne_zero.mpr hp)
    obtain ⟨r,rfl⟩ := hm
    change AlgPoint.precomp ψ r ∈ AlgPoint.precomp φ.rangeRestrict ⁻¹' U
    rw [hu]
    exact ⟨r,rfl⟩
  · intro q hq hk
    have he : RingHom.ker φ.rangeRestrict.toRingHom ≤ RingHom.ker q.toAlgHom.toRingHom := by
      intro u h
      exact hk u (by simpa using congrArg Subtype.val (show φ.rangeRestrict u = 0 from h))
    let r : AlgPoint k B k := AlgPoint.ofAlgHom (φ.rangeRestrict.liftOfSurjective sur q.toAlgHom he)
    have hr : AlgPoint.precomp φ.rangeRestrict r = q := by
      ext u
      exact AlgHom.liftOfSurjective_apply φ.rangeRestrict sur q.toAlgHom he u
    have hm : r ∈ Set.range (AlgPoint.precomp (S := k) ψ) := by
      rw [← hu,Set.mem_preimage,hr]
      exact hq
    obtain ⟨p,hp⟩ := hm
    refine ⟨AlgPoint.precomp a p,?_⟩
    rw [← hr,← hp]
    rfl

variable {G : GroupScheme (Spec (CommRingCat.of k))} {X : Over (Spec (CommRingCat.of k))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine X.left] [LocallyOfFiniteType X.hom]
    (hG : IsConnectedReductive G) (a : SchemeAction G X)

include hG in
theorem neighborhood (y : RationalPoint k X) :
    ∃ U : Set (RationalPoint k X), @IsOpen _ (rationalPointTopology k X) U ∧ y ∈ U ∧
      ∀ z ∈ U, z ∈ geometricOrbit a y → ∃ g : rationalPoints G, a.act g y = z := by
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : IsIntegral G.X.left := CharacterLatticeProof.isIntegral_of_smooth k G.X.hom
  let : IsDomain (AffineCoordinateRing k G.X) := inferInstanceAs (IsDomain Γ(G.X.left, ⊤))
  have : Algebra.FiniteType k (AffineCoordinateRing k G.X) :=
    (affineCoordinate_finiteType_iff k G.X).mpr inferInstance
  have : Algebra.FiniteType k (AffineCoordinateRing k X) :=
    (affineCoordinate_finiteType_iff k X).mpr inferInstance
  let φ := affineCoordinatePullback k (orbitMap a y)
  obtain ⟨f,hf,U,hU,hp,hq⟩ := image_neighborhood φ
  obtain ⟨g,hg⟩ := exists_eval_ne_zero hG f hf
  let : TopologicalSpace (RationalPoint k X) := rationalPointTopology k X
  let e := affineRationalPointHomeomorph k X
  let d := (rationalPointEquiv k G.X).trans (affineSchemePointEquiv k G.X k)
  have he (b : rationalPoints G) : e (a.act b y) = AlgPoint.precomp φ (d b) := by
    rw [← rational_comp_orbitMap,affineRationalPointHomeomorph_apply]
    exact affineRationalPoint_natural k _ b
  refine ⟨(fun z => a.act g z) ⁻¹' (e ⁻¹' U),
    (hU.preimage e.continuous).preimage (continuous_act a g),?_,?_⟩
  · change e (a.act g y) ∈ U
    rw [he]
    exact hp (d g) hg
  intro z hz hm
  obtain ⟨p,heq⟩ := hq (e (a.act g z)) hz (by
    intro u hu
    rw [affineRationalPointHomeomorph_apply]
    exact eval_eq_zero_of_mem_geometricOrbit a (act_mem_geometricOrbit hm g) u hu)
  have he' : a.act (d.symm p) y = a.act g z := e.injective (by rw [he,d.apply_symm_apply,heq])
  refine ⟨g⁻¹ * d.symm p,?_⟩
  rw [SchemeAction.act_mul,he',← SchemeAction.act_mul,inv_mul_cancel,SchemeAction.act_one]

include hG in
theorem closed {T : CommGroupScheme (Spec (CommRingCat.of k))} {j : T.toGrp ⟶ G}
    (hj : IsMaximalTorus j) (x : RationalPoint k X)
    (hx : ∀ (Z : Over (Spec (CommRingCat.of k))) (t : Z ⟶ T.X),
      a.act (t ≫ j.hom.hom) (toUnit Z ≫ x) = toUnit Z ≫ x) :
    @IsClosed _ (rationalPointTopology k X) (Set.range fun g : rationalPoints G => a.act g x) := by
  let : TopologicalSpace (RationalPoint k X) := rationalPointTopology k X
  apply isClosed_of_closure_subset
  intro y hy
  have hm : y ∈ geometricOrbit a x := closure_minimal (by
    rintro _ ⟨g,rfl⟩
    exact act_mem_geometricOrbit (self_mem_geometricOrbit a x) g)
    (isClosed_geometricOrbit hG a hj x hx) hy
  obtain ⟨U,hU,hY,hu⟩ := neighborhood hG a y
  obtain ⟨z,hz,⟨b,hb⟩⟩ := mem_closure_iff.mp hy U hU hY
  obtain ⟨g,hg⟩ := hu z hz (by
    rw [geometricOrbit_eq_of_mem hm,← hb]
    exact act_mem_geometricOrbit (self_mem_geometricOrbit a x) b)
  refine ⟨g⁻¹ * b,?_⟩
  change a.act (g⁻¹ * b) x = y
  rw [SchemeAction.act_mul,show a.act b x = z from hb,← hg,← SchemeAction.act_mul,
    inv_mul_cancel,SchemeAction.act_one]

end CompleteOrbit

attribute [local instance] Component.pointTopology Ordinary.RationalTest.component_affine
  Ordinary.RationalTest.component_finiteType

theorem Component.StronglyRegular.closed_complete {k : Type u} [NontriviallyNormedField k]
    [CompleteSpace k] [CharZero k] {C : Component k} {x : C.points} (hx : C.StronglyRegular x) :
    IsClosed (TwistedOrbit (ContinuousMulEquiv.refl _) x) := by
  have h := CompleteOrbit.closed C.reductive (conjugationSchemeAction C.G) hx.maximal x hx.fixed
  have e (g : C.points) : (conjugationSchemeAction C.G).act g x =
      twistedConj (ContinuousMulEquiv.refl _) g⁻¹ x := by
    rw [conjugationSchemeAction_act]
    change _ = g⁻¹⁻¹ * x * g⁻¹
    rw [inv_inv]
  have hr : TwistedOrbit (ContinuousMulEquiv.refl _) x =
      Set.range (fun g : C.points => (conjugationSchemeAction C.G).act g x) := by
    ext z
    exact ⟨by rintro ⟨g,rfl⟩; exact ⟨g⁻¹,by simpa only [inv_inv] using e g⁻¹⟩,
      by rintro ⟨g,rfl⟩; exact ⟨g⁻¹,(e g).symm⟩⟩
  rwa [hr]

open Langlands.Global.AdelicGroupPoints OrbitalLift
attribute [local instance] Ordinary.RationalTest.component_group
  Ordinary.RationalTest.component_hausdorff Ordinary.RationalTest.component_locallyCompact
  component_secondCountable place_secondCountable place_locallyCompact

variable {F : Type u} [Field F] [NumberField F] (M : GlobalKGroup F)
    {v : Place F} {j : (M.localGroup v).Index} {x : ((M.localGroup v).component j).points}
    (hx : ((M.localGroup v).component j).StronglyRegular x)

include hx in
theorem regular_closed : IsClosed (TwistedOrbit (ContinuousMulEquiv.refl _) x) := by
  cases v with
  | inl w =>
    let : NontriviallyNormedField (AtPlace F (.inl w)) :=
      infiniteCompletionNontriviallyNormedField w
    have : CompleteSpace (AtPlace F (.inl w)) := inferInstanceAs (CompleteSpace w.Completion)
    exact hx.closed_complete
  | inr w =>
    let : ValuativeRel (AtPlace F (.inr w)) := (CompletionPadic.topologicalData w).valuativeRel
    have : IsNonarchimedeanLocalField (AtPlace F (.inr w)) :=
      (CompletionPadic.topologicalData w).localField
    exact hx.closed

def regularOrbitHomeomorph (hx : ((M.localGroup v).component j).StronglyRegular x) :
    OrbitSpace x ≃ₜ TwistedOrbit (ContinuousMulEquiv.refl _) x :=
  twistedOrbitHomeomorph (ContinuousMulEquiv.refl _) x (regular_closed M hx).isLocallyClosed

include hx in
theorem regular_closedEmbedding :
    Topology.IsClosedEmbedding (twistedOrbitFunction (MonoidHom.id _) x id) :=
  isClosedEmbedding_twistedOrbitFunction_id (MonoidHom.id _) continuous_id x (regular_closed M hx)

end Langlands.Stabilization.Geometric
