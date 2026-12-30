import Langlands.Endoscopy.Rigid.Global.ReferencePairing

/-! # The global rigid cocycle on the covering torus of a rational element -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.CoverDiagram

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois TwistedConjugacy
open GroupScheme.AlgebraicFundamentalGroup GroupScheme.GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000

variable {F : Type u} [Field F] [NumberField F] {ιF : PlaceEmbeddings F (AlgebraicClosure F)}
  {G H : GroupScheme (Spec (CommRingCat.of F))} (B : CoverDiagram G)
  {ψ : LocalGroupIso G H (pointTest F (AlgebraicClosure F))}
  {hH : IsConnectedReductive H} {hψ : IsGeometricInner ψ}
  {E : PExtension ιF} {W : LocalExtensions F} (c : B.Family hH hψ E W)
  (δ : RationalPoint (AlgebraicClosure F) G) (δ' : RationalPoint (AlgebraicClosure F) H)

local notation "K" => AlgebraicClosure F
local notation "A" => CommAlgCat.of F (AlgebraicClosure F)
local notation "π₀" => B.sc.affinePointsTarget B.toGroup A

omit [NumberField F] in
/-- A geometric conjugator can be chosen in the simply connected cover
without changing the resulting point on the inner form. -/
theorem exists_sc_conjugator
    (hc : ∃ u : G.affinePoints A, isoPoints ψ (u * δ.val * u⁻¹) = δ'.val) :
    ∃ g : B.sc.affinePoints A, isoPoints ψ (π₀ g * δ.val * (π₀ g)⁻¹) = δ'.val := by
  obtain ⟨u, hu⟩ := hc
  obtain ⟨g, hg⟩ := B.scProjection_surjective K (G.affinePointsTarget B.p A u)
  have he : G.affinePointsTarget B.p A (π₀ g) = G.affinePointsTarget B.p A u := by
    rw [affinePointsTarget_apply, affinePointsTarget_apply, Category.assoc]
    exact hg
  have hz : G.affinePointsTarget B.p A (u⁻¹ * π₀ g) = 1 := by
    rw [map_mul, map_inv, he, inv_mul_cancel]
  have hcomm := (B.quotient.mem_center_iff_comp_eq_one (pointTest F K) _).mpr hz
    _ (𝟙 _) δ.val
  rw [Category.id_comp] at hcomm
  refine ⟨g, Eq.trans (congrArg (isoPoints ψ) ?_) hu⟩
  calc
    _ = u * ((u⁻¹ * π₀ g) * δ.val) * (π₀ g)⁻¹ := by group
    _ = _ := by rw [hcomm.eq]; group

variable {B δ δ'} {g : B.sc.affinePoints (CommAlgCat.of F (AlgebraicClosure F))}
  (hg : isoPoints ψ (B.sc.affinePointsTarget B.toGroup (CommAlgCat.of F (AlgebraicClosure F)) g *
    δ.val * (B.sc.affinePointsTarget B.toGroup (CommAlgCat.of F (AlgebraicClosure F)) g)⁻¹) = δ'.val)

include hg in
theorem conjugate_mem_centralizer (w : E.carrier) :
    π₀ (g⁻¹ * c.lift.val.val.val w * E.proj w • g) ∈ pointCentralizer δ.val := by
  let u := π₀ g
  let z := π₀ (c.lift.val.val.val w)
  let σ := E.proj w
  have hd : TwistDiscrepancy ψ σ z :=
    (hψ.representative B.quotient hH B.toGroup).discrepancy _ _ (c.lift.property w)
  have he := hd.smul_apply (u * δ.val * u⁻¹)
  rw [show isoPoints ψ (u * δ.val * u⁻¹) = δ'.val from hg, δ'.property,
    smul_mul', smul_mul', δ.property, smul_inv'] at he
  have hc := (isoPoints ψ).injective (he.symm.trans hg.symm)
  rw [map_mul, map_mul, map_inv, affinePointsTarget_smul, pointCentralizer,
    Subgroup.mem_centralizer_iff]
  rintro _ rfl
  change δ.val * (u⁻¹ * z * σ • u) = u⁻¹ * z * σ • u * δ.val
  calc
    _ = u⁻¹ * (u * δ.val * u⁻¹) * z * σ • u := by group
    _ = _ := by rw [← hc]; group

variable (s : Choice F G)
  (hs : pointCentralizer δ.val ≤ pointSubgroup (AlgebraicClosure F) s.inclusion)

include hg hs in
/-- The rational conjugacy and centralizer containment give the range condition
for the actual scheme preimage of the maximal torus. -/
theorem existsUnique_torus_cocycle :
    ∃! x : RigidCocycle E _ (pointSubgroup K (B.scTorusPair s).z),
      IsConjugateLift (B.withCover s).scInclusion c.lift.val g x := by
  have hsc := (B.scPair_valid K).reductive
  have : IsAffineHom (B.withCover s).cover.X.hom := hsc.isAffineHom
  have : Smooth (B.withCover s).cover.X.hom := hsc.smooth
  have : Mono (B.withCover s).scInclusion.hom.hom.left :=
    (B.withCover s).scInclusion_isMaximalTorus.2.1.mono
  have : Mono (B.withCover s).scInclusion.hom.hom := Over.mono_of_mono_left _
  refine existsUnique_conjugateLift (B.withCover s).scInclusion c.lift.val g
    (fun _ _ h => (cancel_mono (B.withCover s).scInclusion.hom.hom).mp h)
    (B.scTorus_comp s) (B.scPair_valid K).central ?_
  intro w
  obtain ⟨t, ht⟩ := hs (conjugate_mem_centralizer c hg w)
  let P := subgroupIntersection_isPullback B.toGroup s.inclusion
  exact ⟨P.lift _ t ht.symm, P.lift_fst _ _ ht.symm⟩

/-- The global conjugator and rigid cocycle used simultaneously at all places. -/
structure ReferenceLift (c : B.Family hH hψ E W) (s : Choice F G)
    (δ : RationalPoint K G) (δ' : RationalPoint K H) where
  conj : B.sc.affinePoints A
  conj_eq : isoPoints ψ (π₀ conj * δ.val * (π₀ conj)⁻¹) = δ'.val
  cocycle : RigidCocycle E _ (pointSubgroup K (B.scTorusPair s).z)
  lift : IsConjugateLift (B.withCover s).scInclusion c.lift.val conj cocycle

include hs in
theorem referenceLift_nonempty
    (hc : ∃ u : G.affinePoints A, isoPoints ψ (u * δ.val * u⁻¹) = δ'.val) :
    Nonempty (ReferenceLift c s δ δ') := by
  obtain ⟨g, hg⟩ := B.exists_sc_conjugator δ δ' hc
  obtain ⟨x, hx⟩ := (existsUnique_torus_cocycle c hg s hs).exists
  exact ⟨g, hg, x, hx⟩

end Langlands.Endoscopy.Rigid.Global.CoverDiagram
