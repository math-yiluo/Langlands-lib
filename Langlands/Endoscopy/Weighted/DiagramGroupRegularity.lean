import Langlands.Endoscopy.Weighted.DiagramTranslatedAction
import Langlands.Endoscopy.Weighted.DiagramPinnedNormalizerProof
import Langlands.Endoscopy.Weighted.DiagramRegularWeylProof
import Langlands.Endoscopy.Weighted.PrimeToFixedReduction
import Langlands.Endoscopy.Weighted.ShiftCentralizer
import Langlands.GroupScheme.Absolute.RationalSubgroupContainment

/-! # Strong regularity and the tangent space of a twisted centralizer -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GaloisPointComparison
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

namespace DiagramOriginalPinning
section Geometric

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (p : SplitPinning G) (σ : p.Iso p) (t : rationalPoints p.torus.toGrp)

/-- The torus translate fixes the regular cocharacter obtained by summing
the positive coroots. A commutative fixed group therefore lies in the torus. -/
theorem fixed_le_torus
    (f : G ≅ G) (hf : f.hom = σ.groupIso.hom ≫ (G.innerIso (rationalPoints.map p.inclusion t)).hom)
    (hc : ∀ g h : rationalPoints G, rationalPoints.map f.hom g = g →
      rationalPoints.map f.hom h = h → Commute g h) :
    endomorphismFixedSubgroup f.hom ≤ SubgroupFunctor.range p.inclusion := by
  have : Smooth G.X.hom := p.isConnectedReductive.smooth
  obtain ⟨ν, hreg, hfix, -⟩ := DiagramPinnedNormalizerProof.exists_regular_fixed_dominant p σ
  let χ := CommGroupScheme.groupHom ν ≫ p.inclusion
  have hχ : χ ≫ σ.groupIso.hom = χ := by
    unfold χ
    rw [Category.assoc, σ.square, ← Category.assoc]
    change CommGroupScheme.groupHom (ν ≫ σ.torusIso.hom) ≫ p.inclusion = _
    rw [hfix]
  have hpt (u : rationalPoints (Gm (Spec (CommRingCat.of k))).toGrp) :
      rationalPoints.map f.hom (rationalPoints.map χ u) = rationalPoints.map χ u := by
    have hσ : rationalPoints.map σ.groupIso.hom (rationalPoints.map χ u) =
        rationalPoints.map χ u := by rw [← rationalPoints.map_comp_apply, hχ]
    rw [hf, rationalPoints.map_comp_apply, hσ, rationalPoints_map_innerIso]
    change rationalPoints.map p.inclusion t * rationalPoints.map χ u *
      (rationalPoints.map p.inclusion t)⁻¹ = _
    rw [mul_inv_eq_iff_eq_mul]
    unfold χ
    rw [rationalPoints.map_comp_apply]
    exact (Commute.all _ _).map (rationalPoints.map p.inclusion)
  have hz : torusCentralizer (T := Gm (Spec (CommRingCat.of k))) χ =
      SubgroupFunctor.range p.inclusion := by
    rw [torusCentralizer_gm_eq_dynamicCentralizer]
    exact (genericCentralizer k G p.isConnectedReductive p.torus p.inclusion
      (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus) ν hreg).trans
      (maximalTorusCentralizer k G p.isConnectedReductive p.torus p.inclusion p.isMaximalTorus)
  obtain ⟨H, i, hi, -, hs, -⟩ := exists_smooth_fixed f
  have : IsReduced H.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ H.X.hom
  have : Smooth (Gm (Spec (CommRingCat.of k))).toGrp.X.hom := isSplitTorus_gm.smooth
  have : IsReduced (Gm (Spec (CommRingCat.of k))).toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _
      (Gm (Spec (CommRingCat.of k))).toGrp.X.hom
  rw [← hi.2]
  apply SubgroupFunctor.range_le_of_algClosed_points p.isMaximalTorus.2.1
  intro g hg
  rw [hi.2, mem_endomorphismFixedSubgroup] at hg
  rw [← hz]
  apply (mem_torusCentralizer_base_iff χ g).2
  exact DiagramRegularWeylProof.fixes_of_commute χ g fun u => hc _ _ hg (hpt u)

end Geometric

attribute [local instance] twistedLeviTopology
open DiagramOriginalDirection
attribute [local instance] affineEndo finiteEndo finiteAmbient
universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {iM : D.G ⟶ G} {T : TwistedLeviModel A U iM}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
variable (E : DiagramOriginalPinning T)

/-- Strong regularity in the ambient group on all geometric torus lifts of
the target. The centralizer consists of the points fixed by the translated action. -/
def AmbientRegular (gamma : D.H.affinePoints 𝔸) : Prop :=
  ∀ (ν : affinePoints D.T.toGrp 𝔸) (r : D.H.affinePoints 𝔸),
    gamma = MulAut.conj r (affinePointsTarget D.U.toGrp D.u 𝔸 (diagramExtensionPoints D.ξ ν)) →
    ∀ g h : rationalPoints (baseChanged F Ω G),
      rationalPoints.map (E.translate ν) g = g →
      rationalPoints.map (E.translate ν) h = h → Commute g h

variable {E} {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

theorem AmbientRegular.toral (h : E.AmbientRegular gamma) (L : E.Lift) :
    E.ToralRegular gamma := by
  intro ν r hr x hx
  let t := rationalPoints.map (CommGroupScheme.groupHom E.chart.hom)
    ((baseChangeCoeffEquiv F Ω D.T.toGrp).symm ν)
  let f := (𝔹).mapIso T.pinning.θ.asIso ≪≫
    ((𝔹).obj G).innerIso (rationalPoints.map E.pin.inclusion t)
  have he : f.hom = L.σ.groupIso.hom ≫
      (((𝔹).obj G).innerIso (rationalPoints.map E.pin.inclusion t)).hom := by
    rw [L.group]
    rfl
  have hle : endomorphismFixedSubgroup (E.translate ν) ≤ SubgroupFunctor.range E.pin.inclusion :=
    fixed_le_torus E.pin L.σ t f he (h ν r hr)
  have : IsClosedImmersion E.pin.inclusion.hom.hom.left := E.pin.isMaximalTorus.2.1
  have : Mono E.pin.inclusion.hom.hom := Over.mono_of_mono_left _
  have : IsAffineHom E.pin.torus.X.hom :=
    E.pin.isMaximalTorus.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  have hp : (SubgroupFunctor.range E.pin.inclusion).IsRepresentedBy E.pin.inclusion :=
    ⟨inferInstance, rfl⟩
  rw [← SubgroupFunctor.lie_eq_range _ Ω _ hp]
  apply SubgroupFunctor.lie_mono Ω hle
  rw [lie_endomorphismFixedSubgroup, LinearMap.mem_ker, LinearMap.sub_apply,
    Module.End.one_apply, hx, sub_self]

end DiagramOriginalPinning
end Langlands.Endoscopy.Weighted
