import Langlands.Endoscopy.Weighted.OriginIwasawaProof
import Langlands.Endoscopy.Weighted.LeadingPositionsReductionProof

/-! # Iwasawa factorization at a rational point of a normalized chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.Geometry.Building
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

private theorem split_parabolic {L : Type u} [Field L] {G : GroupScheme (Spec (CommRingCat.of L))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (ν : cocharacterLattice p.torus)
    (hν : IsGenericCocharacter p.inclusion ν) {b : rationalPoints G}
    (hb : b ∈ standardParabolicPoints p.inclusion ν ∅) :
    ∃ (t : rationalPoints p.torus.toGrp) (u : rationalPoints G),
      u ∈ (Dynamic.unipotent (CommGroupScheme.groupHom ν ≫ p.inclusion)).carrier (Over.mk (𝟙 _)) ∧
      b = rationalPoints.map p.inclusion t * u := by
  have hi := p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus
  have hG := p.isConnectedReductive
  rw [standardParabolicPoints, (standardParabolicEndpoints L G hG p.torus p.inclusion hi ν hν).1] at hb
  obtain ⟨z, hl⟩ := Dynamic.exists_hasLimit _ hb
  have hz : z ∈ (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ p.inclusion)).carrier _ :=
    hl.mem_centralizer _
  have hv : z⁻¹ * b ∈ (Dynamic.unipotent (CommGroupScheme.groupHom ν ≫ p.inclusion)).carrier _ := by
    have h := ((Dynamic.hasLimit_of_mem_centralizer _ hz).inv _).mul _ hl
    rwa [inv_mul_cancel] at h
  rw [genericCentralizer L G hG p.torus p.inclusion hi ν hν,
    maximalTorusCentralizer L G hG p.torus p.inclusion p.isMaximalTorus] at hz
  obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp hz
  refine ⟨t, _, hv, ?_⟩
  rw [show rationalPoints.map p.inclusion t = z from ht, mul_inv_cancel_left]

variable {D : BasedDatum.{i,x,y}} {R U : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {W : Words U} {N : ℕ}

local notation "K" => SeparableClosure F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G
local notation "pin" => C.p.toSplitPinning
attribute [local instance] affineBaseChange

open private Chart.SignedModel.integral_roots from Langlands.Endoscopy.Weighted.OriginIwasawaProof

private theorem Chart.iwasawa_words {w : Words R} (hw : C.FromWords w)
    (ν : cocharacterLattice (pin).torus) (hν : IsGenericCocharacter (pin).inclusion ν)
    (v : ToralPoint D ℚ) (g : GeometricLie.Points K C.G) :
    ∃ (t : Lie.AffinePoints (pin).torus.toGrp K) (u : rationalPoints (extG C.G)),
      u ∈ (Dynamic.unipotent (CommGroupScheme.groupHom ν ≫ (pin).inclusion)).carrier (Over.mk (𝟙 _)) ∧
      ∃ c ∈ C.splitStabilizer v, g = C.point t * C.atChart u * c := by
  obtain ⟨T⟩ := Chart.SignedModel.nonempty hw
  obtain ⟨g', rfl⟩ := C.atChart.surjective g
  obtain ⟨h, hh⟩ := C.exists_shift_point v
  obtain ⟨t₀, rfl⟩ := (AffineWeil.sectionsCoeffEquiv K _).surjective h
  let s := rationalPoints.map (pin).inclusion t₀
  obtain ⟨b, hb, c, hc, he⟩ :=
    (Chart.SignedModel.integral_roots T).parabolic_mul ν hν (g' * s⁻¹)
  have hs : s ∈ standardParabolicPoints (pin).inclusion ν ∅ := by
    apply centralizerPoints_le_standardParabolicPoints (pin).inclusion ν ∅
    dsimp only [s]
    rw [mem_centralizerPoints, rationalPoints.map_apply, ← innerIso_hom_comp,
      SplitExistence.innerIso_hom_eq_id_of_comm, Category.id_comp]
  obtain ⟨t, u, hu, htu⟩ := split_parabolic (pin) ν hν (Subgroup.mul_mem _ hb hs)
  refine ⟨AffineWeil.sectionsCoeffEquiv K _ t, u, hu, C.atChart (s⁻¹ * c * s), ?_, ?_⟩
  · rw [map_mul, map_mul, map_inv, show C.atChart s = _ from C.atChart_torus t₀]
    exact C.conj_mem_splitStabilizer hh hc
  · have hg : g' = b * s * (s⁻¹ * c * s) := by
      rw [← inv_mul_cancel_right g' s, he]
      group
    rw [hg, htu, map_mul, map_mul, C.atChart_torus]

/-- A normalized chart admits the torus, positive unipotent and split stabilizer
factorization for any generic cocharacter and rational apartment point. -/
theorem Chart.normalized_iwasawa (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hC : C.NormalizedBy W)
    (ν : cocharacterLattice (pin).torus) (hν : IsGenericCocharacter (pin).inclusion ν)
    (v : ToralPoint D ℚ) (g : GeometricLie.Points K C.G) :
    ∃ (t : Lie.AffinePoints (pin).torus.toGrp K) (u : rationalPoints (extG C.G)),
      u ∈ (Dynamic.unipotent (CommGroupScheme.groupHom ν ≫ (pin).inclusion)).carrier (Over.mk (𝟙 _)) ∧
      ∃ c ∈ C.splitStabilizer v, g = C.point t * C.atChart u * c := by
  have hW := LeadingPositions.weylUnit C hp hr
  have hWK := isUnit_natCast_separableClosure A hW
  obtain ⟨m⟩ := PinnedOrbit.rootMaps hWK (c := fun _ => (1 : ℤ)) (fun _ => by simp)
  obtain ⟨w, b, hb, c, hv, ψ, hψ⟩ := C.exists_scaled_words m (C.reflectionScaling_of_normalizedBy hC hW m)
  let e := C.scaledExpansion m w b hb c hv
  have hsb := C.scaledExpansion_splitBound (hb := hb) (hv := hv) ψ hψ
  obtain ⟨t, u, hu, a, ha, he⟩ := e.chart.iwasawa_words e.fromWords ν hν (v + ψ) g
  refine ⟨t, u, hu, a, ?_, he⟩
  intro d X
  rw [← hsb, ← hsb]
  exact ha d X

end Langlands.Endoscopy.Weighted.Facet
