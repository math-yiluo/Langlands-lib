import Langlands.Endoscopy.Weighted.FacetKP
import Langlands.Geometry.Building.CrossTorusFunctions
import Langlands.Geometry.Building.KPParahoricFixerComparison
import Langlands.Geometry.Building.SpecialPointGlobalFixedLocus
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.Rational.ReflectionNegation
import Langlands.GroupScheme.Rational.RootRankOneFactorizationStatement

/-! # Opposite root factors at a point of a prescribed apartment -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.Geometry.Building
open scoped ValuativeRel CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 160000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

section Valuation

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {Bd : KPBuildingDatum G}

/-- If the middle root point misses the point parahoric then its right opposite
factor belongs to that parahoric. Apply V 5 to the inverse triple. -/
theorem rightFactor_mem_parahoricAt (x : Bd.base.Apartment)
    {β : characterLattice Bd.base.S} (hβ : β ∈ relativeRoots Bd.base.i)
    {u l r : rationalPoints G} (hu : u ∈ rootGroupPoints Bd.base.i β)
    (hl : l ∈ rootGroupPoints Bd.base.i (-β)) (hr : r ∈ rootGroupPoints Bd.base.i (-β))
    (hm : l * u * r ∈ normalizerPoints Bd.base.i) (hout : u ∉ Bd.base.parahoricAt x) :
    r ∈ Bd.base.parahoricAt x := by
  have hzero {a : characterLattice Bd.base.S} (ha : a ∈ relativeRoots Bd.base.i)
      {g : rationalPoints G} (hg : g ∈ rootGroupPoints Bd.base.i a)
      (h : ((0 : ℝ) : WithTop ℝ) ≤ x.val a g) : g ∈ Bd.base.parahoricAt x := by
    apply Bd.base.rootFixer_le_parahoric ⟨a, ha⟩ {x}
    rw [show Bd.base.rootFixer a {x} = Bd.base.filtration x a 0 from
      Bd.base.apartment.rootFixer_singleton a x]
    exact ⟨hg, h⟩
  have hi := (rootGroupPoints Bd.base.i β).inv_mem hu
  have hri := (rootGroupPoints Bd.base.i (-β)).inv_mem hr
  have hli := (rootGroupPoints Bd.base.i (-β)).inv_mem hl
  have hu1 : u ≠ 1 := fun he => hout (he ▸ one_mem _)
  have hmi : r⁻¹ * u⁻¹ * l⁻¹ ∈ normalizerPoints Bd.base.i := by
    simpa [mul_assoc] using (normalizerPoints Bd.base.i).inv_mem hm
  have hV := x.isValuation.opposite β hβ u⁻¹ hi (inv_ne_one.2 hu1) r⁻¹ hri l⁻¹ hli hmi
  have hnot : ¬ ((0 : ℝ) : WithTop ℝ) ≤ x.val β u⁻¹ := by
    intro h
    exact hout (by simpa using (Bd.base.parahoricAt x).inv_mem (hzero hβ hi h))
  have hb : x.val β u⁻¹ ≠ ⊤ := fun e => hnot (e ▸ le_top)
  have ha : x.val (-β) r⁻¹ ≠ ⊤ := by
    intro e
    rw [e, WithTop.top_add] at hV
    exact WithTop.top_ne_zero hV
  obtain ⟨a, ha'⟩ := WithTop.ne_top_iff_exists.1 ha
  obtain ⟨b, hb'⟩ := WithTop.ne_top_iff_exists.1 hb
  rw [← ha', ← hb', ← WithTop.coe_add] at hV
  have hab : a + b = 0 := by exact_mod_cast hV
  rw [← hb'] at hnot
  have hb0 : b < 0 := by exact_mod_cast (not_le.1 hnot)
  have hra : ((0 : ℝ) : WithTop ℝ) ≤ x.val (-β) r⁻¹ := by
    rw [← ha']
    exact_mod_cast (by linarith : (0 : ℝ) ≤ a)
  have hneg := RelativeRootReflectionData.neg_mem_relativeRoots Bd.base.i Bd.rootDatum hβ
  simpa using (Bd.base.parahoricAt x).inv_mem (hzero hneg hri hra)

end Valuation

namespace Chart

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {H : CommGroupScheme (Spec (CommRingCat.of F))} {a : H.toGrp ⟶ C.G}
  {Bd : KPBuildingDatum C.G} {v : ToralPoint D ℚ}

/-- Transfer the opposite factor criterion when the chart fixer is the bounded
stabilizer of a point in the apartment of the specified split torus. -/
theorem KPFixerAt.fixes_rightFactor {x : Bd.base.Apartment} {h : rationalPoints C.G}
    (hfix : C.KPFixerAt Bd v x h) (hP : Bd.base.SatisfiesApartmentAxioms)
    (e : H ≅ Bd.base.S)
    (he : CommGroupScheme.groupHom e.hom ≫ Bd.base.i ≫ (C.G.innerIso h).hom = a)
    (α : characterLattice H) (hα : α ∈ relativeRoots a) (z : rationalPoints C.G)
    (hz : z ∈ rootGroupPoints a α) (hout : ¬ C.Fixes v z)
    (p : rationalPoints C.G × rationalPoints C.G)
    (hp : RelativeRoot.IsOppositeFactorPair a α z p) : C.Fixes v p.2 := by
  let f := (C.G.innerIso h).symm
  let φ := rationalPoints.map f.hom
  have hs : a ≫ f.hom = CommGroupScheme.groupHom e.hom ≫ Bd.base.i := by
    rw [← he]
    simp [f]
  have hβ : characterLattice.congr e α ∈ relativeRoots Bd.base.i := by
    rw [← relativeRoots_image_of_transport e f hs]
    exact Set.mem_image_of_mem _ hα
  have hu := (rootGroupPoints_transport_iff e f hs α z).2 hz
  have hl := (rootGroupPoints_transport_iff e f hs (-α) p.1).2 hp.1
  have hr := (rootGroupPoints_transport_iff e f hs (-α) p.2).2 hp.2.1
  rw [map_neg] at hl hr
  have hm : φ p.1 * φ z * φ p.2 ∈ normalizerPoints Bd.base.i := by
    rw [← map_mul, ← map_mul]
    exact (mem_normalizerPoints_transport_iff e f hs _).2 hp.2.2
  have hback (g : rationalPoints C.G) (hg : φ g ∈ Bd.base.parahoricAt x) : C.Fixes v g := by
    apply (hfix g).2
    have hmem := Bd.base.parahoricAt_le_compactStabilizer hP.topologyCompatible x hg
    have hconj := Bd.base.toValuationBuildingData.conj_mem_compactStabilizer h hmem
    have hcancel : h * φ g * h⁻¹ = g := by
      change h * rationalPoints.map (C.G.innerIso h).inv g * h⁻¹ = g
      rw [rationalPoints_map_innerIso_inv]
      change h * (h⁻¹ * g * (h⁻¹)⁻¹) * h⁻¹ = g
      group
    rw [hcancel] at hconj
    exact hconj
  exact hback _ (rightFactor_mem_parahoricAt (Bd := Bd) x hβ hu hl hr hm
    (fun hmem => hout (hback z hmem)))

end Chart
end Langlands.Endoscopy.Weighted.Facet
