import Langlands.Endoscopy.SimultaneousTransfer.RationalConjugation
import Langlands.Endoscopy.SimultaneousTransfer.NormCoordinates
import Langlands.Endoscopy.SimultaneousTransfer.MatchingVolume
import Langlands.Endoscopy.SimultaneousTransfer.StableLocal

/-! # Rationality of a change of source coordinates on a neutral centralizer -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology GaloisPointComparison
open scoped PointInstances
open private RegularSlice.subgroup_equiv from Langlands.Endoscopy.SimultaneousTransfer.StableLocal
open private shift_diagram from Langlands.Endoscopy.SimultaneousTransfer.NormLift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
local notation "up" => baseChangeBasePoint (toAlgebraicClosure F)

section Separation
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
local notation "K" => AlgebraicClosure F
local notation "GK" => baseChanged F (AlgebraicClosure F) G
local notation "extendK" => rationalExtend F (AlgebraicClosure F) G

private theorem near_difference (x y : rationalPoints GK)
    {S : Set (rationalPoints GK)} (hs : S.Finite) :
    ∃ U V : Set (rationalPoints G), IsOpen U ∧ 1 ∈ U ∧ IsOpen V ∧ 1 ∈ V ∧
      ∀ a ∈ U, ∀ b ∈ V, x * up G a * x⁻¹ * (y * up G b * y⁻¹)⁻¹ ∈ S →
        x * up G a * x⁻¹ = y * up G b * y⁻¹ := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  have : NonarchimedeanRing F := by
    convert! ValuativeRel.nonarchimedeanRing F using 1
    exact Valuation.toTopologicalSpace_eq (ValuativeRel.valuation F)
  let := spectralNorm.normedField F K
  let := spectralNorm.normedAlgebra F K
  have : IsAffine (GK).X.left := by
    change IsAffine (CategoryTheory.Limits.pullback G.X.hom (baseMap F K)); infer_instance
  have : LocallyOfFiniteType (GK).X.hom := by
    change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F K))
    infer_instance
  let : TopologicalSpace (rationalPoints GK) := rationalPointTopology K (GK).X
  have := rationalPoint_isTopologicalGroup K GK
  have hT : T2Space (rationalPoints GK) := rationalPoint_t2Space K GK
  have h1 : T1Space (rationalPoints GK) := inferInstance
  have he := RegularSlice.closed_extend (J := G) (algebraMap_isometry F K).isClosedEmbedding
  let d := fun a : rationalPoints G × rationalPoints G =>
    x * extendK a.1 * x⁻¹ * (y * extendK a.2 * y⁻¹)⁻¹
  have hd : Continuous d :=
    ((continuous_const.mul (he.continuous.comp continuous_fst)).mul continuous_const).mul
      ((continuous_const.mul (he.continuous.comp continuous_snd)).mul continuous_const).inv
  have hv : (S \ {1})ᶜ ∈ 𝓝 (d (1, 1)) :=
    (hs.sdiff.isClosed.isOpen_compl).mem_nhds (by simp [d])
  obtain ⟨U, V, hu, h1, hv, h2, h⟩ := mem_nhds_prod_iff'.mp ((hd.tendsto (1, 1)) hv)
  refine ⟨U, V, hu, h1, hv, h2, ?_⟩
  intro a ha b hb hab
  apply mul_inv_eq_one.mp
  by_contra hne
  have hmem : d (a,b) ∈ (S \ {1})ᶜ := h (Set.mk_mem_prod ha hb)
  unfold d at hmem
  rw [rationalExtend_eq_baseChangeBasePoint, rationalExtend_eq_baseChangeBasePoint] at hmem
  exact hmem ⟨hab, hne⟩

end Separation

namespace NormData.MatchCoordinates
variable {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}
  {N : NormData α θ} {δ ε : rationalPoints H} {p q : Regular α}
  (D : N.MatchCoordinates δ p) (B : N.MatchCoordinates ε q)

/-- Conjugator from the first source coordinates to the second. -/
def sourceChange : rationalPoints (geometricGroup G) := B.x⁻¹ * D.x

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem shift [CharZero F] (hy : D.y = B.y) {u : rationalPoints G} {v : rationalPoints H}
    (hu : u ∈ (rationalTwist α).centralizer p.val) (hv : N.CentralizerPair δ p.val u v)
    (hr : u ∈ rationalConjDomain (D.sourceChange B)) : ∃ r, N.Related (v * ε) r := by
  obtain ⟨w, hw⟩ := hr
  obtain ⟨s, hs, ht, _⟩ := D.centralizer hu hv
  rw [hy] at ht
  have hw' : B.x * up G w * B.x⁻¹ = N.chart.sourceT s := by
    rw [hw, ← hs, sourceChange]
    group
  refine ⟨w * q.val, s * B.t, B.x, B.y, ?_, ?_⟩
  · rw [map_mul]
    exact shift_diagram _ _ _ _ _ _ B.source hw'
  · rw [map_mul, map_mul]
    exact shift_diagram _ _ _ _ _ _ B.target ht

end NormData.MatchCoordinates

namespace LocalMatching
variable {X : SourceSpace F} {Y : StableSpace F} {A : LocalMatching X Y}
  {δ ε : Regular Y.φ} {p q : Regular X.α}

theorem open_neutralMap (A : LocalMatching X Y) (hp : p.val ∈ A.N.locus Y.E δ) :
    ∃ f : A.NeutralMap δ p, IsOpenMap f.f := by
  obtain ⟨f, t, x, y, hx, hy, hxy, _, hf, hopen, U, ho, hu, hi, hmeas⟩ :=
    A.measures.transfer δ p hp
  refine ⟨⟨f, hf, ?_, LocalVolume.of_restrict hf ho hu hi hmeas⟩, hopen⟩
  intro h
  obtain ⟨s, hs, hr⟩ := hxy h
  exact ⟨t, x, y, hx, hy, s, hs, hr⟩

variable [CharZero F]

theorem NeutralMap.rational_sourceChange (f : A.NeutralMap δ p) (g : A.NeutralMap ε q)
    (hg : IsOpenMap g.f) (h : RegularSlice.Same δ ε)
    (D : A.N.MatchCoordinates (Y.E.project δ.val) p)
    (B : A.N.MatchCoordinates (Y.E.project ε.val) q) (hy : D.y = B.y) :
    ∀ a : neutralPoints (X.D.model p).i, a.val ∈ rationalConjDomain (D.sourceChange B) := by
  obtain ⟨U, V, hu, h1, hv, h2, hc⟩ := near_difference D.x B.x
    (A.N.chart.finite_fixedKernel X.D.finiteOrder)
  obtain ⟨e, he⟩ := RegularSlice.subgroup_equiv
    (h.neutral (Y.S.projection δ) (Y.S.projection ε) Y.S.action)
  have ht : Continuous (fun a => e (f.f a)) := e.continuous.comp f.continuous
  have ht1 : e (f.f 1) = 1 := by rw [map_one, map_one]
  let W := (Subtype.val : neutralPoints (X.D.model q).i → _) ⁻¹' V
  have hw : g.f '' W ∈ 𝓝 (e (f.f 1)) := by
    apply (hg W (hv.preimage continuous_subtype_val)).mem_nhds
    exact ⟨1, h2, (map_one g.f).trans ht1.symm⟩
  apply (X.D.model p).rationalConjDomain_of_near
  filter_upwards [(hu.preimage continuous_subtype_val).mem_nhds
    (show (1 : neutralPoints (X.D.model p).i) ∈ Subtype.val ⁻¹' U from h1),
    (ht.tendsto 1) hw] with a ha ht'
  obtain ⟨b, hb, heq⟩ := ht'
  have hpair := g.graph b
  rw [heq, he] at hpair
  have hd := D.difference B hy (X.D.le p a.property) (X.D.le q b.property) (f.graph a) hpair
  have he' := hc a.val ha b.val hb hd
  refine ⟨b.val, ?_⟩
  rw [NormData.MatchCoordinates.sourceChange]
  calc
    _ = B.x⁻¹ * (B.x * up X.G b.val * B.x⁻¹) * B.x := by group
    _ = _ := by rw [← he']; group

end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer
