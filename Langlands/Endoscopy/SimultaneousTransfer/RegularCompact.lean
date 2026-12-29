import Langlands.Endoscopy.SimultaneousTransfer.TwistedCompact
import Langlands.Endoscopy.SimultaneousTransfer.StableCompact
import Langlands.Endoscopy.SimultaneousTransfer.CentralizerTorus
import Langlands.GroupScheme.Dynamic.UnipotentFixedConjugate
import Langlands.GroupScheme.HomConjugacy

/-! # Uniform compact bounds on regular twisted centralizer slices -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Matrix Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology GaloisPointComparison
open scoped PointInstances
open StableRepresentatives
open private RegularModel.geometric_power from Langlands.Endoscopy.SimultaneousTransfer.CentralizerTorus
open private RegularSlice.diagonal_embedding from Langlands.Endoscopy.SimultaneousTransfer.StableCompact

namespace RegularSlice
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {p : rationalPoints G}
local notation "K" => AlgebraicClosure F
local notation "GK" => baseChanged F (AlgebraicClosure F) G
local notation "up" => rationalExtend F (AlgebraicClosure F) G
local notation "BC" => GroupScheme.baseChange (baseMap F (AlgebraicClosure F))

/-- A geometric torus containing an element implementing an inner power
as well as the scalar extensions of all rational fixed points. -/
structure PowerTorus (a : G ≅ G) where
  T : CommGroupScheme (Spec (CommRingCat.of K))
  torus : IsTorus T.toGrp
  j : T.toGrp ⟶ GK
  k : ℕ
  positive : 0 < k
  s : rationalPoints GK
  power : ∀ x, up ((rationalPoints.map a.hom)^[k] x) = s * up x * s⁻¹
  inside : ∃ t, rationalPoints.map j t = s
  fixed : ∀ z, rationalPoints.map a.hom z = z → ∃ t, rationalPoints.map j t = up z

private theorem map_iterate (a : G ≅ G) (x : rationalPoints G) (k : ℕ) :
    up ((rationalPoints.map a.hom)^[k] x) = rationalPoints.map
      ((fun r : GK ≅ GK => r ≪≫ (BC).mapIso a)^[k] (Iso.refl _)).hom (up x) := by
  induction k with
  | zero => simp [rationalPoints.map_apply]
  | succ k ih =>
    rw [Function.iterate_succ_apply', GaloisPointComparison.rationalExtend_map, ih,
      Function.iterate_succ_apply', Iso.trans_hom, Functor.mapIso_hom]
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

theorem powerTorus (hG : IsConnectedReductive G) (hα : FiniteGeometricOuterOrder α)
    (m : RegularModel α p) : Nonempty (PowerTorus (adjointAt α p)) := by
  obtain ⟨B, T, i, j, hp, e, d, hb, ht⟩ := m.semisimple
  obtain ⟨k, hk, s, hs⟩ := RegularModel.geometric_power hα p
  obtain ⟨D⟩ := InvariantBorelDirection.exists_of_inner_power
    hG.baseChange_toAlgebraicClosure hp hb ht hk hs
  refine ⟨⟨T, hp.2.1.1, j, k, hk, s, ?_, ?_, ?_⟩⟩
  · intro x
    rw [map_iterate, hs, rationalPoints.map_apply, comp_innerIso_hom, constantPoint_self]
  · apply SubgroupFunctor.mem_range.mp
    rw [D.torus.2]
    apply Dynamic.mem_centralizer_of_comp_innerIso_hom_eq
    rw [← hs]
    clear hs hk
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', Iso.trans_hom, ← Category.assoc, ih, D.fixed]
  · have hr : (endomorphismFixedSubgroup ((BC).mapIso (adjointAt α p)).hom).IsRepresentedBy
        ((BC).map m.i) := by
      rw [Functor.mapIso_hom, FiniteOrderFixed.endomorphismFixedSubgroup_baseChange]
      exact m.represents.baseChange _
    have : IsCommMonObj m.Z.X := m.commutative
    have : IsCommMonObj ((BC).obj m.Z).X :=
      Functor.isCommMonObj_obj (F := Over.pullback (baseMap F K)) (M := m.Z.X)
    intro z hz
    apply SubgroupFunctor.mem_range.mp
    apply D.fixed_le_torus hr
    rw [mem_endomorphismFixedSubgroup]
    change rationalPoints.map ((BC).map (adjointAt α p).hom) (up z) = up z
    rw [← GaloisPointComparison.rationalExtend_map, hz]

def PowerTorus.diagonalPower {a : G ≅ G} (L : PowerTorus a) {N : ℕ}
    (R : rationalPoints GK →* GL (Fin N) K)
    (hd : ∀ t, (R (rationalPoints.map L.j t)).val.IsDiag) :
    DiagonalPower (rationalPoints.map a.hom) (R.comp up) where
  m := L.k
  positive := L.positive
  S := R L.s
  power x := by simp only [MonoidHom.comp_apply, L.power, map_mul, map_inv]
  diagonal := by
    obtain ⟨t, ht⟩ := L.inside
    rw [← ht]
    exact hd t
  diagonal_inv := by
    obtain ⟨t, ht⟩ := L.inside
    rw [← ht, ← map_inv, ← map_inv]
    exact hd t⁻¹
  fixed z hz := by
    obtain ⟨t, ht⟩ := L.fixed z hz
    rw [MonoidHom.comp_apply, ← ht]
    exact hd t

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [CharZero F]

/-- Uniform compactness on the full centralizer slice for a regular twisted point. -/
theorem compact_regular (hG : IsConnectedReductive G) (hα : FiniteGeometricOuterOrder α)
    (m : RegularModel α p) {C : Set (rationalPoints G)} (hc : IsCompact C) :
    ∃ D : Set (rationalPoints G), IsCompact D ∧ ∀ᶠ q in 𝓝 p,
      q * p⁻¹ ∈ (rationalTwist α).centralizer p → ∀ x : rationalPoints G,
        (rationalTwist α).conj x q ∈ C → (rationalTwist α).conj x p ∈ D := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  have : NonarchimedeanRing F := by
    convert! ValuativeRel.nonarchimedeanRing F using 1
    exact Valuation.toTopologicalSpace_eq (ValuativeRel.valuation F)
  let := spectralNorm.normedField F K
  let := spectralNorm.normedAlgebra F K
  have : IsAffineHom (GK).X.hom := hG.baseChange_toAlgebraicClosure.isAffineHom
  have : IsAffine (GK).X.left := isAffine_of_isAffineHom (GK).X.hom
  have : LocallyOfFiniteType (GK).X.hom := by
    change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F K))
    infer_instance
  let : TopologicalSpace (rationalPoints GK) := rationalPointTopology K (GK).X
  have := rationalPoint_isTopologicalGroup K GK
  obtain ⟨L⟩ := powerTorus hG hα m
  obtain ⟨N, R, hR, hd⟩ := RegularSlice.diagonal_embedding (G := GK) (T := L.T) L.torus L.j
  have hclosed : IsClosedEmbedding (R.comp up) := hR.comp
    (closed_extend (J := G) (algebraMap_isometry F K).isClosedEmbedding)
  let σ := rationalPoints.map (adjointAt α p).hom
  let θ := rationalPoints.map α.hom
  have hσ : Continuous σ := continuous_rationalPointMap F (adjointAt α p).hom.hom.hom
  have he (x : rationalPoints G) : σ x = p * θ x * p⁻¹ := by
    dsimp only [σ, θ]
    rw [rationalPoints.map_apply, adjointAt, Iso.trans_hom, Grp.comp_hom_hom,
      ← Category.assoc, comp_innerIso_hom, GroupScheme.constantPoint_self]
    rfl
  obtain ⟨D, hD, hu⟩ := (L.diagonalPower R hd).compact_translate hσ hclosed p θ he hc
  refine ⟨D, hD, ?_⟩
  filter_upwards [hu] with q hq
  intro h x hx
  have hz {z : rationalPoints G} (h : z ∈ (rationalTwist α).centralizer p) : σ z = z := by
    change z⁻¹ * p * θ z = p at h
    rw [mul_assoc, inv_mul_eq_iff_eq_mul] at h
    rw [he, h, mul_inv_cancel_right]
  exact hq (hz h) x hx

end RegularSlice
end Langlands.Endoscopy.SimultaneousTransfer
