import Langlands.Endoscopy.Weighted.FacetBernsteinOrbit
import Langlands.Endoscopy.Weighted.FacetBernsteinLevel
import Langlands.Endoscopy.Weighted.FacetBernsteinContraction
import Langlands.Endoscopy.Weighted.FacetBernsteinParabolic
import Langlands.Endoscopy.Weighted.FacetBernsteinReductionStatement
import Langlands.Endoscopy.Weighted.FacetIwahoriLiftProof
import Langlands.Endoscopy.Weighted.FacetSubsystemBoundsProof
import Langlands.Endoscopy.Weighted.FacetAlcoveClosure

/-! # Realization of the Bernstein quotient on the full alcove invariants -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology Shimura Bernstein
open scoped ValuativeRel CategoryTheory.MonObj Pointwise

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 180000

/-- The realization follows from the single-field alcove and subsystem results.
Use real level operators to determine supports and multiplicities, then use
operators with coefficients in the height algebra for the orbit map. -/
theorem bernsteinRealization_of_formulas
    (hL : IwahoriWeylLiftStatement.{i,x,y,r,u,w}) (hB : IwahoriBruhatStatement.{i,x,y,r,u,w})
    (hC : IwahoriHeckeCornerStatement.{i,x,y,r,u,w}) (hS : SubsystemBoundsStatement.{i,x,y,r,u})
    (hA : AlcoveStepStatement.{i,x,y,r,u,w}) :
    BernsteinRealizationStatement.{i,x,y,r,u,w} := by
  classical
  intro D I R S T q k _ _ F _ _ _ _ A B P V _ _ _ e W t v₀ c₀ N hp hr hi h₀ hc Y J
  let _ : TopologicalSpace (rationalPoints Y.C.G) := rationalPointTopology F Y.C.G.X
  let _ : IsTopologicalGroup (rationalPoints Y.C.G) := rationalPoint_isTopologicalGroup F Y.C.G
  let _ : MeasurableSpace (rationalPoints Y.C.G) := borel _
  let _ : BorelSpace (rationalPoints Y.C.G) := ⟨rfl⟩
  let _ : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let _ : T2Space (rationalPoints Y.C.G) := rationalPoint_t2Space F Y.C.G
  intro dg hdg
  let _ : Finite (t.Spherical v₀) := t.finite_spherical h₀
  let L := fun (n : t.iwahoriWeyl v₀) (g : rationalPoints Y.C.G) => Y.C.Lifts t n g
  have hl (n : t.iwahoriWeyl v₀) : ∃ g, L n g := by
    obtain ⟨g, -, hg⟩ := (hL hp hr hi h₀ Y).1 n
    exact ⟨g, hg⟩
  have hone : L 1 1 := fun v _ => Chart.carries_self_iff.mpr (Y.C.fixer v).one_mem
  obtain ⟨K', hK', he, hcorner⟩ := hC hp hr hi h₀ hc.1 hc.2.1 Y
  let K : CompactOpenLevel (rationalPoints Y.C.G) := ⟨K', hK'⟩
  have hK : K.subgroup = Y.C.alcoveFixer t c₀ := he
  obtain ⟨φ, hφ⟩ := hcorner dg
  obtain ⟨ρ, hρ⟩ := level_hom ℝ K dg t v₀ c₀ L hl φ hφ
  obtain ⟨ρH, hρH⟩ := level_hom (t.Heights e T) K dg t v₀ c₀ L hl φ hφ
  have hbr (x : rationalPoints Y.C.G) : ∃! n, ∃ g,
      L n g ∧ x ∈ DoubleCoset.doubleCoset g K.subgroup K.subgroup := by
    simp only [L, hK, DoubleCoset.mem_doubleCoset]
    exact hB hp hr hi h₀ hc.1 hc.2.1 Y x
  obtain ⟨c, hlabels, hlabel, hρ', hrep⟩ := exists_labels (K := K) L
    (fun n => ρ (t.heckeBasis v₀ c₀ ℝ n)) hρ hbr
  have hc1 := hlabel 1 1 hone
  have hsurj : Function.Surjective c := by
    intro n
    obtain ⟨g, hg⟩ := hl n
    exact ⟨g, hlabel _ _ hg⟩
  have hwall (n : t.iwahoriWeyl v₀) (H) (hH : t.IsWall H) : t.IsWall (n.val '' H) := by
    obtain ⟨x, hx⟩ := hl n
    exact Chart.Lifts.isWall_image (n := n) hx Y.realizes Y.f hH
  have hfin : ∀ x y, t.Position x → t.Position y → (t.crossingWalls x y).Finite :=
    fun _ _ hx hy => Y.realizes.finite_separating_walls hx hy
  have hinv := Transport.length_inverse_eq hwall hc.1.1
  have hzero := Transport.length_mul_zero hfin hwall hc.1
  have hstep := Transport.length_mul_reflection hfin hwall hc.1
  have hdesc (n : t.iwahoriWeyl v₀) (hn : 0 < t.length c₀ n) :
      ∃ s : t.iwahoriWeyl v₀, t.IsReflection c₀ s ∧
        t.length c₀ n = t.length c₀ ↑(n * s) + 1 := by
    have hreg := Transport.regular_of_wall_image hwall n⁻¹ hc.1
    obtain ⟨s, hs, hlen⟩ := hA hp hr hi h₀ hc.1 hc.2.1 Y hreg
      (show 0 < t.length c₀ ↑n⁻¹ by rwa [hinv])
    refine ⟨s, hs, ?_⟩
    have heq : s⁻¹ = s := inv_eq_of_mul_eq_one_right (Subtype.ext hs.1 : s * s = 1)
    rw [← hinv (n * s), mul_inv_rev, heq, ← hinv n]
    exact hlen
  obtain ⟨hred, hfinite⟩ := hlabels.product_rules hsurj ρ hρ' hzero hstep hdesc
  let U := Y.base.model.integralPoints
  have hk : K.subgroup ≤ U := by
    rw [hK]
    exact fun x hx => (Y.base.points x).mpr (Y.C.alcoveFixer_le_fixer h₀ hc.1 hc.2.1 hx)
  have hu (u) (hu : u ∈ U) : (c u).val v₀ = v₀ := by
    obtain ⟨x, hx, hux⟩ := hrep u
    obtain ⟨z, hz, z', hz', he'⟩ := DoubleCoset.mem_doubleCoset.mp hux
    rw [he'] at hu
    have hxU := (U.mul_mem_cancel_left (hk hz)).mp ((U.mul_mem_cancel_right (hk hz')).mp hu)
    exact Chart.Lifts.apply_eq_of_fixes (n := c u) hx Y.realizes h₀ h₀ ((Y.base.points x).mp hxU)
  have hs (w : t.Spherical v₀) : ∃ g, L w.val g ∧ (w = ⟨1, rfl⟩ → g = 1) := by
    by_cases h : w = ⟨1, rfl⟩
    · subst w
      exact ⟨1, hone, fun _ => rfl⟩
    obtain ⟨g, hg⟩ := hl w.val
    exact ⟨g, hg, fun hw => (h hw).elim⟩
  choose σ hσ hσ₁ using hs
  have hσU (w : t.Spherical v₀) : σ w ∈ U := by
    apply (Y.base.points _).mpr
    apply Chart.carries_self_iff.mp
    have hw := hσ w v₀ h₀
    rwa [w.property] at hw
  have hinj (w w' : t.Spherical v₀)
      (h : σ w' ∈ DoubleCoset.doubleCoset (σ w) K.subgroup K.subgroup) : w = w' := by
    apply Subtype.ext
    have h' := (hlabels _ _).mpr h
    rwa [hlabel _ _ (hσ w'), hlabel _ _ (hσ w), eq_comm] at h'
  obtain ⟨P₀, Z, g, b, d, hle, hg, hb, hd, hZ, htr, hlim, hcompact, hlocal⟩ :=
    J.exists_bernstein_parabolic hS hL hp hr hi h₀ hc
  have hcov := Y.realizes.bernstein_cover h₀ hlabels hlabel hg hfinite
    (P₀ := P₀) (fun n l hn => by
      obtain ⟨x, hx, hx', -⟩ := htr n l hn
      exact ⟨x, hx, hx'⟩) (fun E hE => hcompact E K.subgroup hE K.isCompact) σ hσ
  have hcov' : (P₀ : Set (rationalPoints Y.C.G)) * (U : Set (rationalPoints Y.C.G)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨p, hp', w, z, hz, rfl⟩ := hcov x
    exact Set.mem_mul.mpr ⟨p, hp', _, U.mul_mem (U.inv_mem (hσU w)) (hk hz), (mul_assoc ..).symm⟩
  obtain ⟨M₀, i₀, Q₀, hmin, hsub, hP⟩ := hlocal hcov'
  have hz (z) (hz : z ∈ Z) : L (c z) z ∧ ∃ l, t.IsTranslation (c z) l := by
    obtain ⟨n, l, hn, hl'⟩ := hZ z hz
    rw [hlabel n z hn]
    exact ⟨hn, l, hl'⟩
  have hfix (n : t.iwahoriWeyl v₀) (a : rationalPoints Y.C.G) (l : ToralPoint D ℚ)
      (ha : L n a) (hn : t.IsTranslation n l) (hl' : Dominant R v₀ c₀ l) :
      ∀ u ∈ U, (∃ p ∈ P₀, ∃ z ∈ K.subgroup, u * a = p * z) →
        u ∈ K.subgroup ∧ a⁻¹ * u * a ∈ K.subgroup :=
    Y.realizes.bernstein_unique h₀ hc hl hlabels hlabel hc1 hinv hred hu hz hlim hg hb hd ha hn hl'
  have hmeet : P₀ ⊓ U ≤ K.subgroup := by
    intro u hu'
    exact (hfix 1 1 0 hone (by intro v _; simp) (by intro a _ _; simp) u hu'.2
      ⟨u, hu'.1, 1, K.subgroup.one_mem, rfl⟩).1
  obtain ⟨hχ, hχU⟩ := J.height_single_transforms hle hk
  have hspan := Transport.bernstein_span (t := t) e T
    (fun n _ hv => Transport.position_iwahoriWeyl n hv) (Y.realizes.spherical_mul_translation h₀)
    (Y.realizes.length_spherical_mul h₀ hc hl) hinv hzero hstep hdesc b d hb hd
  have htrans (l : ToralPoint D ℚ) (n : t.iwahoriWeyl v₀) (hn : t.IsTranslation n l)
      (hl' : Dominant R v₀ c₀ l) : ∃ a, L n a ∧ a ∈ P₀ ∧
        AddMonoidAlgebra.single (J.heightVector a) (1 : ℝ) =
          AddMonoidAlgebra.single (t.flatHeight e T l) 1 ∧
        ∀ u ∈ U, (∃ p ∈ P₀, ∃ z ∈ K.subgroup, u * a = p * z) →
          u ∈ K.subgroup ∧ a⁻¹ * u * a ∈ K.subgroup := by
    obtain ⟨a, ha, ha', hval⟩ := htr n l hn
    exact ⟨a, ha', ha, by rw [hval], hfix n a l ha' hn hl'⟩
  obtain ⟨Ψ, hker, hrgt, hconv, hsum, hform, hcoord, hunit, hsupp, hran⟩ :=
    Transport.bernstein_orbit dg K P₀ U L ρH hρH _ hχ hχU hk hmeet σ (hσ₁ _ rfl)
      hσ hσU hinj hcov htrans hspan
  rw [← hK]
  refine ⟨Ψ, hker, hrgt, hconv, hsum, hform, hcoord, M₀, i₀, Q₀, hmin, hsub, ?_⟩
  rw [hP]
  exact ⟨hmeet, hunit, hsupp, hran⟩

/-- Specialize the geometric construction using the normalizer lifts and
the bounds for the restricted chart of the minimal Levi. -/
theorem bernsteinRealizationReduction : BernsteinRealizationReductionStatement.{i,x,y,r,u,w} :=
  fun hB hC hA => bernsteinRealization_of_formulas iwahoriWeylLift hB hC subsystemBounds hA

end Langlands.Endoscopy.Weighted.Facet
