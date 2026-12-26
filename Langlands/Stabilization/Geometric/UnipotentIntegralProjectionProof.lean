import Langlands.Stabilization.Geometric.UnipotentIntegralProjection
import Langlands.Stabilization.Geometric.UnipotentLabelEquivalenceProof
import Langlands.Stabilization.Geometric.UnipotentOutsideProof
import Langlands.Stabilization.Geometric.UnipotentCentralProjectionProof
import Langlands.Stabilization.Geometric.Descent.UnipotentLevelTest

/-! # Integral projection using only rationally represented unipotent labels -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Filter Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.GaloisPointComparison Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj Classical ValuativeRel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r t

namespace Langlands.Stabilization.Geometric

open Descent

variable {F : Type u} [Field F] [NumberField F]

variable {G : GlobalKGroup F} {S : Finset (Place F)}

private theorem local_return (v : FinitePlace F)
    (hf : (G.rationalUnipotentLabels {Sum.inr v}).Finite)
    (i : G.Index) (x : (G.component i).points) (hx : (G.component i).Unipotent x)
    (K : Subgroup (FinitePlaceGroupPoints F (G.component i).G v)) (ho : IsHyperspecial v K) :
    ∃ b, b * localSection x (.inr v) * b⁻¹ ∈ K := by
  let V : Finset (Place F) := {Sum.inr v}
  let w : V := ⟨.inr v, by simp [V]⟩
  let C := (G.localGroup w.val).component ((G.localization w.val).index i)
  let l := (G.localization w.val).component i
  let y : C.points := l.onPoints x
  have hy : C.Unipotent y := G.unipotentAt i x hx w.val
  let := C.pointTopology
  have := C.isTopologicalGroup_points
  let := (G.component i).reductive.isAffineHom
  let := isAffine_of_isAffineHom (G.component i).G.X.hom
  let U : Subgroup C.points := K.comap l.toPlacePoints
  have hU : IsOpen (U : Set C.points) := ho.isOpen.preimage l.continuous_toPlacePoints
  obtain ⟨L, hL, hl⟩ := (unipotentBounded (F := F)).1 v C y hy
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have h : ∃ᶠ n : ℕ in atTop, (⟨y, hl⟩ : L) ^ n ∈ U.comap L.subtype :=
    (mapClusterPt_one_atTop_pow (⟨y, hl⟩ : L)).frequently
      ((hU.preimage continuous_subtype_val).mem_nhds (U.comap L.subtype).one_mem)
  obtain ⟨N, hm, hN⟩ := (h.and_eventually (eventually_gt_atTop 0)).exists
  rw [Subgroup.mem_comap, map_pow] at hm
  let f : ℕ → ↥(G.rationalUnipotentLabels V) := fun m =>
    ⟨⟨i, ConjClasses.mk (G.rationalAt V i (x ^ (N ^ m)))⟩, i, _, hx.pow (N ^ m), rfl⟩
  let : Finite ↥(G.rationalUnipotentLabels V) := hf.to_subtype
  obtain ⟨a, b, hab, he⟩ : ∃ a b : ℕ, a < b ∧ f a = f b := by
    obtain ⟨a, b, hn, he⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · exact ⟨a, b, hlt, he⟩
    · exact ⟨b, a, hlt, he.symm⟩
  have he' : ConjClasses.mk (G.rationalAt V i (x ^ (N ^ a))) =
      ConjClasses.mk (G.rationalAt V i (x ^ (N ^ b))) :=
    eq_of_heq (Sigma.mk.inj (congrArg Subtype.val he)).2
  obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he')
  have hc : IsConj (y ^ (N ^ a)) (y ^ (N ^ b)) := by
    apply isConj_iff.mpr
    refine ⟨g w, ?_⟩
    unfold y
    rw [← map_pow, ← map_pow]
    exact congrFun hg w
  let d := b - a - 1
  have hr : IsConj y (y ^ (N ^ (d+1))) := by
    apply (hy.isConj_pow_iff (hy.pow _) (pow_pos hN a)).mp
    rwa [← pow_mul, ← pow_add, show d + 1 + a = b by unfold d; omega]
  have hk : y ^ (N ^ (d+1)) ∈ U := by
    rw [pow_succ' N d, pow_mul]
    exact U.pow_mem hm _
  obtain ⟨z, hz⟩ := isConj_iff.mp hr
  refine ⟨l.toPlacePoints z, ?_⟩
  unfold U at hk
  rw [← hz, Subgroup.mem_comap, map_mul, map_mul, map_inv] at hk
  change l.toPlacePoints z * localSection x w.val * (l.toPlacePoints z)⁻¹ ∈ K
  unfold localSection
  rw [← l.toPlacePoints_onPoints x]
  exact hk

private theorem meets_levels (K : ∀ i, Levels (G.component i).G)
    (hS : ∀ w : InfinitePlace F, Sum.inl w ∈ S)
    (hK : ∀ i, HyperspecialOutside S (K i))
    (hle : ∀ i, ∀ᶠ v in cofinite, G.integralLevels i v ≤ K i v)
    (hf : ∀ v : FinitePlace F, Sum.inr v ∉ S →
      (G.rationalUnipotentLabels {Sum.inr v}).Finite)
    (i : G.Index) (x : (G.component i).points) (hx : (G.component i).Unipotent x) :
    ∃ g, ConjugatesOutside S (K i) x g := by
  have h (v : Place F) : ∃ b : PlaceGroupPoints F (G.component i).G v,
      (localSection x v ∈ K i v → b = 1) ∧
      (v ∉ S → b * localSection x v * b⁻¹ ∈ K i v) := by
    by_cases hs : v ∈ S
    · exact ⟨1, fun _ => rfl, fun hn => (hn hs).elim⟩
    by_cases hm : localSection x v ∈ K i v
    · exact ⟨1, fun _ => rfl, fun _ => by simpa using hm⟩
    cases v with
    | inl w => exact (hs (hS w)).elim
    | inr v =>
      obtain ⟨b, hb⟩ := local_return v (hf v hs) i x hx _ (hK i v hs)
      exact ⟨b, fun h => (hm h).elim, fun _ => hb⟩
  choose b hb hm using h
  have he : ∀ᶠ v in cofinite, b v = 1 :=
    ((G.localSection_mem_integralLevels i x).and (hle i)).mono fun v hv => hb v (hv.2 hv.1)
  let := (G.component i).reductive.isAffineHom
  let := isAffine_of_isAffineHom (G.component i).G.X.hom
  obtain ⟨g, hg⟩ := exists_atPlace_eq_of_eventually_one F (G.component i).G b he
  refine ⟨g, fun v hv => ?_⟩
  rw [hg]
  exact hm v hv

/-- Each rational unipotent class meets the prescribed outside levels.
The central projection at its orbital label has just one possible summand. -/
theorem unipotentIntegralProjection : UnipotentIntegralProjectionStatement.{u,v,w,r,t} := by
  intro F _ _ G S K hS hK hle hf
  have hmeet := meets_levels K hS hK hle hf
  refine ⟨hmeet, ?_⟩
  intro Q q χ T D
  have hm (a : RationalOrbit χ S) (ha : D.orbital a.orbitalClass ∈ D.Γunip) :
      a.pair.Meets S (K a.i) := by
    have h := rationalUnipotentOrbit D a (K a.i) (hK a.i)
    obtain ⟨z, hz, _⟩ := h.1.mp ha
    obtain ⟨ez, _, cmp, _⟩ := h.2.2 z.val hz
    rw [ez] at hz cmp
    obtain ⟨g, hg⟩ := hmeet _ _ hz
    exact ⟨g, (cmp g).mpr hg⟩
  refine ⟨hm, ?_⟩
  intro e he Y
  obtain ⟨hs, hex, hproj⟩ := (unipotentCentralProjection.{u,v,w,r,t} q D K hK).2 e he Y
  refine ⟨hs, hex.trans ?_, ?_⟩
  · constructor
    · rintro ⟨p, rfl, _⟩
      exact (unipotentClass D K hK p he).2.1
    · intro hell
      obtain ⟨_, h⟩ := (unipotentLabelEquivalence D).2 K hK
      obtain ⟨p, _, hp⟩ := (h ⟨e, hell, he⟩).1
      exact ⟨p, hp, hm p (hp ▸ he)⟩
  intro B _ P a E hE hraw C hC
  have hinj (b b' : B) (h : (P.rep b).unipotentFactorClass = (P.rep b').unipotentFactorClass) :
      b = b' := E.injective (Subtype.ext ((hE b).trans (h.trans (hE b').symm)))
  have hP : P.ProjectsAt C a e := by
    refine hproj P a C hC (fun b _ => hm _ (P.unip b)) (fun b b' _ _ => hinj b b') ?_ hraw
    intro j _
    let p := (Y.row j).rep
    obtain ⟨b, hb⟩ := E.surjective ⟨p.unipotentFactorClass, p.factorClass_mem⟩
    exact ⟨b, (congrArg Subtype.val hb).symm.trans (hE b)⟩
  refine ⟨hP, fun b hb => ?_⟩
  refine Eq.trans hP ?_
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · simp [DistributionBasis.UnipotentLifts.coord, hb]
  · intro b' _ hne
    have hn : D.orbital (P.rep b').orbitalClass ≠ e := by
      intro he'
      apply hne
      exact hinj b' b (((unipotentClass D K hK _ (P.unip b')).2.2.2.2.2.2.1 _ (P.unip b)).mp
        (he'.trans hb.symm))
    simp [DistributionBasis.UnipotentLifts.coord, hn]

end Langlands.Stabilization.Geometric
