import Langlands.Stabilization.Descent.DescentCycles
import Langlands.Stabilization.Descent.DescentPartitionProof
import Langlands.Stabilization.Descent.DescentShapeProof
import Langlands.Stabilization.Descent.DescentCopiesProof
import Langlands.GroupScheme.Reductive.RootDatumGaloisSimpleRoots
import Langlands.Stabilization.Descent.NonstandardBoundProof
import Langlands.Endoscopy.Weighted.PairedRootScaling
import Langlands.LinearAlgebra.RootDatumIsogenyChambers
import Langlands.LinearAlgebra.RootDatumIsogenyRankTwo
import Langlands.GroupScheme.SplitExistence.ShortRoots

/-! # First returns and lifted copies in the centralizer reduction -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise

namespace Langlands.Stabilization.Descent

open Global GroupScheme GeometricCoefficients StableParameters TwistedElliptic GeometricRoot
open Endoscopy.Nonstandard Nonstandard Nonstandard.Bound DescentRank DescentStrict DescentGeometry

namespace CycleConstruction

open Langlands.LinearAlgebra

section RootData

variable {J K X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum J X Y} {Q : RootDatum K X Y}

/-- Keep both lattices and the perfect pairing when restricting to a factor. -/
private theorem restrictDatum (P : RootDatum J X Y) [P.IsReduced] (e : K ↪ J)
    (h : ∀ i j, ∃ k, e k = P.reflectionPerm (e i) (e j)) :
    ∃ Q : RootDatum K X Y, Q.IsReduced ∧ Q.toLinearMap = P.toLinearMap ∧
      (∀ i, Q.root i = P.root (e i)) ∧ (∀ i, Q.coroot i = P.coroot (e i)) := by
  choose r hr using h
  have hinv (i j) : r i (r i j) = j := by
    apply e.injective
    rw [hr, hr, P.reflectionPerm_self]
  let Q : RootDatum K X Y := {
    toLinearMap := P.toLinearMap
    root := e.trans P.root
    coroot := e.trans P.coroot
    root_coroot_two := fun i => P.root_coroot_two (e i)
    reflectionPerm := fun i => ⟨r i, r i, hinv i, hinv i⟩
    reflectionPerm_root := fun i j => (P.reflectionPerm_root (e i) (e j)).trans
      (congrArg P.root (hr i j).symm)
    reflectionPerm_coroot := fun i j => (P.reflectionPerm_coroot (e i) (e j)).trans
      (congrArg P.coroot (hr i j).symm) }
  exact ⟨Q, ⟨fun i j => RootPairing.IsReduced.eq_or_eq_neg (P := P) (e i) (e j)⟩,
    rfl, fun _ => rfl, fun _ => rfl⟩

variable [Fintype J] [P.IsReduced]

private theorem positiveFunctional (b : P.Base) :
    ∃ q : X →ₗ[ℤ] ℤ, (∀ j, q (P.root j) ≠ 0) ∧ (∀ j, b.IsPos j ↔ 0 < q (P.root j)) := by
  let q := (SplitExistence.posCorootSum b).toIntLinearMap
  have hs (j) (hj : j ∈ b.support) : 0 < q (P.root j) := SplitExistence.posCorootSum_pos b hj
  have hp {j} (hj : b.IsPos j) : 0 < q (P.root j) := by
    apply hj.induction_on_add hs
    intro a c z hz ha hc
    rw [hz, map_add]
    exact add_pos ha (hs c hc)
  let := P.indexNeg
  have hn (j) : q (P.root j) ≠ 0 := by
    rcases RootPairing.Base.IsPos.or_neg b j with h | h
    · exact (hp h).ne'
    · have ht := hp h
      change 0 < q (P.root (P.reflectionPerm j j)) at ht
      rw [P.root_reflectionPerm, P.reflection_apply_self, map_neg] at ht
      exact (neg_pos.mp ht).ne
  exact ⟨q, hn, RootDatumIsogeny.isPos_iff_functional_pos b q hn hs⟩

/-- A component inherits the ambient positive system. If all outside roots
are orthogonal, reflection in a component root fixes them pointwise. -/
private theorem inducedBase (b : P.Base) (Q : RootDatum K X Y) [Q.IsReduced]
    (e : K ↪ J) (hr : ∀ i, Q.root i = P.root (e i)) (hc : ∀ i, Q.coroot i = P.coroot (e i))
    (hp : Q.toLinearMap = P.toLinearMap) [Fintype K] :
    ∃ t : Q.Base, (∀ i, t.IsPos i ↔ b.IsPos (e i)) ∧
      ((∀ i j, P.pairing j (e i) ≠ 0 → j ∈ Set.range e) →
        ∀ i, i ∈ t.support ↔ e i ∈ b.support) := by
  obtain ⟨q, hq, hb⟩ := positiveFunctional b
  have hn (i) : q (Q.root i) ≠ 0 := by rw [hr]; exact hq _
  let ν := Q.flip.toPerfPair.symm q
  have hν : Q.flip.toLinearMap ν = q := Q.flip.toPerfPair.apply_symm_apply q
  obtain ⟨t, ht⟩ := RootDatumCoweightFace.exists_base_support Q ν (by
    intro i
    change Q.flip.toLinearMap ν (Q.root i) ≠ 0
    rw [hν]
    exact hn i)
  rw [hν] at ht
  have hs := RootDatumIsogeny.isPos_iff_functional_pos t q hn (by
    intro i hi
    exact (show i ∈ IsAddIndecomposable.baseOf Q.root q.toAddMonoidHom from
      ht ▸ (show i ∈ (t.support : Set K) from hi)).1)
  refine ⟨t, fun i => by rw [hs, hr, hb], ?_⟩
  intro hall i
  have refl (x) : Q.reflection i x = P.reflection (e i) x := by
    rw [Q.reflection_apply, P.reflection_apply, hr]
    change x - Q.toLinearMap x (Q.coroot i) • _ = x - P.toLinearMap x (P.coroot (e i)) • _
    rw [hc, hp]
  rw [RootDatumIsogeny.mem_support_iff_reflection_pos t q hs,
    RootDatumIsogeny.mem_support_iff_reflection_pos b q hb, hr]
  apply and_congr_right
  intro _
  constructor
  · intro h j hj hji
    by_cases h0 : P.pairing j (e i) = 0
    · rw [P.reflection_apply_root, h0, zero_smul, sub_zero]
      exact hj
    obtain ⟨k, rfl⟩ := hall i j h0
    rw [← refl, ← hr]
    exact h k (by rwa [hr]) (fun he => hji (congrArg e he))
  · intro h j hj hji
    rw [refl, hr]
    exact h _ (by rwa [hr] at hj) (fun he => hji (e.injective he))


omit [P.IsReduced] in
private theorem preservesPos (b : P.Base) (e : Equiv.Perm J) (f : X ≃ₗ[ℤ] X)
    (hr : ∀ i, P.root (e i) = f (P.root i)) (hs : ∀ i, e i ∈ b.support ↔ i ∈ b.support)
    (i : J) : b.IsPos (e i) ↔ b.IsPos i := by
  have key (d : Equiv.Perm J) (g : X ≃ₗ[ℤ] X) (hd : ∀ j, P.root (d j) = g (P.root j))
      (hg : ∀ j, d j ∈ b.support ↔ j ∈ b.support) (j) (hj : b.IsPos j) : b.IsPos (d j) := by
    apply hj.induction_on_add
    · exact fun k hk => b.isPos_of_mem_support ((hg k).mpr hk)
    · intro a c z hz ha hc
      exact ha.add (b.isPos_of_mem_support ((hg c).mpr hc)) (by rw [hd, hz, map_add, hd, hd])
  refine ⟨fun h => ?_, key e f hr hs i⟩
  have inv (j) : P.root (e.symm j) = f.symm (P.root j) := by
    apply f.injective
    rw [← hr, Equiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simpa using key e.symm f.symm inv (fun j => by rw [← hs (e.symm j), Equiv.apply_symm_apply]) _ h

omit [P.IsReduced] [Fintype J] in
private theorem fixedOfSimple (b : P.Base) (e : Equiv.Perm J) (f : X ≃ₗ[ℤ] X)
    (hr : ∀ i, P.root (e i) = f (P.root i)) (hs : ∀ i ∈ b.support, e i = i) : e = 1 := by
  ext i
  apply P.root.injective
  rw [hr, Equiv.Perm.one_apply]
  obtain ⟨a, _, _, ha⟩ := b.exists_root_eq_sum_int i
  rw [ha, map_sum]
  exact Finset.sum_congr rfl fun j hj => by rw [map_zsmul, ← hr, hs j hj]

/- A restricted family is independent when it has the pairings of distinct
simple roots against the full family of coroots. -/
omit [P.IsReduced] in
private theorem independentOfPairings {Z : Type} [AddCommGroup Z] [Fintype K]
    (b : P.Base) (u : K → J) (hu : Function.Injective u) (hs : ∀ i, u i ∈ b.support)
    (v : K → Z) (l : J → Z →ₗ[ℤ] ℤ) (he : ∀ i j, l j (v i) = P.pairing (u i) j) :
    LinearIndependent ℤ v := by
  have hi : LinearIndependent ℤ (fun i => P.root (u i)) :=
    b.linearIndepOn_root.linearIndependent.comp (fun i => ⟨u i, hs i⟩)
      (fun _ _ h => hu (congrArg Subtype.val h))
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro a ha
  apply hi a
  apply P.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨u i, rfl⟩)
  · rw [P.rootForm_apply_apply]
    apply Finset.sum_eq_zero
    intro j _
    have h := congrArg (l j) ha
    simp only [map_sum, map_zsmul, he, map_zero] at h
    simp only [map_sum, map_zsmul, RootPairing.root_coroot'_eq_pairing, h, zero_mul]

private theorem evenSimple (b : P.Base) {i j : J} (hi : i ∈ b.support) (hj : j ∈ b.support)
    (hne : i ≠ j) (h : 2 ∣ P.pairing i j) (h' : 2 ∣ P.pairing j i) : P.pairing i j = 0 := by
  have hmem := RootDatumIsogeny.cartanPair_mem_of_simple b hi hj hne
  simp only [RootOrbit.Twist.pairingIn_int, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq] at hmem
  omega

omit [P.IsReduced] in
private theorem evenLong (t : RootOrbit.Twist P) {i j : J} (hl : t.long i)
    (hf : (t.σ ^ t.per i) j = j) : 2 ∣ P.pairing i j ∧ 2 ∣ P.pairing j i := by
  obtain ⟨a, ha, n, rfl⟩ := hl
  rw [t.per_pow, t.per_c a ha] at hf
  have hp := t.pairing_σ (t.per a / 2) ((t.σ ^ n) a) j
  have hp' := t.pairing_σ (t.per a / 2) j ((t.σ ^ n) a)
  rw [hf, ← Equiv.Perm.mul_apply, ← pow_add, add_comm] at hp hp'
  constructor
  · refine ⟨P.pairing ((t.σ ^ n) a) j, ?_⟩
    rw [RootOrbit.Twist.pairing_def, t.root_pow_c a ha, map_add, LinearMap.add_apply,
      RootPairing.root_coroot_eq_pairing, RootPairing.root_coroot_eq_pairing, hp, two_mul]
  · refine ⟨P.pairing j ((t.σ ^ n) a), ?_⟩
    rw [RootOrbit.Twist.pairing_def, t.coroot_pow_c a ha, map_add,
      RootPairing.root_coroot_eq_pairing, RootPairing.root_coroot_eq_pairing, hp', two_mul]

end RootData

private theorem thinSum (f : ℕ → ℤ) (c : ℕ) (hc : 0 < c) (hf : ∀ n, f n ≠ 0 → c ∣ n) (m : ℕ) :
    ∑ n ∈ Finset.range (c * m), f n = ∑ r ∈ Finset.range m, f (c * r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hc), add_zero]
    intro i hi hne
    by_contra h
    have hd := (Nat.dvd_add_right (dvd_mul_right c m)).mp (hf _ h)
    exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hne) (Finset.mem_range.mp hi)) hd

open EndoscopicTorus

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
  {P : A.Parameters} {p : Pair P.source} {G B : Pinned F} {T : Triple G B}
  (W : Row P p T)

section Orbit

private theorem idxPow (n : ℕ) (a : W.frame.T.OrbitRoot) :
    W.index.symm ((W.twist ^ n) a) = (W.geom.twist.σ ^ n) (W.index.symm a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
    exact W.index.symm_apply_apply _

private theorem absRoot (a : W.frame.T.OrbitRoot) : W.geom.P.root (W.index.symm a) = a.α :=
  W.geom.root_idx _

private theorem cartanEq (a b : W.frame.T.OrbitRoot) :
    W.cartan a b = W.geom.P.pairing (W.index.symm a) (W.index.symm b) := by
  rw [RootOrbit.Twist.pairing_def, W.geom.toLinearMap_eq, absRoot]
  exact congrArg (latticePairing (geometric W.frame.T.R.T) a.α) (W.geom.coroot_idx b.toRoot).symm

private theorem cartanZero {a b : W.frame.T.OrbitRoot} :
    W.cartan a b = 0 ↔ W.cartan b a = 0 := by
  rw [cartanEq, cartanEq]
  exact W.geom.P.pairing_eq_zero_iff'

private theorem cartanPow (n : ℕ) (a b : W.frame.T.OrbitRoot) :
    W.cartan ((W.twist ^ n) a) ((W.twist ^ n) b) = W.cartan a b := by
  rw [cartanEq, cartanEq, idxPow, idxPow, W.geom.twist.pairing_σ]

private theorem perEq (a : W.frame.T.OrbitRoot) :
    a.toRoot.period = W.geom.twist.per (W.index.symm a) := W.geom.period_eq _

private theorem powFix (n : ℕ) (a : W.frame.T.OrbitRoot) :
    (W.twist ^ n) a = a ↔ a.toRoot.period ∣ n := by
  rw [← W.index.symm.injective.eq_iff, idxPow, W.geom.twist.pow_eq_self_iff, perEq W]

private theorem restrictPow (n : ℕ) (a : W.frame.T.OrbitRoot) :
    ((W.twist ^ n) a).toRoot.restricted = a.toRoot.restricted := by
  change resCh ((W.twist ^ n) a).α = resCh a.α
  rw [← absRoot, ← absRoot W a, idxPow]
  exact W.geom.resCh_pow n _

private theorem perPow (n : ℕ) (a : W.frame.T.OrbitRoot) :
    ((W.twist ^ n) a).toRoot.period = a.toRoot.period := by
  rw [perEq W, perEq W a, idxPow, W.geom.twist.per_pow]

private theorem activePow (n : ℕ) (a : W.frame.T.OrbitRoot) (ha : a ∈ W.first) :
    (W.twist ^ n) a ∈ W.first := by
  let b := (W.twist ^ n) a
  have hn : b.normRoot = a.normRoot := by
    apply W.frame.T.norm_comp_injective
    dsimp only
    rw [b.norms.1, a.norms.1, W.geom.rootSum_eq, W.geom.rootSum_eq]
    change W.geom.twist.N (W.index.symm ((W.twist ^ n) a)) = W.geom.twist.N (W.index.symm a)
    rw [idxPow, W.geom.twist.N_pow]
  have hl : b.toRoot.Long ↔ a.toRoot.Long :=
    ⟨Root.long_of_restricted (restrictPow W n a), Root.long_of_restricted (restrictPow W n a).symm⟩
  change b.active W.pair.mu
  change a.active W.pair.mu at ha
  unfold OrbitRoot.active at ha ⊢
  rw [hn]
  by_cases h : a.toRoot.Long
  · rw [ite_eq_left (hl.mpr h)]
    rwa [ite_eq_left h] at ha
  · rw [ite_eq_right (mt hl.mp h)]
    rwa [ite_eq_right h] at ha

/-- The full-orbit pairing depends only on the two twist orbits. -/
private theorem preSum (a b : W.frame.T.OrbitRoot) :
    latticePairing (geometric W.frame.T.Usc) a.prePair.1 b.prePair.2 =
    (b.toRoot.scale : ℤ) * ∑ r ∈ Finset.range b.toRoot.period, W.cartan a ((W.twist ^ r) b) := by
  change latticePairing (geometric W.frame.T.Usc) (resCh a.α) (b.toRoot.scale • b.normCoroot) = _
  rw [map_nsmul, pairing_resCh, W.geom.Nc_eq b.toRoot b.norms, nsmul_eq_mul, ← W.geom.toLinearMap_eq]
  congr 1
  change W.geom.P.toLinearMap a.α (W.geom.twist.Nc (W.index.symm b)) = _
  rw [RootOrbit.Twist.Nc, perEq W b, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [cartanEq, idxPow, RootOrbit.Twist.pairing_def, absRoot]

private theorem prePow (n : ℕ) (b : W.frame.T.OrbitRoot) :
    ((W.twist ^ n) b).prePair = b.prePair := by
  let a := (W.twist ^ n) b
  have hc : a.normCoroot = b.normCoroot := by
    apply toTorusX_injective (T := W.frame.T)
    change (a.normCoroot ≫ _ ≫ _) = (b.normCoroot ≫ _ ≫ _)
    rw [W.geom.Nc_eq a.toRoot a.norms, W.geom.Nc_eq b.toRoot b.norms]
    change W.geom.twist.Nc (W.index.symm ((W.twist ^ n) b)) = W.geom.twist.Nc (W.index.symm b)
    rw [idxPow, W.geom.twist.Nc_pow]
  have hs : a.toRoot.scale = b.toRoot.scale := by
    unfold Root.scale Root.Short
    rw [show a.toRoot.restricted = b.toRoot.restricted from restrictPow W n b]
  exact Prod.ext (restrictPow W n b) (show a.toRoot.scale • a.normCoroot = b.toRoot.scale • b.normCoroot
    by rw [hs, hc])

end Orbit

variable {W} {S U : Set W.frame.T.OrbitRoot} {i : Vertex B}

section Factors

private theorem inReduced (h : W.IsFactor S) : S ⊆ W.reduced := by
  obtain ⟨a, ha, rfl⟩ := h
  intro b hb
  rcases Relation.ReflTransGen.cases_tail hb with rfl | ⟨_, _, _, hb, _⟩
  · exact ha
  · exact hb

private theorem adjacent (h : W.IsFactor S) {a b} (ha : a ∈ S) (hb : b ∈ W.reduced)
    (hne : W.cartan a b ≠ 0) : b ∈ S := by
  have har := inReduced h ha
  obtain ⟨c, _, rfl⟩ := h
  exact Relation.ReflTransGen.tail ha ⟨har, hb, hne⟩

private theorem factorConnected (h : W.IsFactor S) (a b : S) :
    Relation.ReflTransGen (fun r s : S => W.cartan r.val s.val ≠ 0) a b := by
  obtain ⟨c, _, he⟩ := h
  let d : S := ⟨c, he.symm ▸ (show c ∈ {x | Relation.ReflTransGen
    (fun r s => r ∈ W.reduced ∧ s ∈ W.reduced ∧ W.cartan r s ≠ 0) c x} from .refl)⟩
  have reach (x : S) : Relation.ReflTransGen (fun r s : S => W.cartan r.val s.val ≠ 0) d x := by
    obtain ⟨x, hx⟩ := x
    have hx' := hx
    rw [he] at hx'
    change Relation.ReflTransGen _ c x at hx'
    induction hx' with
    | refl => exact .refl
    | @tail y z hy hz ih => exact .tail (ih (he.symm ▸ hy)) hz.2.2
  let : Std.Symm (fun r s : S => W.cartan r.val s.val ≠ 0) :=
    ⟨fun _ _ hn => fun h0 => hn ((cartanZero W).mpr h0)⟩
  exact (Relation.ReflTransGen.stdSymm.symm _ _ (reach a)).trans (reach b)

private theorem factorSame (h : W.IsFactor S) (g : W.IsFactor U) {a} (ha : a ∈ S) (ha' : a ∈ U) :
    S = U := by
  suffices ∀ {M N}, W.IsFactor M → W.IsFactor N → a ∈ M → a ∈ N → M ⊆ N from
    Set.Subset.antisymm (this h g ha ha') (this g h ha' ha)
  intro M N hm hn ham han x hx
  have go (y : M) (hy : Relation.ReflTransGen (fun r s : M => W.cartan r.val s.val ≠ 0)
      ⟨a, ham⟩ y) : y.val ∈ N := by
    induction hy with
    | refl => exact han
    | @tail _ z _ hz ih => exact adjacent hn ih (inReduced hm z.property) hz
  exact go ⟨x, hx⟩ (factorConnected hm _ _)

private theorem factorPow (H : W.Partition) (h : W.IsFactor S) (n : ℕ) :
    W.IsFactor ((W.twist ^ n) '' S) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ']
    simpa only [Set.image_image, Equiv.Perm.mul_apply] using H.twist _ ih

/-- Two roots of the same factor can pair after a twist only at a return. -/
private theorem returnDvd (H : W.Partition) (h : W.IsFactor S) (a b : S) (n : ℕ)
    (hne : W.cartan a.val ((W.twist ^ n) b.val) ≠ 0) : W.factorPeriod S ∣ n := by
  have ht := factorPow H h n
  have hy := Set.mem_image_of_mem (W.twist ^ n) b.property
  exact (H.period S h n).mp (factorSame ht h hy (adjacent h a.property (inReduced ht hy) hne))

private theorem factorDivides (H : W.Partition) (h : W.IsFactor S) (a : S) :
    W.factorPeriod S ∣ a.val.toRoot.period := by
  apply returnDvd H h a a
  rw [(powFix W _ _).mpr (dvd_refl _), cartanEq, RootPairing.pairing_same]
  decide

private theorem reflectClosed (h : W.IsFactor S) (a b : S) :
    ∃ x : S, W.index.symm x.val = W.geom.P.reflectionPerm (W.index.symm a.val) (W.index.symm b.val) := by
  let j := W.index.symm a.val
  let k := W.index.symm b.val
  let z := W.geom.P.reflectionPerm j k
  by_cases h0 : W.geom.P.pairing k j = 0
  · exact ⟨b, (W.geom.P.reflectionPerm_eq_of_pairing_eq_zero h0).symm⟩
  have hz : W.index z ∈ W.reduced := by
    change resChLin (T := W.frame.T) (W.index z).α ∈ W.lattice W.first
    rw [← absRoot, W.index.symm_apply_apply]
    unfold z
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root, map_sub, map_smul]
    unfold k j
    rw [absRoot, absRoot]
    exact Submodule.sub_mem _ (inReduced h b.property)
      (Submodule.smul_mem _ _ (inReduced h a.property))
  have hne : W.cartan (W.index z) a.val ≠ 0 := by
    rw [cartanEq, W.index.symm_apply_apply]
    change W.geom.P.pairing (W.geom.P.reflectionPerm j k) j ≠ 0
    rw [← RootPairing.pairing_reflectionPerm, RootPairing.pairing_reflectionPerm_self_right]
    exact neg_ne_zero.mpr h0
  exact ⟨⟨W.index z, adjacent h a.property hz (mt (cartanZero W).mp hne)⟩, W.index.symm_apply_apply z⟩

end Factors

section Support

private theorem firstReduced {a} (ha : a ∈ W.first) : a ∈ W.reduced :=
  Submodule.subset_span ⟨a, ha, rfl⟩

private theorem intoSweep {a b} (ha : a ∈ W.sweep S) (h : W.twist.SameCycle a b) :
    b ∈ W.sweep S := by
  obtain ⟨d, hd, h'⟩ := ha
  exact ⟨d, hd, Equiv.Perm.SameCycle.trans h' h⟩

private theorem toFactor {a} (ha : a ∈ W.sweep S) : ∃ n : ℕ, (W.twist ^ n) a ∈ S := by
  let : Finite W.frame.T.OrbitRoot := Finite.of_equiv _ W.index
  obtain ⟨d, hd, h⟩ := ha
  obtain ⟨n, hn⟩ := (Equiv.Perm.SameCycle.symm h).exists_nat_pow_eq
  exact ⟨n, hn.symm ▸ hd⟩

omit [NumberField F] in
private theorem pairingNe (T : Triple G B) {x y : B.datum.I}
    (h : B.datum.datum.pairing x y ≠ 0) : G.datum.datum.pairing (T.τ x) (T.τ y) ≠ 0 := by
  have he := T.j.transpose (ratMap B.datum.X (B.datum.datum.root x))
    (ratMap G.datum.Y (G.datum.datum.coroot (T.τ y)))
  rw [(T.roots x).2, T.coroots y, map_smul, LinearMap.smul_apply, map_smul,
    Endoscopy.Weighted.PairedCut.pairing_rat, Endoscopy.Weighted.PairedCut.pairing_rat] at he
  intro hz
  change T.b x * (G.datum.datum.pairing (T.τ x) (T.τ y) : ℚ) =
    T.b y * (B.datum.datum.pairing x y : ℚ) at he
  rw [hz, Int.cast_zero, mul_zero] at he
  exact mul_ne_zero (T.roots y).1.ne' (Int.cast_ne_zero.mpr h) he.symm

private theorem edgeSweep (w : W.Realized) (h : W.IsFactor S) {x y : B.datum.I}
    (hne : B.datum.datum.pairing x y ≠ 0) (hx : W.ambient x ∈ W.sweep S) :
    W.ambient y ∈ W.sweep S := by
  obtain ⟨m, hm⟩ := toFactor hx
  have hn := pairingNe T hne
  rw [w.left_sum] at hn
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hn)
  have hy := activePow W m _ (activePow W r _ (w.active y))
  have hs := adjacent h hm (firstReduced hy) (by rw [cartanPow]; exact hr)
  refine ⟨_, hs, Equiv.Perm.SameCycle.symm ?_⟩
  exact ⟨↑(m+r : ℕ), by rw [zpow_natCast, pow_add, Equiv.Perm.mul_apply]⟩

private theorem compSweep (w : W.Realized) (h : W.IsFactor S) (hi : W.ambient i.val ∈ S)
    {j} (hj : j ∈ component i) : W.ambient j.val ∈ W.sweep S := by
  suffices W.ambient i.val ∈ W.sweep S ↔ W.ambient j.val ∈ W.sweep S from
    this.mp ⟨_, hi, Equiv.Perm.SameCycle.rfl⟩
  clear hi
  change Relation.EqvGen (fun x y : Vertex B => B.datum.datum.pairing x.val y.val ≠ 0) i j at hj
  induction hj with
  | rel x y he => exact ⟨edgeSweep w h he, edgeSweep w h (mt B.datum.datum.pairing_eq_zero_iff'.mpr he)⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem fixerSweep (w : W.Realized) (H : W.Partition) (h : W.IsFactor S)
    (hi : W.ambient i.val ∈ S) {σ : DescentStrict.Gal F} (hσ : σ ∈ fixer i) :
    W.gal σ '' W.sweep S = W.sweep S := by
  let := rootAction B
  change σ • componentSet i = componentSet i at hσ
  have hj : (B.pin.galoisAction σ).indexEquiv i.val ∈ componentSet i := by
    rw [← hσ]
    exact ⟨_, ⟨i, Relation.EqvGen.refl _, rfl⟩, rfl⟩
  obtain ⟨j, hj, he⟩ := hj
  have hy := compSweep w h hi hj
  dsimp only at he
  rw [he] at hy
  have hc : W.sweep S ∈ W.cycles := ⟨S, h, rfl⟩
  have hy' := intoSweep hy (w.gal_left σ i.val)
  have hx : W.gal σ (W.ambient i.val) ∈ W.gal σ '' W.sweep S :=
    ⟨_, ⟨_, hi, Equiv.Perm.SameCycle.rfl⟩, rfl⟩
  have hu := (H.partition _).mp (firstReduced ((w.gal_first σ _).mpr (w.active i.val)))
  exact congrArg Subtype.val (hu.unique (y₁ := ⟨_, H.stable σ _ hc⟩) (y₂ := ⟨_, hc⟩) hx hy')

end Support

section Nontrivial

/-- A pointwise return would give the same period to the entire sweep.
It also excludes the exceptional pairing with the half-period translate. -/
private theorem uniform (H : W.Partition) (h : W.IsFactor S)
    (hf : ∀ a : S, (W.twist ^ W.factorPeriod S) a.val = a.val)
    (a : W.frame.T.OrbitRoot) (ha : a ∈ W.sweep S) :
    a.toRoot.period = W.factorPeriod S ∧ ¬a.toRoot.Short := by
  obtain ⟨n, hn⟩ := toFactor ha
  let b : S := ⟨_, hn⟩
  have hp : b.val.toRoot.period = W.factorPeriod S :=
    Nat.dvd_antisymm ((powFix W _ _).mp (hf b)) (factorDivides H h b)
  refine ⟨(perPow W n a).symm.trans hp, fun hs => ?_⟩
  have hs' : b.val.toRoot.Short := by
    unfold Root.Short
    rw [show b.val.toRoot.restricted = a.toRoot.restricted from restrictPow W n a]
    exact hs
  have ht : W.geom.twist.S (W.index.symm b.val) = 1 := (W.geom.short_iff _).mp hs'
  obtain ⟨_, hpos, hm, _⟩ := W.geom.twist.S_one_structure _ ht
  rw [perEq W] at hp
  rw [hp] at hm hpos
  have hd := returnDvd H h b b (W.factorPeriod S / 2) (by
    rw [cartanEq, idxPow W (W.factorPeriod S / 2) b.val, hm]; decide)
  exact Nat.not_dvd_of_pos_of_lt hpos (by omega) hd

private theorem scaleEdge (w : W.Realized) (H : W.Partition) (h : W.IsFactor S)
    (hf : ∀ a : S, (W.twist ^ W.factorPeriod S) a.val = a.val)
    {x y : Vertex B} (hx : W.ambient x.val ∈ W.sweep S)
    (he : B.datum.datum.pairing x.val y.val ≠ 0) (hne : x ≠ y) :
    T.b x.val = W.factorPeriod S := by
  let a := W.ambient x.val
  let b := W.ambient y.val
  obtain ⟨hp, hs⟩ := uniform H h hf a hx
  have hp' := (uniform H h hf b (edgeSweep w h he hx)).1
  have hn : ¬(W.partner x.val).toRoot.Short := by
    intro hshort
    have hl : a.toRoot.Long := by
      rcases w.matched x.val with heq | hm | hm
      · exact False.elim (hs (by unfold a; rw [heq]; exact hshort))
      · exact False.elim (hs hm.1)
      · exact hm.1
    have even (d e : W.frame.T.OrbitRoot) (hd : d.toRoot.Long) (hp : d.toRoot.period = e.toRoot.period) :
        2 ∣ W.cartan d e ∧ 2 ∣ W.cartan e d := by
      rw [cartanEq, cartanEq]
      apply evenLong W.geom.twist ((W.geom.long_iff d.toRoot).mp hd)
      apply (W.geom.twist.pow_eq_self_iff _ _).mpr
      rw [perEq W, perEq W e] at hp
      exact dvd_of_eq hp.symm
    have h₁ : 2 ∣ G.datum.datum.pairing (T.τ x.val) (T.τ y.val) := by
      rw [w.left_sum]
      apply dvd_mul_of_dvd_right
      exact Finset.dvd_sum fun r _ => (even a ((W.twist ^ r) b) hl
        (by rw [perPow, hp, hp'])).1
    have h₂ : 2 ∣ G.datum.datum.pairing (T.τ y.val) (T.τ x.val) := by
      rw [w.left_sum]
      apply dvd_mul_of_dvd_right
      exact Finset.dvd_sum fun r _ => (even ((W.twist ^ r) a) b
        (Root.long_of_restricted (restrictPow W r a).symm hl) (by rw [perPow, hp, hp'])).2
    let : Fintype G.datum.I := Fintype.ofFinite _
    exact pairingNe T he (evenSimple G.datum.base ((T.simple _).mp x.property)
      ((T.simple _).mp y.property) (fun heq => hne (Subtype.ext (T.τ.injective heq))) h₁ h₂)
  rw [w.scale, Root.scale, ite_eq_right hn]
  change (a.toRoot.period : ℚ) * ↑(1 : ℕ) = _
  simp only [hp, Nat.cast_one, mul_one]

private theorem nontrivialReturn (w : W.Realized) (H : W.Partition) (h : W.IsFactor S)
    (hi : W.ambient i.val ∈ S) {k : Kind} (hk : Profile (scales T i) k) (hc : 0 < k.cost) :
    ¬∀ a : S, (W.twist ^ W.factorPeriod S) a.val = a.val := by
  intro hf
  have const (x y : Vertex B) (hxy : y ∈ component x) :
      x ∈ component i → T.b x.val = T.b y.val := by
    change Relation.EqvGen (fun u v : Vertex B => B.datum.datum.pairing u.val v.val ≠ 0) x y at hxy
    induction hxy with
    | rel x y he =>
      intro hx
      by_cases hne : x = y
      · rw [hne]
      have hy := Relation.EqvGen.trans _ _ _ hx (.rel _ _ he)
      exact (scaleEdge w H h hf (compSweep w h hi hx) he hne).trans
        (scaleEdge w H h hf (compSweep w h hi hy) (mt B.datum.datum.pairing_eq_zero_iff'.mpr he)
          (Ne.symm hne)).symm
    | refl => exact fun _ => rfl
    | symm _ _ hxy ih => exact fun hy => (ih (.trans _ _ _ hy (.symm _ _ hxy))).symm
    | trans _ _ _ hxy _ ih₁ ih₂ => exact fun hx => (ih₁ hx).trans (ih₂ (.trans _ _ _ hx hxy))
  have he : Profile (scales T i) .identity := fun x y =>
    const x.val y.val (.trans _ _ _ (.symm _ _ x.property) y.property) x.property
  rw [← hk.cost_eq, he.cost_eq] at hc
  exact Nat.lt_irrefl 0 hc

end Nontrivial

section Return

private theorem returnPerm (H : W.Partition) (h : W.IsFactor S) :
    ∃ u : Equiv.Perm S, ∀ a, (u a).val = (W.twist ^ W.factorPeriod S) a.val := by
  let d := W.twist ^ W.factorPeriod S
  have he : d '' S = S := (H.period S h _).mpr (dvd_refl _)
  have hs (a) : d a ∈ S ↔ a ∈ S := by
    simpa only [he] using d.injective.mem_set_image (s := S) (a := a)
  exact ⟨d.subtypePerm hs, fun _ => rfl⟩

variable {u : Equiv.Perm S}

private theorem returnPow (hu : ∀ a, (u a).val = (W.twist ^ W.factorPeriod S) a.val)
    (n : ℕ) (a : S) : ((u ^ n) a).val = (W.twist ^ (W.factorPeriod S * n)) a.val := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hu, ih, ← Equiv.Perm.mul_apply,
      ← pow_add, Nat.mul_succ, add_comm]

private theorem returnLength (H : W.Partition) (h : W.IsFactor S)
    (hu : ∀ a, (u a).val = (W.twist ^ W.factorPeriod S) a.val) (a : S) :
    a.val.toRoot.period = W.factorPeriod S * Function.minimalPeriod u a := by
  have hd (n : ℕ) : Function.minimalPeriod u a ∣ n ↔ a.val.toRoot.period ∣ W.factorPeriod S * n := by
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, ← powFix W]
    change (u ^ n) a = a ↔ _
    rw [← Subtype.val_injective.eq_iff, returnPow hu]
  apply Nat.dvd_antisymm ((hd _).mp (dvd_refl _))
  obtain ⟨m, hm⟩ := factorDivides H h a
  rw [hm]
  exact Nat.mul_dvd_mul_left _ ((hd _).mpr (dvd_of_eq hm))

private theorem returnPair (H : W.Partition) (h : W.IsFactor S)
    (hu : ∀ a, (u a).val = (W.twist ^ W.factorPeriod S) a.val) (a b : S) :
    latticePairing (geometric W.frame.T.Usc) a.val.prePair.1 b.val.prePair.2 =
    (b.val.toRoot.scale : ℤ) * ∑ r ∈ Finset.range (Function.minimalPeriod u b),
      W.cartan a.val ((u ^ r) b).val := by
  rw [preSum, returnLength H h hu b, thinSum (fun n => W.cartan a.val ((W.twist ^ n) b.val))
    _ (H.period_pos S h) (returnDvd H h a b)]
  simp only [returnPow hu]

private theorem simpleIff (W : Row P p T) (a) : a ∈ W.simple ↔ W.index.symm a ∈ W.base.support := by
  change a ∈ W.index '' (W.base.support : Set W.geom.J) ↔ W.index.symm a ∈ (W.base.support : Set W.geom.J)
  rw [← W.index.injective.mem_set_image (s := (W.base.support : Set W.geom.J)) (a := W.index.symm a),
    Equiv.apply_symm_apply]

private theorem posPow (w : W.Realized) (n : ℕ) (j : W.geom.J) :
    W.base.IsPos ((W.geom.twist.σ ^ n) j) ↔ W.base.IsPos j := by
  apply preservesPos W.base _ _ (W.geom.twist.root_pow n)
  intro i
  have hi (m : ℕ) : (W.twist ^ m) (W.index i) ∈ W.simple ↔ W.index i ∈ W.simple := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, w.twist_simple, ih]
  simpa only [simpleIff, idxPow, Equiv.symm_apply_apply] using hi n

private theorem shapeCongr {I J : Type} {C : I → I → ℤ} {D : J → J → ℤ}
    (e : I ≃ J) (h : ∀ a b, D (e a) (e b) = C a b) {n : ℕ} {H : Shape}
    (hs : HasShape C n H) : HasShape D n H := by
  have go {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} (hd : Diagram C M) : Diagram D M := by
    obtain ⟨f, hf⟩ := hd
    refine ⟨e.symm.trans f, ?_⟩
    intro x y
    change D x y = M (f (e.symm x)) (f (e.symm y))
    rw [← hf, Matrix.of_apply, ← h, e.apply_symm_apply, e.apply_symm_apply]
  cases H
  · exact ⟨hs.1, go hs.2.1, hs.2.2⟩
  · exact ⟨hs.1, go hs.2.1, hs.2.2⟩
  · exact ⟨hs.1, go hs.2.1, hs.2.2⟩
  · exact ⟨go hs.1, hs.2⟩
  · exact ⟨go hs.1, hs.2⟩

end Return

private theorem baseOrder {J X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {Q : RootDatum J X Y} (t : Q.Base) (u : Equiv.Perm J) (δ : Equiv.Perm t.support)
    (ht : ∀ n : ℕ, ∃ f : X ≃ₗ[ℤ] X, ∀ a, Q.root ((u ^ n) a) = f (Q.root a))
    (he : ∀ a, (δ a).val = u a.val) : orderOf u = orderOf δ := by
  apply orderOf_eq_orderOf_iff.mpr
  intro n
  have hn (a : t.support) : ((δ ^ n) a).val = (u ^ n) a.val := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, he, ih, pow_succ', Equiv.Perm.mul_apply]
  constructor
  · intro h
    ext a
    rw [hn, h, Equiv.Perm.one_apply, Equiv.Perm.one_apply]
  · intro h
    obtain ⟨f, hf⟩ := ht n
    apply fixedOfSimple t _ f hf
    intro j hj
    have hd := hn ⟨j, hj⟩
    rw [h] at hd
    exact hd.symm

private structure FactorData (W : Row P p T) (S : Set W.frame.T.OrbitRoot) where
  base : Set W.frame.T.OrbitRoot
  u : Equiv.Perm S
  v : Equiv.Perm base
  Q : RootDatum S (Ch W.frame.T.R.T) (Adelic.X W.frame.T.R.T)
  t : Q.Base
  host : Shape
  mass : W.mass S = host.dim
  dim : Nat.card S + Nat.card base = host.dim
  red : Q.IsReduced
  lm : Q.toLinearMap = latticePairing (geometric W.frame.T.R.T)
  root : ∀ a : S, Q.root a = a.val.α
  coroot : ∀ a : S, Q.coroot a = a.val.dual ≫ geomTorusMap W.frame.T.R.r
  pair : ∀ a b : S, Q.pairing a b = W.cartan a.val b.val
  basis : base = (fun a : S => a.val) '' (t.support : Set S)
  simple : W.reduced = Set.univ → base = W.simple ∩ S
  turn : ∀ a, (u a).val = (W.twist ^ W.factorPeriod S) a.val
  based : ∀ a, (v a).val = (W.twist ^ W.factorPeriod S) a.val
  nontrivial : v ≠ 1
  order : orderOf u = orderOf v
  shape : HasShape (fun a b : base => W.cartan a.val b.val) (orderOf v) host

private theorem classify (w : W.Realized) (H : W.Partition) (h : W.IsFactor S)
    (hn : ¬∀ a : S, (W.twist ^ W.factorPeriod S) a.val = a.val) :
    Nonempty (FactorData W S) := by
  classical
  let : Finite W.frame.T.OrbitRoot := Finite.of_equiv _ W.index
  let : Fintype S := Fintype.ofFinite _
  let : W.geom.P.IsReduced := W.geom.reduced
  let e : S ↪ W.geom.J := ⟨fun a => W.index.symm a.val, W.index.symm.injective.comp Subtype.val_injective⟩
  obtain ⟨Q, hred, hm, hr, hc⟩ := restrictDatum W.geom.P e (reflectClosed h)
  let : Q.IsReduced := hred
  obtain ⟨t, hpos, hall⟩ := inducedBase W.base Q e hr hc hm
  obtain ⟨u, hu⟩ := returnPerm H h
  have he (a) : e (u a) = (W.geom.twist.σ ^ W.factorPeriod S) (e a) := by
    change W.index.symm (u a).val = _
    rw [hu, idxPow]; rfl
  have root (a) : Q.root (u a) = (W.geom.twist.θ ^ W.factorPeriod S) (Q.root a) := by
    rw [hr, hr, he, W.geom.twist.root_pow]
  have hold (a) : t.IsPos (u a) ↔ t.IsPos a := by rw [hpos, hpos, he, posPow w]
  have hs := t.mem_support_equiv_iff_of_isPos Q u _ root hold
  let δ : Equiv.Perm t.support := u.subtypePerm hs
  have hpair (a b) : Q.pairing a b = W.cartan a.val b.val := by
    rw [cartanEq, RootOrbit.Twist.pairing_def, RootOrbit.Twist.pairing_def, hr, hc, hm]; rfl
  have hd (a b : t.support) : Q.pairing (δ a).val (δ b).val = Q.pairing a.val b.val := by
    change Q.pairing (u a.val) (u b.val) = _
    rw [hpair, hpair, hu, hu, cartanPow]
  have hord : orderOf u = orderOf δ := by
    refine baseOrder t u δ ?_ (fun _ => rfl)
    intro n
    refine ⟨W.geom.twist.θ ^ (W.factorPeriod S * n), fun a => ?_⟩
    rw [hr, hr]
    change W.geom.P.root (W.index.symm ((u ^ n) a).val) = _
    rw [returnPow hu, idxPow, W.geom.twist.root_pow]; rfl
  have hne : δ ≠ 1 := by
    intro heq
    have hone := orderOf_eq_one_iff.mp (hord.trans (orderOf_eq_one_iff.mpr heq))
    apply hn
    intro a
    rw [← hu, hone]; rfl
  have hconn (a b : S) : Relation.ReflTransGen (fun r s => Q.pairing r s ≠ 0) a b := by
    simp only [hpair]
    exact factorConnected h _ _
  have ht : IsSplitTorus (geometric W.frame.T.R.T).toGrp :=
    toriAreSplit_of_isSepClosed (AlgebraicClosure F) _ W.frame.T.R.maxT.1.baseChange
  let : Module.Finite ℤ (Ch W.frame.T.R.T) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite ht).2
  let : Module.Finite ℤ (Adelic.X W.frame.T.R.T) := Module.Finite.equiv Q.flip.toPerfPair.symm
  obtain ⟨L, hshape, hdim⟩ := descentShape Q t δ hconn hne hd
  let base := (fun a : S => a.val) '' (t.support : Set S)
  let E : t.support ≃ base := Equiv.Set.imageOfInjOn _ _ Subtype.val_injective.injOn
  let v := E.permCongrHom δ
  have hv : orderOf v = orderOf δ := E.permCongrHom.orderOf_eq _
  have hroot (a : S) : Q.root a = a.val.α := (hr a).trans (absRoot W _)
  refine ⟨⟨base, u, v, Q, t, L, ?_, ?_, hred, hm.trans W.geom.toLinearMap_eq,
    hroot, fun a => (hc a).trans (W.geom.coroot_idx a.val.toRoot), hpair, rfl, ?_, hu,
    ?_, ?_, hord.trans hv.symm, ?_⟩⟩
  · have hspan : (fun a : W.frame.T.OrbitRoot => a.α) '' S = Set.range Q.root := by
      ext a
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨⟨b, hb⟩, hroot _⟩
      · rintro ⟨b, rfl⟩
        exact ⟨_, b.property, (hroot b).symm⟩
    rw [Row.mass, hspan]
    change Nat.card S + Module.finrank ℤ (Q.rootSpan ℤ) = _
    rw [Module.finrank_eq_nat_card_basis t.toWeightBasisInt, hdim]
  · rw [← Nat.card_congr E, hdim]
  · intro hfull
    have hh := hall (by
      intro a j hj
      have hz : W.cartan (W.index j) a.val ≠ 0 := by
        rw [cartanEq, W.index.symm_apply_apply]; exact hj
      have hm : W.index j ∈ W.reduced := hfull.symm ▸ Set.mem_univ _
      exact ⟨⟨_, adjacent h a.property hm (mt (cartanZero W).mp hz)⟩, W.index.symm_apply_apply _⟩)
    ext a
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨(simpleIff W _).mpr ((hh b).mp hb), b.property⟩
    · rintro ⟨ha, ha'⟩
      exact ⟨⟨a, ha'⟩, (hh _).mpr ((simpleIff W _).mp ha), rfl⟩
  · intro a
    obtain ⟨b, rfl⟩ := E.surjective a
    change (E (δ (E.symm (E b)))).val = _
    rw [E.symm_apply_apply]
    exact hu b.val
  · intro h1
    exact hne (orderOf_eq_one_iff.mp (hv.symm.trans (orderOf_eq_one_iff.mpr h1)))
  · rw [hv]
    exact shapeCongr E (fun a b => (hpair a.val b.val).symm) hshape

/-- Test the lifted characters against the full family of first coroots.
The resulting rows coincide with distinct simple rows of the first datum. -/
private theorem rankCopies (w : W.Realized) {R : Reduction i} (C : Copies T R)
    (l : Fin R.copies → component i → S)
    (hl : ∀ d j, ∃ n : ℕ, (W.twist ^ n) (W.ambient (C.index d j)) = (l d j).val) :
    R.copies * Nat.card (component i) ≤ Module.finrank ℤ (W.lattice S) := by
  classical
  let : Fintype G.datum.I := Fintype.ofFinite _
  let : Fintype (component i) := Fintype.ofFinite _
  let : Finite W.frame.T.OrbitRoot := Finite.of_equiv _ W.index
  let : Module.Finite ℤ (W.lattice S) := Module.Finite.span_of_finite ℤ ((Set.toFinite S).image _)
  let K := Fin R.copies × ↥(component i)
  let v (x : K) : W.lattice S := ⟨(l x.1 x.2).val.toRoot.restricted,
    Submodule.subset_span ⟨_, (l x.1 x.2).property, rfl⟩⟩
  let y (j : G.datum.I) : W.lattice S →ₗ[ℤ] ℤ :=
    ((latticePairing (geometric W.frame.T.Usc)).flip (W.ambient (T.τ.symm j)).prePair.2).comp
      (W.lattice S).subtype
  let e (x : K) := T.τ (C.index x.1 x.2)
  have hpair (x : K) (j : G.datum.I) : y j (v x) = G.datum.datum.pairing (e x) j := by
    obtain ⟨k, rfl⟩ := T.τ.surjective j
    change latticePairing _ (l x.1 x.2).val.toRoot.restricted
      (W.ambient (T.τ.symm (T.τ k))).prePair.2 = G.datum.datum.pairing (T.τ (C.index x.1 x.2)) (T.τ k)
    obtain ⟨n, hn⟩ := hl x.1 x.2
    rw [← hn, restrictPow, T.τ.symm_apply_apply, w.left_pairing]; rfl
  have hi := independentOfPairings G.datum.base e (T.τ.injective.comp C.distinct)
    (fun x => (T.simple _).mp (C.simple x.1 x.2)) v y hpair
  simpa only [K, Fintype.card_prod, Fintype.card_fin, Nat.card_eq_fintype_card] using
    hi.fintype_card_le_finrank

@[instance_reducible] private def cycleAction (H : W.Partition) : MulAction (DescentStrict.Gal F) W.cycles where
  smul σ c := ⟨_, H.stable σ _ c.property⟩
  one_smul c := by
    apply Subtype.ext
    change W.gal 1 '' c.val = c.val
    simp
  mul_smul σ τ c := by
    apply Subtype.ext
    change W.gal (σ * τ) '' c.val = W.gal σ '' (W.gal τ '' c.val)
    rw [map_mul, Set.image_image]
    rfl

private theorem sweepEq (H : W.Partition) (h : W.IsFactor S) (hp : W.factorPeriod S = 1) :
    W.sweep S = S := by
  apply Set.Subset.antisymm
  · intro a ha
    obtain ⟨b, hb, hab⟩ := ha
    let : Finite W.frame.T.OrbitRoot := Finite.of_equiv _ W.index
    obtain ⟨n, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hab
    exact ((H.period S h n).mpr (by rw [hp]; exact one_dvd _)) ▸ Set.mem_image_of_mem (W.twist ^ n) hb
  · exact fun _ ha => ⟨_, ha, Equiv.Perm.SameCycle.rfl⟩

private theorem assemble (w : W.Realized) (H : W.Partition) (h : W.IsFactor S)
    (hi : W.ambient i.val ∈ S) (D : FactorData W S) : ∃ Z : Cycle W i, Z.Valid := by
  classical
  let : Finite W.cycles := H.finite
  let : Fintype W.cycles := Fintype.ofFinite _
  let : MulAction (DescentStrict.Gal F) W.cycles := cycleAction H
  let R : Reduction i := {
    Ω := W.cycles
    mass := fun c => W.mass c.val
    positive := fun c => H.positive _ c.property
    invariant := fun σ c => H.invariant σ _ c.property
    cycle := ⟨_, S, h, rfl⟩
    host := D.host
    period := W.factorPeriod S
    period_pos := H.period_pos S h
    weight := (H.weight S h).trans (congrArg (W.factorPeriod S * ·) D.mass)
    respects := fun _ hσ => MulAction.mem_stabilizer_iff.mpr (Subtype.ext (fixerSweep w H h hi hσ)) }
  have total : R.total = W.mass W.reduced := H.total
  have full (he : R.total = A.X.dimSC) : W.reduced = Set.univ := H.exhaust (total.symm.trans he)
  obtain ⟨C⟩ := ((descentCopies T i).2 R).2
  have lift (d : Fin R.copies) (j : component i) :
      ∃ a : S, ∃ n : ℕ, (W.twist ^ n) (W.ambient (C.index d j)) = a.val := by
    let σ := (C.σ d).val
    have he : W.gal σ '' W.sweep S = W.sweep S :=
      congrArg (fun c : W.cycles => c.val) (MulAction.mem_stabilizer_iff.mp (C.σ d).property)
    have hy : W.gal σ (W.ambient j.val.val) ∈ W.sweep S :=
      he ▸ Set.mem_image_of_mem (W.gal σ) (compSweep w h hi j.property)
    have hm : W.ambient (C.index d j) ∈ W.sweep S :=
      intoSweep hy (Equiv.Perm.SameCycle.symm (w.gal_left σ j.val.val))
    obtain ⟨n, hn⟩ := toFactor hm
    exact ⟨⟨_, hn⟩, n, rfl⟩
  choose l hl using lift
  have hpre (d j) : (l d j).val.prePair = (W.ambient (C.index d j)).prePair := by
    obtain ⟨n, hn⟩ := hl d j
    rw [← hn, prePow]
  let Z : Cycle W i := ⟨R, fun c => c.val, S, D.base, D.u, D.v, D.Q, D.t, C, l⟩
  refine ⟨Z, ⟨?_, H.partition, fun _ _ => rfl, fun _ => rfl, total, total.le.trans H.budget,
    full, h, rfl, H.period S h, D.dim, D.red, D.lm, D.root, D.coroot, D.pair, D.basis, D.simple,
    D.turn, D.based, ?_, D.nontrivial, D.order, D.shape, returnLength H h D.turn, H.generated S h,
    ?_, ?_, ?_, ?_, ?_, ?_, rankCopies w C l hl, ?_, ?_⟩⟩
  · exact ⟨fun c _ => c.property, fun _ _ _ _ he => Subtype.ext he,
      fun c hc => ⟨⟨_, hc⟩, Set.mem_univ _, rfl⟩⟩
  · intro a b
    change W.cartan (D.u a).val (D.u b).val = _
    rw [D.turn, D.turn, cartanPow]
  · rintro a ⟨j, n, hn⟩
    exact intoSweep (compSweep w h hi j.property) ⟨n, hn⟩
  · rintro j ⟨b, hb, hj⟩
    exact edgeSweep w h (mt B.datum.datum.pairing_eq_zero_iff'.mpr hj) (compSweep w h hi hb)
  · intro d j
    obtain ⟨n, hn⟩ := hl d j
    exact hn ▸ activePow W n _ (w.active (C.index d j))
  · intro d j
    obtain ⟨n, hn⟩ := hl d j
    exact ⟨↑n, by rw [zpow_natCast]; exact hn⟩
  · intro d j
    change scales T i j = ((W.factorPeriod S * Function.minimalPeriod D.u (l d j) : ℕ) : ℚ) *
      (W.partner (C.index d j)).toRoot.scale
    have hc : T.b (C.index d j) = scales T i j := C.scale d j
    obtain ⟨n, hn⟩ := hl d j
    rw [← hc, w.scale, ← returnLength H h D.turn, ← hn, perPow]
  · intro d e j k
    apply Eq.trans (w.left_pairing (C.index d j) (C.index e k))
    rw [← hpre d j, ← hpre e k]
    exact returnPair H h D.turn _ _
  · intro k hk σ
    change R.Saturated k A.X.dimSC at hk
    have hs := sweepEq H h hk.2.2.1
    change σ ∈ fixer i ↔ W.gal σ '' S = S
    rw [hk.2.2.2.1, MulAction.mem_stabilizer_iff]
    change σ • R.cycle = R.cycle ↔ _
    rw [← Subtype.val_injective.eq_iff]
    change W.gal σ '' W.sweep S = W.sweep S ↔ _
    rw [hs]
  · intro k hk a
    change R.Saturated k A.X.dimSC at hk
    have ha : a ∈ W.reduced := by rw [full hk.1]; exact Set.mem_univ _
    obtain ⟨c, hc, _⟩ := (H.partition a).mp ha
    obtain ⟨σ, he⟩ := MulAction.mem_orbit_iff.mp (hk.2.1 c)
    have he' : W.gal σ '' W.sweep S = c.val := congrArg (fun u : W.cycles => u.val) he
    rw [sweepEq H h hk.2.2.1] at he'
    exact ⟨σ, he'.symm ▸ hc⟩

end CycleConstruction

open CycleConstruction

/-- The absolute first return and the relative copies in the centralizer reduction. -/
theorem descentCycles : DescentCyclesStatement := by
  intro F _ _ V A P p G B T W w i k hk hc
  have H := descentPartition W w
  let S := {b | Relation.ReflTransGen
    (fun r s => r ∈ W.reduced ∧ s ∈ W.reduced ∧ W.cartan r s ≠ 0) (W.ambient i.val) b}
  have h : W.IsFactor S := ⟨_, firstReduced (w.active i.val), rfl⟩
  have hi : W.ambient i.val ∈ S := Relation.ReflTransGen.refl
  obtain ⟨D⟩ := classify w H h (nontrivialReturn w H h hi hk hc)
  exact assemble w H h hi D

end Langlands.Stabilization.Descent
