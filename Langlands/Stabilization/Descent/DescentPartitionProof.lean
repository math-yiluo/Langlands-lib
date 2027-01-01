import Langlands.Stabilization.Descent.DescentPartition

/-! # Absolute components and their twist cycles in the centralizer reduction -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open Global GroupScheme GeometricCoefficients StableParameters TwistedElliptic GeometricRoot
open Endoscopy.Nonstandard Nonstandard EndoscopicTorus
open DescentGeometry

namespace DescentGeometry.Row

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
  {P : A.Parameters} {p : Pair P.source} {G B : Pinned F} {T : Triple G B}
  (W : Row P p T)

local notation "Ω" => W.frame.T.OrbitRoot
local notation "X" => Ch W.frame.T.R.T
local notation "U" => Ch W.frame.T.Usc

private theorem finRoots : Finite Ω := Finite.of_equiv _ W.index
attribute [local instance] finRoots

private def absolute (S : Set Ω) : Submodule ℤ X :=
  Submodule.span ℤ ((fun a : Ω => a.α) '' S)

private def ev : X →ₗ[ℤ] Ω → ℤ :=
  LinearMap.pi fun b => W.geom.P.toLinearMap.flip (W.geom.P.coroot (W.index.symm b))

private def test : U →ₗ[ℤ] Ω → ℤ :=
  LinearMap.pi fun b => (latticePairing (geometric W.frame.T.Usc)).flip b.normCoroot

private theorem idx_twist (a : Ω) : W.index.symm (W.twist a) = W.geom.twist.σ (W.index.symm a) :=
  W.index.symm_apply_apply _

private theorem idx_pow (a : Ω) (n : ℕ) :
    W.index.symm ((W.twist ^ n) a) = (W.geom.twist.σ ^ n) (W.index.symm a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      idx_twist, ih]

private theorem root_idx (a : Ω) : W.geom.P.root (W.index.symm a) = a.α :=
  W.geom.root_idx _

private theorem cartan_eq (a b : Ω) : W.cartan a b = W.geom.P.pairing (W.index.symm a)
    (W.index.symm b) := by
  change _ = W.geom.P.toLinearMap (W.geom.P.root _) (W.geom.P.coroot (W.geom.idx b.toRoot))
  rw [root_idx, W.geom.coroot_idx, W.geom.toLinearMap_eq]
  rfl

private theorem ev_root (a b : Ω) : W.ev a.α b = W.cartan a b := by
  rw [cartan_eq, ← W.root_idx a]; rfl

private theorem cartan_zero (a b : Ω) : W.cartan a b = 0 ↔ W.cartan b a = 0 := by
  rw [cartan_eq, cartan_eq]
  exact W.geom.P.pairing_eq_zero_iff'

private theorem cartan_pow (a b : Ω) (n : ℕ) :
    W.cartan ((W.twist ^ n) a) ((W.twist ^ n) b) = W.cartan a b := by
  rw [cartan_eq, cartan_eq, idx_pow, idx_pow]
  exact W.geom.twist.pairing_σ n _ _

private theorem ev_zero {S : Set Ω} {x : X} (hx : x ∈ W.absolute S)
    (he : ∀ b ∈ S, W.ev x b = 0) : x = 0 := by
  have hle : W.absolute S ≤ W.geom.P.rootSpan ℤ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, _, rfl⟩
    exact Submodule.subset_span ⟨_, W.root_idx b⟩
  apply W.geom.P.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero (hle hx)
  have hker : W.absolute S ≤ LinearMap.ker (W.geom.P.RootForm x) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, hb, rfl⟩
    change W.geom.P.RootForm x b.α = 0
    rw [← W.root_idx b]
    have h := RootOrbit.Twist.pairing_mul_rootForm (P := W.geom.P) x (W.index.symm b)
    have hz : W.geom.P.toLinearMap x (W.geom.P.coroot (W.index.symm b)) = 0 := he b hb
    rw [hz, zero_mul] at h
    omega
  exact hker hx

private def restrictCh : X →ₗ[ℤ] U := AddMonoidHom.toIntLinearMap
  { toFun := resCh (T := W.frame.T)
    map_zero' := by simp [resCh]
    map_add' := resCh_add }

private theorem test_res (y : X) (b : Ω) :
    W.test (W.restrictCh y) b = W.geom.P.toLinearMap y (W.geom.twist.Nc (W.index.symm b)) := by
  change latticePairing _ (resCh y) b.normCoroot = _
  rw [pairing_resCh, W.geom.toLinearMap_eq]
  exact congrArg (latticePairing _ y) (W.geom.Nc_eq _ b.norms)

private theorem test_root (a b : Ω) : W.test a.toRoot.restricted b =
    ∑ i ∈ Finset.range b.toRoot.period, W.cartan a ((W.twist ^ i) b) := by
  rw [W.geom.period_eq]
  change W.test (W.restrictCh a.α) b = _
  rw [test_res, RootOrbit.Twist.Nc, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cartan_eq, idx_pow, ← W.root_idx a]; rfl

private theorem restrict_pow (a : Ω) (n : ℕ) :
    ((W.twist ^ n) a).toRoot.restricted = a.toRoot.restricted := by
  change resCh (T := W.frame.T) ((W.twist ^ n) a).α = resCh a.α
  rw [← W.root_idx, ← W.root_idx a, idx_pow]
  exact W.geom.resCh_pow _ _

private theorem first_pow (a : Ω) (n : ℕ) : (W.twist ^ n) a ∈ W.first ↔ a ∈ W.first := by
  have he : ((W.twist ^ n) a).normRoot = a.normRoot := by
    apply W.frame.T.norm_comp_injective
    refine Eq.trans ((W.twist ^ n) a).norms.1 (Eq.trans ?_ a.norms.1.symm)
    rw [W.geom.rootSum_eq, W.geom.rootSum_eq]
    change W.geom.twist.N (W.index.symm ((W.twist ^ n) a)) = W.geom.twist.N (W.index.symm a)
    rw [idx_pow, W.geom.twist.N_pow]
  change ((W.twist ^ n) a).active W.pair.mu ↔ a.active W.pair.mu
  have hl : ((W.twist ^ n) a).toRoot.Long ↔ a.toRoot.Long := by
    unfold Root.Long
    rw [W.restrict_pow]
  unfold OrbitRoot.active
  rw [he]
  by_cases h : a.toRoot.Long
  · rw [ite_eq_left h, ite_eq_left (hl.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (mt hl.mp h)]

private theorem lift_span {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →ₗ[ℤ] N) (d : M ≃ₗ[ℤ] M) (L : Submodule ℤ M) (Z : Set N)
    (h : ∀ x ∈ Z, ∃ (n : ℕ) (y : M), n ≠ 0 ∧ y ∈ L ∧ d y = y ∧ f y = n • x)
    {x : N} (hx : x ∈ Submodule.span ℤ Z) :
    ∃ (n : ℕ) (y : M), n ≠ 0 ∧ y ∈ L ∧ d y = y ∧ f y = n • x := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact ⟨1, 0, one_ne_zero, Submodule.zero_mem _, map_zero _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, a, hm, ha, hta, hra⟩ := hx
    obtain ⟨n, b, hn, hb, htb, hrb⟩ := hy
    refine ⟨m * n, n • a + m • b, mul_ne_zero hm hn,
      Submodule.add_mem _ (nsmul_mem ha n) (nsmul_mem hb m), ?_, ?_⟩
    · rw [map_add, map_nsmul, map_nsmul, hta, htb]
    · rw [map_add, map_nsmul, map_nsmul, hra, hrb, smul_add, ← mul_smul, ← mul_smul, mul_comm n]
  | smul k x _ hx =>
    obtain ⟨n, a, hn, ha, hta, hra⟩ := hx
    refine ⟨n, k • a, hn, Submodule.smul_mem _ _ ha, by rw [map_smul, hta], ?_⟩
    rw [map_smul, hra, smul_comm]

/-- On a twist-stable set a positive multiple of each restricted character
in the lattice lifts to a fixed vector in the absolute span. -/
private theorem fixed_lift {S : Set Ω} (hs : ∀ b ∈ S, ∀ n : ℕ, (W.twist ^ n) b ∈ S)
    {x : U} (hx : x ∈ W.lattice S) : ∃ (n : ℕ) (y : X), n ≠ 0 ∧ y ∈ W.absolute S ∧
      W.geom.twist.θ y = y ∧ W.restrictCh y = n • x := by
  refine lift_span W.restrictCh W.geom.twist.θ (W.absolute S) _ ?_ hx
  rintro _ ⟨a, ha, rfl⟩

  let j := W.index.symm a
  refine ⟨W.geom.twist.per j, W.geom.twist.N j, (W.geom.twist.per_pos j).ne', ?_,
    W.geom.twist.θ_N j, ?_⟩
  · refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨_, hs a ha i, ?_⟩
    exact (W.root_idx _).symm.trans (congrArg W.geom.P.root (W.idx_pow a i))
  · rw [RootOrbit.Twist.N, map_sum]
    have h (i : ℕ) : W.restrictCh (W.geom.P.root ((W.geom.twist.σ ^ i) j)) =
        a.toRoot.restricted := by
      rw [show (W.geom.twist.σ ^ i) j = _ from (W.idx_pow a i).symm, root_idx]
      exact W.restrict_pow a i
    simp only [h, Finset.sum_const, Finset.card_range]

private theorem test_zero {S : Set Ω} (hs : ∀ b ∈ S, ∀ n : ℕ, (W.twist ^ n) b ∈ S)
    {x : U} (hx : x ∈ W.lattice S) (he : ∀ b ∈ S, W.test x b = 0) : x = 0 := by
  obtain ⟨n, y, hn, hy, hθ, hr⟩ := W.fixed_lift hs hx
  have hz : y = 0 := by
    apply W.ev_zero hy
    intro b hb
    have h : W.test (W.restrictCh y) b = 0 := by rw [hr, map_nsmul, Pi.smul_apply, he b hb, smul_zero]
    rw [test_res, RootOrbit.Twist.Nc, map_sum] at h
    simp only [W.geom.twist.pairing_fixed' _ _ hθ, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (Int.ofNat_ne_zero.mpr (W.geom.twist.per_pos _).ne')
  have hT : IsSplitTorus (geometric W.frame.T.Usc).toGrp :=
    toriAreSplit_of_isSepClosed (AlgebraicClosure F) _ W.frame.T.torusUsc.baseChange
  have : Module.Free ℤ U := (TorusSurjectionIsogenySection.characterLattice_free_finite hT).1
  have : HasUniqueDiv U := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
  apply nsmul_right_injective hn
  change n • x = n • (0 : U)
  rw [← hr, hz, map_zero, smul_zero]

private theorem perm_span {M I : Type*} [AddCommGroup M] (f : M →ₗ[ℤ] I → ℤ) (v : I → M)
    (e : Equiv.Perm I) (he : ∀ a b, f (v (e a)) (e b) = f (v a) b) (S : Set I) :
    (Submodule.span ℤ (v '' (e '' S))).map
      (LinearMap.pi fun b => (LinearMap.proj (e b)).comp f) =
      (Submodule.span ℤ (v '' S)).map f := by
  rw [Submodule.map_span, Submodule.map_span, Set.image_image, Set.image_image, Set.image_image]
  congr 2
  funext a b
  exact he a b

private theorem mass_perm (e : Equiv.Perm Ω) (he : ∀ a b, W.cartan (e a) (e b) = W.cartan a b)
    (S : Set Ω) : W.mass (e '' S) = W.mass S := by
  have hr (d : Equiv.Perm Ω) (C : Set Ω) :
      Module.finrank ℤ ((W.absolute C).map
        (LinearMap.pi fun b => (LinearMap.proj (d b)).comp W.ev)) =
      Module.finrank ℤ (W.absolute C) := by
    rw [← LinearMap.range_domRestrict]
    apply LinearMap.finrank_range_of_inj
    intro x y h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply W.ev_zero ((W.absolute C).sub_mem x.property y.property)
    intro b _
    obtain ⟨a, rfl⟩ := d.surjective b
    rw [map_sub, Pi.sub_apply, sub_eq_zero]
    exact congrFun h a
  unfold mass
  rw [Nat.card_image_of_injective e.injective]
  congr 1
  change Module.finrank ℤ (W.absolute _) = Module.finrank ℤ (W.absolute _)
  rw [← hr e, ← hr 1 S]
  apply congrArg (fun L : Submodule ℤ (Ω → ℤ) => Module.finrank ℤ L)
  refine perm_span W.ev (fun a => a.α) e (fun a b => ?_) S
  exact (W.ev_root _ _).trans ((he _ _).trans (W.ev_root _ _).symm)

private theorem commute_pow (h : W.Realized) (σ : DescentStrict.Gal F) (b : Ω) (n : ℕ) :
    W.gal σ ((W.twist ^ n) b) = (W.twist ^ n) (W.gal σ b) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h.commute, ih]

private theorem root_period (a : Ω) : a.toRoot.period = Function.minimalPeriod W.twist a := by
  rw [W.geom.period_eq]
  exact minimalPeriod_of_semiconj W.index.symm.injective (W.idx_twist) a

private theorem gal_test (h : W.Realized) (σ : DescentStrict.Gal F) (a b : Ω) :
    W.test (W.gal σ a).toRoot.restricted (W.gal σ b) = W.test a.toRoot.restricted b := by
  rw [test_root, test_root, root_period, root_period,
    minimalPeriod_of_semiconj (W.gal σ).injective (h.commute σ) b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← W.commute_pow h, h.gal_cartan]

private theorem lat_mono {S C : Set Ω} (h : S ⊆ C) : W.lattice S ≤ W.lattice C :=
  Submodule.span_mono (Set.image_mono h)

private theorem lat_mem {S : Set Ω} {a : Ω} (h : a ∈ S) : a.toRoot.restricted ∈ W.lattice S :=
  Submodule.subset_span ⟨a, h, rfl⟩

private theorem gal_reduced_of (h : W.Realized) (σ : DescentStrict.Gal F) (a : Ω)
    (ha : a ∈ W.reduced) : W.gal σ a ∈ W.reduced := by
  let v (a : Ω) := a.toRoot.restricted
  have hp := perm_span W.test v (W.gal σ) (W.gal_test h σ) W.first
  have hm : W.test (v a) ∈ (W.lattice W.first).map W.test := ⟨_, ha, rfl⟩
  unfold lattice at hm
  rw [← hp] at hm
  obtain ⟨x, hx, he⟩ := hm
  have hx' := W.lat_mono (show W.gal σ '' W.first ⊆ W.first from
    Set.image_subset_iff.mpr fun b hb => (h.gal_first σ b).mpr hb) hx
  have eq : (W.gal σ a).toRoot.restricted - x = 0 := by
    apply W.test_zero (S := Set.univ) (fun _ _ _ => trivial)
      (Submodule.sub_mem _ (W.lat_mem (Set.mem_univ _)) (W.lat_mono (Set.subset_univ _) hx'))
    intro b _
    obtain ⟨c, rfl⟩ := (W.gal σ).surjective b
    rw [map_sub, Pi.sub_apply, sub_eq_zero, W.gal_test h]
    exact (congrFun he c).symm
  change (W.gal σ a).toRoot.restricted ∈ W.lattice W.first
  rw [sub_eq_zero.mp eq]
  exact hx'

private theorem gal_reduced (h : W.Realized) (σ : DescentStrict.Gal F) (a : Ω) :
    W.gal σ a ∈ W.reduced ↔ a ∈ W.reduced := by
  refine ⟨fun ha => ?_, W.gal_reduced_of h σ a⟩
  have h' := W.gal_reduced_of h σ⁻¹ _ ha
  rwa [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply] at h'

/-! ## Factors and sweeps -/

private def edge (a b : Ω) : Prop := a ∈ W.reduced ∧ b ∈ W.reduced ∧ W.cartan a b ≠ 0

private def block (a : Ω) : Set Ω := {b | Relation.ReflTransGen W.edge a b}

private theorem block_eq {a b : Ω} (hab : b ∈ W.block a) : W.block a = W.block b := by
  change Relation.ReflTransGen W.edge a b at hab
  have hba : Relation.ReflTransGen W.edge b a := by
    induction hab with
    | refl => exact .refl
    | tail h e ih => exact .head ⟨e.2.1, e.1, mt (W.cartan_zero _ _).mp e.2.2⟩ ih
  exact Set.ext fun c => ⟨fun h => hba.trans h, fun h => hab.trans h⟩

private theorem factor_overlap {S D : Set Ω} {a : Ω} (hs : W.IsFactor S) (hd : W.IsFactor D)
    (ha : a ∈ S) (hb : a ∈ D) : S = D := by
  obtain ⟨b, _, rfl⟩ := hs
  obtain ⟨c, _, rfl⟩ := hd
  exact (W.block_eq (a := b) (b := a) ha).trans (W.block_eq (a := c) (b := a) hb).symm

private theorem factor_sub {S : Set Ω} (hs : W.IsFactor S) : S ⊆ W.reduced := by
  obtain ⟨a, ha, rfl⟩ := hs
  intro b hb
  change Relation.ReflTransGen W.edge a b at hb
  rcases hb.cases_tail with rfl | ⟨_, _, e⟩
  · exact ha
  · exact e.2.1

private theorem factor_closed {S : Set Ω} (hs : W.IsFactor S) {a b : Ω}
    (ha : a ∈ S) (hb : b ∈ W.reduced) (h : W.cartan a b ≠ 0) : b ∈ S := by
  have har := W.factor_sub hs ha
  obtain ⟨c, _, rfl⟩ := hs
  exact Relation.ReflTransGen.tail ha ⟨har, hb, h⟩

private theorem factor_perm (e : Equiv.Perm Ω) (hr : ∀ a, e a ∈ W.reduced ↔ a ∈ W.reduced)
    (hc : ∀ a b, W.cartan (e a) (e b) = W.cartan a b)
    {S : Set Ω} (hs : W.IsFactor S) : W.IsFactor (e '' S) := by
  have he (a b : Ω) : W.edge (e a) (e b) ↔ W.edge a b := by simp only [edge, hr, hc]
  obtain ⟨a, ha, rfl⟩ := hs
  refine ⟨e a, (hr a).mpr ha, ?_⟩
  change e '' W.block a = W.block (e a)
  ext b
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact Relation.ReflTransGen.lift (r := W.edge) (p := W.edge) e
      (fun i j => (he i j).mpr) a b hb
  · intro hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    have hi (i j : Ω) (h : W.edge i j) : W.edge (e.symm i) (e.symm j) := by
      apply (he _ _).mp
      rwa [e.apply_symm_apply, e.apply_symm_apply]
    have h : Relation.ReflTransGen W.edge (e.symm (e a)) (e.symm b) :=
      Relation.ReflTransGen.lift (r := W.edge) (p := W.edge) e.symm hi (e a) b hb
    rw [e.symm_apply_apply] at h
    exact h

private theorem factor_pow {S : Set Ω} (hs : W.IsFactor S) (n : ℕ) :
    W.IsFactor ((W.twist ^ n) '' S) := by
  apply W.factor_perm _ _ (fun a b => W.cartan_pow a b n) hs
  intro a
  change ((W.twist ^ n) a).toRoot.restricted ∈ W.lattice W.first ↔
    a.toRoot.restricted ∈ W.lattice W.first
  rw [W.restrict_pow]

private theorem factor_gal (h : W.Realized) (σ : DescentStrict.Gal F) (S : Set Ω)
    (hs : W.IsFactor S) : W.IsFactor (W.gal σ '' S) :=
  W.factor_perm _ (W.gal_reduced h σ) (h.gal_cartan σ) hs

private theorem sweep_iff {S : Set Ω} {a : Ω} :
    a ∈ W.sweep S ↔ ∃ n : ℕ, a ∈ (W.twist ^ n) '' S := by
  constructor
  · rintro ⟨b, hb, n, rfl⟩
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr
      (show W.twist ^ n ∈ Subgroup.zpowers W.twist from ⟨n, rfl⟩))
    exact ⟨k, b, hb, by rw [hk]⟩
  · rintro ⟨n, b, hb, rfl⟩
    exact ⟨b, hb, n, by rw [zpow_natCast]⟩

private theorem sub_sweep (S : Set Ω) : S ⊆ W.sweep S := fun a ha =>
  ⟨a, ha, 0, by rw [zpow_zero, Equiv.Perm.one_apply]⟩

private theorem sweep_pow (S : Set Ω) (n : ℕ) : W.sweep ((W.twist ^ n) '' S) = W.sweep S := by
  ext a
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, k, rfl⟩
    exact ⟨b, hb, k + n, by rw [zpow_add, zpow_natCast, Equiv.Perm.mul_apply]⟩
  · rintro ⟨b, hb, k, rfl⟩
    refine ⟨_, ⟨b, hb, rfl⟩, k - n, ?_⟩
    rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, sub_add_cancel]

private theorem cycle_sub {C : Set Ω} (hc : C ∈ W.cycles) : C ⊆ W.reduced := by
  obtain ⟨S, hs, rfl⟩ := hc
  intro a ha
  obtain ⟨n, hn⟩ := W.sweep_iff.mp ha
  exact W.factor_sub (W.factor_pow hs n) hn

private theorem cycle_pow {C : Set Ω} (hc : C ∈ W.cycles) (a : Ω) (ha : a ∈ C) (n : ℕ) :
    (W.twist ^ n) a ∈ C := by
  obtain ⟨S, _, rfl⟩ := hc
  obtain ⟨b, hb, k, rfl⟩ := ha
  exact ⟨b, hb, n + k, by rw [zpow_add, zpow_natCast, Equiv.Perm.mul_apply]⟩

private theorem cycle_closed {C : Set Ω} (hc : C ∈ W.cycles) {a b : Ω}
    (ha : a ∈ C) (hb : b ∈ W.reduced) (h : W.cartan a b ≠ 0) : b ∈ C := by
  obtain ⟨S, hs, rfl⟩ := hc
  obtain ⟨n, hn⟩ := W.sweep_iff.mp ha
  exact W.sweep_iff.mpr ⟨n, W.factor_closed (W.factor_pow hs n) hn hb h⟩

private theorem cycle_overlap {C D : Set Ω} {a : Ω} (hc : C ∈ W.cycles) (hd : D ∈ W.cycles)
    (ha : a ∈ C) (hb : a ∈ D) : C = D := by
  obtain ⟨S, hs, rfl⟩ := hc
  obtain ⟨R, hr, rfl⟩ := hd
  obtain ⟨m, hm⟩ := W.sweep_iff.mp ha
  obtain ⟨n, hn⟩ := W.sweep_iff.mp hb
  rw [← W.sweep_pow S m, W.factor_overlap (W.factor_pow hs m) (W.factor_pow hr n) hm hn,
    W.sweep_pow]

private theorem cycle_partition (a : Ω) : a ∈ W.reduced ↔ ∃! C : W.cycles, a ∈ C.val := by
  constructor
  · intro ha
    have hs : W.IsFactor (W.block a) := ⟨a, ha, rfl⟩
    have hc : W.sweep (W.block a) ∈ W.cycles := ⟨_, hs, rfl⟩
    have hm : a ∈ W.sweep (W.block a) := W.sub_sweep _ Relation.ReflTransGen.refl
    exact ⟨⟨_, hc⟩, hm, fun D hd => Subtype.ext (W.cycle_overlap D.property hc hd hm)⟩
  · rintro ⟨C, ha, _⟩
    exact W.cycle_sub C.property ha

private theorem cycle_gal (h : W.Realized) (σ : DescentStrict.Gal F) (C : Set Ω)
    (hc : C ∈ W.cycles) : W.gal σ '' C ∈ W.cycles := by
  obtain ⟨S, hs, rfl⟩ := hc
  refine ⟨_, W.factor_gal h σ S hs, ?_⟩
  ext a
  constructor
  · intro ha
    obtain ⟨n, _, ⟨b, hb, rfl⟩, rfl⟩ := W.sweep_iff.mp ha
    exact ⟨_, W.sweep_iff.mpr ⟨n, b, hb, rfl⟩, W.commute_pow h σ b n⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨n, b, hb, rfl⟩ := W.sweep_iff.mp ha
    exact W.sweep_iff.mpr ⟨n, _, ⟨b, hb, rfl⟩, (W.commute_pow h σ b n).symm⟩

/-! ## Integral generation -/

private theorem generated (S : Set Ω) (hs : W.IsFactor S) :
    W.lattice (W.first ∩ S) = W.lattice S := by
  let C := W.sweep S
  have hc : C ∈ W.cycles := ⟨S, hs, rfl⟩
  have hsc : S ⊆ C := W.sub_sweep S
  have hsplit : W.lattice W.first ≤ W.lattice (W.first ∩ S) ⊔ W.lattice (W.first \ C) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    by_cases hm : a ∈ C
    · obtain ⟨n, b, hb, rfl⟩ := W.sweep_iff.mp hm
      apply Submodule.mem_sup_left
      change ((W.twist ^ n) b).toRoot.restricted ∈ W.lattice (W.first ∩ S)
      rw [W.restrict_pow]
      exact W.lat_mem ⟨(W.first_pow b n).mp ha, hb⟩
    · exact Submodule.mem_sup_right (W.lat_mem ⟨ha, hm⟩)
  refine le_antisymm (W.lat_mono Set.inter_subset_right) (Submodule.span_le.mpr ?_)
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp (hsplit (W.factor_sub hs ha))
  have hxc := W.lat_mono (Set.inter_subset_right.trans hsc) hx
  have hyc : y ∈ W.lattice C := by
    rw [eq_sub_of_add_eq' he]
    exact Submodule.sub_mem _ (W.lat_mem (hsc ha)) hxc
  have hz : y = 0 := by
    apply W.test_zero (W.cycle_pow hc) hyc
    intro b hb
    have hker : W.lattice (W.first \ C) ≤ LinearMap.ker ((LinearMap.proj b).comp W.test) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨d, hd, rfl⟩
      change W.test d.toRoot.restricted b = 0
      rw [W.test_root]
      refine Finset.sum_eq_zero fun i _ => ?_
      apply (W.cartan_zero _ _).mpr
      by_contra h
      exact hd.2 (W.cycle_closed hc (W.cycle_pow hc b hb i) (W.lat_mem hd.1) h)
    exact hker hy
  rw [hz, add_zero] at he
  change a.toRoot.restricted ∈ W.lattice (W.first ∩ S)
  rw [← he]
  exact hx

/-! ## Additivity of mass -/

private theorem abs_finite (S : Set Ω) : Module.Finite ℤ (W.absolute S) :=
  Module.Finite.span_of_finite ℤ ((Set.toFinite S).image _)

private theorem mass_union {S D : Set Ω} (h : ∀ a ∈ S, ∀ b ∈ D, W.cartan a b = 0) :
    W.mass (S ∪ D) = W.mass S + W.mass D := by
  have hd : Disjoint S D := by
    refine Set.disjoint_left.mpr fun a ha hb => ?_
    have he := h a ha a hb
    rw [cartan_eq, RootPairing.pairing_same] at he
    exact two_ne_zero he
  have hd' : Disjoint (W.absolute S) (W.absolute D) := by
    refine Submodule.disjoint_def.mpr fun x hx hy => W.ev_zero hy fun b hb => ?_
    have hker : W.absolute S ≤ LinearMap.ker ((LinearMap.proj b).comp W.ev) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, ha, rfl⟩
      exact (W.ev_root a b).trans (h a ha b hb)
    exact hker hx
  have hr := Submodule.rank_sup_add_rank_inf_eq (W.absolute S) (W.absolute D)
  rw [hd'.eq_bot, rank_bot, add_zero] at hr
  have hf := W.abs_finite S
  have hg := W.abs_finite D
  have hfin : Module.finrank ℤ (W.absolute (S ∪ D)) =
      Module.finrank ℤ (W.absolute S) + Module.finrank ℤ (W.absolute D) := by
    have hu : W.absolute (S ∪ D) = W.absolute S ⊔ W.absolute D := by
      rw [absolute, Set.image_union, Submodule.span_union]; rfl
    rw [hu, Module.finrank, hr, Cardinal.toNat_add (Module.rank_lt_aleph0 _ _)
      (Module.rank_lt_aleph0 _ _)]
    rfl
  change (S ∪ D).ncard + Module.finrank ℤ (W.absolute (S ∪ D)) =
    (S.ncard + Module.finrank ℤ (W.absolute S)) + (D.ncard + Module.finrank ℤ (W.absolute D))
  rw [Set.ncard_union_eq hd, hfin]
  omega

private theorem mass_sum {I : Type} [Fintype I] (s : I → Set Ω)
    (h : ∀ i j, i ≠ j → ∀ a ∈ s i, ∀ b ∈ s j, W.cartan a b = 0) :
    (∑ i, W.mass (s i)) = W.mass (⋃ i, s i) := by
  classical
  have aux (t : Finset I) : (∑ i ∈ t, W.mass (s i)) = W.mass (⋃ i ∈ (t : Set I), s i) := by
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Set.biUnion_empty, Finset.sum_empty, mass, Set.image_empty,
        Submodule.span_empty, finrank_bot, Nat.card_coe_set_eq, Set.ncard_empty, zero_add]
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi, ih, Finset.coe_insert, Set.biUnion_insert]
      symm
      apply W.mass_union
      intro a ha b hb
      obtain ⟨j, hj, hb⟩ := Set.mem_iUnion₂.mp hb
      exact h i j (fun e => hi (e.symm ▸ hj)) a ha b hb
  simpa only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true] using aux Finset.univ

private theorem mass_total [Fintype W.cycles] :
    (∑ C : W.cycles, W.mass C.val) = W.mass W.reduced := by
  have hu : (⋃ C : W.cycles, C.val) = W.reduced := by
    ext a
    rw [Set.mem_iUnion, W.cycle_partition]
    exact ⟨fun ⟨C, ha⟩ => ⟨C, ha, fun D hd =>
      Subtype.ext (W.cycle_overlap D.property C.property hd ha)⟩, ExistsUnique.exists⟩
  refine (W.mass_sum (fun C : W.cycles => C.val) ?_).trans (congrArg W.mass hu)
  intro C D h a ha b hb
  by_contra hn
  have hb' := W.cycle_closed C.property ha (W.cycle_sub D.property hb) hn
  exact h (Subtype.ext (W.cycle_overlap C.property D.property hb' hb))

private theorem mass_pos (C : Set Ω) (hc : C ∈ W.cycles) : 0 < W.mass C := by
  obtain ⟨S, ⟨a, _, rfl⟩, rfl⟩ := hc
  apply Nat.add_pos_left
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨a, W.sub_sweep _ Relation.ReflTransGen.refl⟩

/-! ## The return time of an absolute factor -/

private theorem iterate_image (S : Set Ω) (n : ℕ) :
    (fun D => W.twist '' D)^[n] S = (W.twist ^ n) '' S := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Set.image_image, pow_succ']
    rfl

private theorem period_iff (S : Set Ω) (n : ℕ) :
    (W.twist ^ n) '' S = S ↔ W.factorPeriod S ∣ n := by
  rw [← W.iterate_image]
  exact Function.isPeriodicPt_iff_minimalPeriod_dvd

private theorem period_pos (S : Set Ω) : 0 < W.factorPeriod S := by
  apply Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos W.twist)
  change (fun D => W.twist '' D)^[orderOf W.twist] S = S
  rw [W.iterate_image, pow_orderOf_eq_one]
  simp

private theorem mass_weight (S : Set Ω) (hs : W.IsFactor S) :
    W.mass (W.sweep S) = W.factorPeriod S * W.mass S := by
  let f (D : Set Ω) := W.twist '' D
  let s (i : Fin (W.factorPeriod S)) := (W.twist ^ (i : ℕ)) '' S
  have hu : W.sweep S = ⋃ i, s i := by
    ext a
    rw [W.sweep_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨n, ha⟩
      refine ⟨⟨n % W.factorPeriod S, Nat.mod_lt _ (W.period_pos S)⟩, ?_⟩
      have hm : f^[n % W.factorPeriod S] S = f^[n] S := Function.iterate_mod_minimalPeriod_eq
      unfold f at hm
      rw [W.iterate_image, W.iterate_image] at hm
      change a ∈ (W.twist ^ (n % W.factorPeriod S)) '' S
      rwa [hm]
    · rintro ⟨i, hi⟩
      exact ⟨i, hi⟩
  have hi : Function.Injective s := by
    intro i j hij
    have he : f^[i.val] S = f^[j.val] S := by
      unfold f
      rw [W.iterate_image, W.iterate_image]
      exact hij
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := S) i.isLt j.isLt he)
  have hs' (i : Fin (W.factorPeriod S)) : W.IsFactor (s i) := W.factor_pow hs i
  have hmass (i : Fin (W.factorPeriod S)) : W.mass (s i) = W.mass S :=
    W.mass_perm _ (fun a b => W.cartan_pow a b i) S
  rw [hu, ← W.mass_sum s]
  · simp [hmass]
  · intro i j hij a ha b hb
    by_contra hn
    have hb' := W.factor_closed (hs' i) ha (W.factor_sub (hs' j) hb) hn
    exact hij (hi (W.factor_overlap (hs' i) (hs' j) hb' hb))

/-! ## Comparison with the ambient dimension -/

private theorem rank_bound : Module.finrank ℤ (W.absolute W.reduced) ≤ Nat.card W.simple := by
  have he : (fun a : Ω => a.α) '' W.simple = W.geom.P.root '' (W.base.support : Set W.geom.J) := by
    change (fun a : Ω => a.α) '' (W.index '' _) = _
    rw [Set.image_image]
    have hi (i : W.geom.J) : (W.index i).α = W.geom.P.root i := by
      rw [← W.root_idx, W.index.symm_apply_apply]
    simp only [hi]
  have hle : W.absolute W.reduced ≤ W.absolute W.simple := by
    unfold absolute
    rw [he, W.base.span_int_root_support]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, _, rfl⟩
    exact ⟨_, W.root_idx a⟩
  have hf := W.abs_finite W.simple
  exact (Submodule.finrank_mono hle).trans
    ((finrank_span_le_ncard _ ((Set.toFinite W.simple).image _)).trans (Set.ncard_image_le (Set.toFinite W.simple)))

theorem partition_of_realized (h : W.Realized) : W.Partition where
  finite := inferInstance
  partition := W.cycle_partition
  stable := W.cycle_gal h
  positive := W.mass_pos
  invariant := fun σ C _ => W.mass_perm _ (h.gal_cartan σ) C
  total := W.mass_total
  budget := by
    rw [h.dimension]
    exact Nat.add_le_add (Set.ncard_le_card _) W.rank_bound
  exhaust := by
    rw [h.dimension]
    intro he
    by_contra hn
    exact (Nat.add_lt_add_of_lt_of_le (Set.ncard_lt_card hn) W.rank_bound).ne he
  twist := fun S hs => by simpa only [pow_one] using W.factor_pow hs 1
  gal := W.factor_gal h
  period_pos := fun S _ => W.period_pos S
  period := fun S _ => W.period_iff S
  weight := W.mass_weight
  generated := W.generated

end DescentGeometry.Row

/-- The entire reduced root set decomposes into twist cycles with the
absolute dimension bound and factorwise integral generation. -/
theorem descentPartition : DescentPartitionStatement := by
  intro F _ _ V A P p G B T W h
  exact W.partition_of_realized h

end Langlands.Stabilization.Descent
