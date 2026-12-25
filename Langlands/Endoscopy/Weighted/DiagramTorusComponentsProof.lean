import Langlands.Endoscopy.Weighted.DiagramTorusComponents
import Langlands.Endoscopy.Weighted.TwistCentralLiftsProof
import Langlands.Geometry.Building.TameDescent.WeilTorusCentralizer
import Langlands.Endoscopy.Cover.PinnedTorusCentralRoots
import Langlands.Endoscopy.Weighted.CentralizerConjugation
import Langlands.Endoscopy.Weighted.HenselianFixedCosetReduction
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardProof

/-! # Components of the fixed torus in a matching diagram: proof -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands Langlands.GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Endoscopy.Weighted

universe u v l

namespace DiagramTorusComponents

section Group

variable {G : Type u} [Group G] {X : Type v} (B : TwistedSpace G X)

/-- The right action by `y` is the left action by `ad(p) y`. -/
theorem right_eq_left_ad (p : X) (y : G) : B.right p y = B.left (B.ad p y) p :=
  ((B.chart p).apply_symm_apply (B.right p y)).symm

/-- Right conjugation of a left translate, in the chart at `p`. -/
theorem conj_left_eq (x g : G) (p : X) :
    B.conj x (B.left g p) = B.left (x⁻¹ * g * B.ad p x) p := by
  rw [TwistedSpace.conj, B.commute, B.commute, (right_eq_left_ad B), ← B.mul_left,
    ← B.mul_left]

/-- `x` centralizes `g p` exactly when `x⁻¹ g ad(p)(x) = g`. -/
theorem mem_centralizer_left_iff (x g : G) (p : X) :
    x ∈ B.centralizer (B.left g p) ↔ x⁻¹ * g * B.ad p x = g := by
  change B.conj x (B.left g p) = B.left g p ↔ _
  rw [(conj_left_eq B)]
  exact (B.left_bijective p).injective.eq_iff

/-- `x` centralizes `p` exactly when `ad(p)` fixes `x`. -/
theorem mem_centralizer_iff (x : G) (p : X) : x ∈ B.centralizer p ↔ B.ad p x = x := by
  have h := (mem_centralizer_left_iff B) x 1 p
  rw [B.one_left] at h
  rw [h, mul_one, inv_mul_eq_one, eq_comm]

omit B in
/-- Two elements of a commutative subgroup commute. -/
theorem commute_of_isMulCommutative {H : Subgroup G} [h : IsMulCommutative H] {x y : G}
    (hx : x ∈ H) (hy : y ∈ H) : Commute x y :=
  congrArg Subtype.val (h.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)

omit B in
/-- If `C` is central, the elements of `C ⊔ W` are the products `c w`. -/
theorem mem_sup_of_le_center {C W : Subgroup G} (hC : C ≤ Subgroup.center G) {x : G} :
    x ∈ C ⊔ W ↔ ∃ c ∈ C, ∃ w ∈ W, c * w = x := by
  have : C.Normal := ⟨fun c hc g => by
    rw [Subgroup.mem_center_iff.mp (hC hc) g, mul_inv_cancel_right]; exact hc⟩
  rw [← SetLike.mem_coe, Subgroup.normal_mul, Set.mem_mul]
  simp only [SetLike.mem_coe]

/-- The group-theoretic core: the conclusions of the statement for a translate `g η` with
`g` in a commutative subgroup `R`, from the decomposition of the `η`-fixed part of `R`, the
centralizer property of `W`, and the finiteness and divisibility inputs. -/
theorem core (η : X) (R W N : Subgroup G) (hR : ∀ x ∈ R, ∀ y ∈ R, Commute x y)
    (hWR : W ≤ R) (hWN : W ≤ N) (hNη : N ≤ B.centralizer η)
    (hcent : ∀ g : G, (∀ w ∈ W, Commute g w) → g ∈ R)
    (hCN : twistCenter (B.ad η).toMonoidHom ⊓ N ≤ W)
    (hfin : N.relIndex (twistIsotropy (B.ad η).toMonoidHom N) ≠ 0)
    (hroots : HasAllRoots W)
    (hsplit : ∀ x ∈ R, x ∈ B.centralizer η →
      ∃ c ∈ twistCenter (B.ad η).toMonoidHom, c⁻¹ * x ∈ W) :
    R ⊓ B.centralizer η = twistCenter (B.ad η).toMonoidHom ⊔ W ∧
    ∀ g ∈ R, IsMulCommutative (B.centralizer (B.left g η)) →
      B.centralizer (B.left g η) = twistCenter (B.ad η).toMonoidHom ⊔ W ∧
      B.centralizer (B.left g η) ≤ twistIsotropy (B.ad η).toMonoidHom N ∧
      B.centralizer (B.left g η) ⊓ N = W ∧ IsGeometricTorusPart B (B.left g η) W ∧
      ∀ {V : Type l} [MulAction G V] (exp : V → G) (U : Set V) (z : V),
        z ∈ U → exp z = g → Set.InjOn exp U →
        (∀ h : G, h • z ∈ U) →
        (∀ h : G, exp (h • z) = h * exp z * h⁻¹) →
        MulAction.stabilizer G z ⊓ N = W ∧ HasAllRoots (MulAction.stabilizer G z ⊓ N) := by
  set C := twistCenter (B.ad η).toMonoidHom with hCdef
  have hCcen : C ≤ Subgroup.center G := fun c hc => hc.1
  have hCfix : ∀ c ∈ C, B.ad η c = c := fun c hc => hc.2
  have hCR : C ≤ R := fun c hc =>
    hcent c fun w _ => (Subgroup.mem_center_iff.mp (hCcen hc) w).symm
  have hWη : W ≤ B.centralizer η := hWN.trans hNη
  have hsub : C ⊔ W ≤ R ⊓ B.centralizer η := sup_le
    (fun c hc => ⟨hCR hc, ((mem_centralizer_iff B) c η).mpr (hCfix c hc)⟩)
    (fun w hw => ⟨hWR hw, hWη hw⟩)
  have h1 : R ⊓ B.centralizer η = C ⊔ W := by
    refine le_antisymm (fun x hx => ?_) hsub
    obtain ⟨c, hc, hcx⟩ := hsplit x hx.1 hx.2
    have := mul_mem (Subgroup.mem_sup_left hc : c ∈ C ⊔ W) (Subgroup.mem_sup_right hcx)
    rwa [mul_inv_cancel_left] at this
  refine ⟨h1, fun g hg hcomm => ?_⟩
  have hle : R ⊓ B.centralizer η ≤ B.centralizer (B.left g η) := by
    intro x hx
    rw [(mem_centralizer_left_iff B), ((mem_centralizer_iff B) x η).mp hx.2, mul_assoc,
      (hR g hg x hx.1).eq, inv_mul_cancel_left]
  have hWδ : W ≤ B.centralizer (B.left g η) := fun w hw =>
    hle (hsub (Subgroup.mem_sup_right hw))
  have hδ : B.centralizer (B.left g η) = R ⊓ B.centralizer η := by
    refine le_antisymm (fun x hx => ?_) hle
    have hxR : x ∈ R := hcent x fun w hw => commute_of_isMulCommutative hx (hWδ hw)
    have hτ := ((mem_centralizer_left_iff B) x g η).mp hx
    refine ⟨hxR, ((mem_centralizer_iff B) x η).mpr ?_⟩
    rw [(hR g hg x⁻¹ (inv_mem hxR)).symm.eq, mul_assoc] at hτ
    exact (inv_mul_eq_one.mp (mul_eq_left.mp hτ)).symm
  have hZ : B.centralizer (B.left g η) = C ⊔ W := hδ.trans h1
  have h3 : (C ⊔ W) ⊓ N = W := by
    refine le_antisymm (fun x hx => ?_) (le_inf le_sup_right hWN)
    obtain ⟨c, hc, w, hw, rfl⟩ := (mem_sup_of_le_center hCcen).mp hx.1
    have hcN : c ∈ N := by
      have h2 : c * w ∈ N := hx.2
      have := mul_mem h2 (inv_mem (hWN hw))
      rwa [mul_inv_cancel_right] at this
    exact mul_mem (hCN ⟨hc, hcN⟩) hw
  have hZN : B.centralizer (B.left g η) ⊓ N = W := hZ ▸ h3
  have hI : B.centralizer (B.left g η) ≤ twistIsotropy (B.ad η).toMonoidHom N := by
    rw [hZ]
    exact sup_le_sup_left hWN C
  have hidx : W.relIndex (B.centralizer (B.left g η)) ≠ 0 := by
    rw [← hZN, Subgroup.inf_relIndex_left]
    intro h0
    exact hfin (Subgroup.relIndex_eq_zero_of_le_right hI h0)
  refine ⟨hZ, hI, hZN, ⟨hWδ, hidx, hroots⟩, ?_⟩
  intro V _ exp U z hzU hz hinj hU hexp
  have hstab : MulAction.stabilizer G z ⊓ N = B.centralizer (B.left g η) ⊓ N := by
    ext h
    simp only [Subgroup.mem_inf, MulAction.mem_stabilizer_iff]
    constructor
    · rintro ⟨hh, hN⟩
      refine ⟨?_, hN⟩
      rw [(mem_centralizer_left_iff B), ((mem_centralizer_iff B) h η).mp (hNη hN)]
      have := congrArg exp hh
      rw [hexp, hz, mul_inv_eq_iff_eq_mul] at this
      rw [mul_assoc, ← this, inv_mul_cancel_left]
    · rintro ⟨hh, hN⟩
      refine ⟨hinj (hU h) hzU ?_, hN⟩
      rw [(mem_centralizer_left_iff B), ((mem_centralizer_iff B) h η).mp (hNη hN), mul_assoc,
        inv_mul_eq_iff_eq_mul] at hh
      rw [hexp, hz, ← hh, mul_inv_cancel_right]
  rw [hstab, hZN]
  exact ⟨rfl, hroots⟩

/-- An `η`-fixed point `x` that is central modulo a point `w` of a subgroup `W` fixed by `η`
is a fixed central point times a point of `W`. -/
theorem exists_twistCenter_of_mul_inv (η : X) (W N : Subgroup G) (hWN : W ≤ N)
    (hNη : N ≤ B.centralizer η) {x w : G} (hx : x ∈ B.centralizer η) (hw : w ∈ W)
    (hc : x * w⁻¹ ∈ Subgroup.center G) :
    ∃ c ∈ twistCenter (B.ad η).toMonoidHom, c⁻¹ * x ∈ W := by
  have hxf := ((mem_centralizer_iff B) x η).mp hx
  have hwf := ((mem_centralizer_iff B) w η).mp (hNη (hWN hw))
  refine ⟨x * w⁻¹, Subgroup.mem_inf.mpr ⟨hc, ?_⟩, ?_⟩
  · show (B.ad η) (x * w⁻¹) = x * w⁻¹
    rw [map_mul, map_inv, hxf, hwf]
  · rwa [mul_inv_rev, inv_inv, inv_mul_cancel_right]

end Group

section Geometric

open scoped MonObj

/-- Over a separably closed field, a rational point commuting with all rational points of a
split torus `t` lies in the centralizer of `t`. -/
theorem mem_torusCentralizer_of_commute {K : Type u} [Field K] [IsSepClosed K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    {W : CommGroupScheme (Spec (CommRingCat.of K))}
    (hW : IsSplitTorus W.toGrp) (t : W.toGrp ⟶ G) (y : rationalPoints G)
    (hy : ∀ v : rationalPoints W.toGrp, Commute y (rationalPoints.map t v)) :
    y ∈ (torusCentralizer t).carrier _ := by
  have hR : IsConnectedReductive W.toGrp := hW.isConnectedReductive
  have : Smooth W.X.hom := hR.smooth
  have : IsReduced W.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ W.X.hom
  have he : t ≫ (G.innerIso y).hom = t := by
    apply Grp.hom_ext
    refine hom_ext_of_denseRationalPoints
      (hasDenseRationalPoints_of_smooth_of_isSepClosed K W.X) fun g => ?_
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self]
    change (y * rationalPoints.map t g) * y⁻¹ = rationalPoints.map t g
    rw [(hy g).eq, mul_inv_cancel_right]
  exact (mem_torusCentralizer_base_iff t y).mpr he

/-- Over an algebraically closed field, a central rational point of a connected reductive
group lies in every maximal torus. -/
theorem mem_range_of_mem_center {K : Type u} [Field K] [IsAlgClosed K]
    (D : GroupScheme (Spec (CommRingCat.of K))) (hD : IsConnectedReductive D)
    {W : CommGroupScheme (Spec (CommRingCat.of K))} (a : W.toGrp ⟶ D) (ha : IsMaximalTorus a)
    (d : rationalPoints D) (hd : d ∈ Subgroup.center (rationalPoints D)) :
    d ∈ (rationalPoints.map a).range := by
  have : IsAffineHom D.X.hom := hD.isAffineHom
  have hW : IsSplitTorus W.toGrp := toriAreSplit_of_isSepClosed K W.toGrp ha.1
  have hd' : d ∈ (center D).carrier (Over.mk (𝟙 _)) := by
    have h := infiniteFieldCenterComparison K D hD
    change d ∈ schemeCenterPoints D
    rw [h]
    exact hd
  obtain ⟨x, hxd, -⟩ := (splitRootKernelCenter K D W a hD hW ha (Over.mk (𝟙 _)) d).1 hd'
  exact ⟨x, hxd⟩

/-- Over an algebraically closed field, every unit of the global sections of the point has
all roots. -/
theorem exists_pow_eq_unit {K : Type u} [Field K] [IsAlgClosed K] {m : ℕ} (hm : 0 < m)
    (u : (Γ(Spec (CommRingCat.of K), ⊤))ˣ) : ∃ v, v ^ m = u := by
  let e := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
  let eU := Units.mapEquiv e.toMulEquiv
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((eU u : K)) hm
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hz
    exact (eU u).ne_zero hz.symm
  refine ⟨eU.symm (Units.mk0 z hz0), ?_⟩
  rw [← map_pow, MulEquiv.symm_apply_eq]
  exact Units.ext (by simpa using hz)

end Geometric

section Lattice

/-- A commutative group with all roots is an injective `ℤ`-module. -/
theorem baer_of_roots {M : Type*} [CommGroup M]
    (hM : ∀ n : ℕ, 0 < n → ∀ u : M, ∃ v : M, v ^ n = u) : Module.Baer ℤ (Additive M) := by
  have H : ∀ {n : ℤ}, n ≠ 0 → Function.Surjective (fun a : Additive M => n • a) := by
    intro n hn a
    obtain ⟨v, hv⟩ := hM n.natAbs (Int.natAbs_pos.mpr hn) a.toMul
    rcases Int.natAbs_eq n with h | h
    · refine ⟨Additive.ofMul v, ?_⟩
      change n • Additive.ofMul v = a
      rw [← ofMul_zpow, h, zpow_natCast, hv]
      rfl
    · refine ⟨Additive.ofMul v⁻¹, ?_⟩
      change n • Additive.ofMul v⁻¹ = a
      rw [← ofMul_zpow, h, zpow_neg, zpow_natCast, inv_pow, inv_inv, hv]
      rfl
  let : DivisibleBy (Additive M) ℤ := divisibleByOfSMulRightSurj (Additive M) ℤ H
  exact Module.Baer.of_divisible (Additive M)

/-- A homomorphism from a lattice into a commutative group with all roots may take prescribed
values on a linearly independent family. -/
theorem exists_hom_of_linearIndependent {X : Type*} [AddCommGroup X] {J : Type*} [Fintype J]
    {M : Type*} [CommGroup M] (hM : ∀ n : ℕ, 0 < n → ∀ u : M, ∃ v : M, v ^ n = u)
    (r : J → X) (hr : LinearIndependent ℤ r) (c : J → M) :
    ∃ φ : Multiplicative X →* M, ∀ j, φ (.ofAdd (r j)) = c j := by
  classical
  have hB := baer_of_roots hM
  let f : (J → ℤ) →+ X := (Fintype.linearCombination ℤ r).toAddMonoidHom
  have hf : Function.Injective f := hr.fintypeLinearCombination_injective
  let g : (J → ℤ) →+ Additive M :=
    (Fintype.linearCombination ℤ (fun j => Additive.ofMul (c j))).toAddMonoidHom
  obtain ⟨h, hh⟩ := hB.extension_property_addMonoidHom f hf g
  refine ⟨MonoidHom.mk' (fun x => (h x.toAdd).toMul) (fun x y => by simp), fun j => ?_⟩
  have hj := DFunLike.congr_fun hh (Pi.single j 1)
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, f, g,
    LinearMap.toAddMonoidHom_coe, Fintype.linearCombination_apply_single, one_smul] at hj
  change (h (r j)).toMul = c j
  rw [hj]
  rfl

/-- Every homomorphism from a free lattice into a commutative group with all roots has all
roots. -/
theorem exists_hom_pow_eq {X : Type*} [AddCommGroup X] [Module.Free ℤ X]
    {M : Type*} [CommGroup M] (hM : ∀ n : ℕ, 0 < n → ∀ u : M, ∃ v : M, v ^ n = u)
    {n : ℕ} (hn : 0 < n) (φ : Multiplicative X →* M) :
    ∃ ψ : Multiplicative X →* M, ∀ χ, ψ χ ^ n = φ χ := by
  have hB := baer_of_roots hM
  let f : X →+ X := AddMonoidHom.mk' (fun x : X => (n : ℤ) • x) (fun x y => smul_add _ _ _)
  have hf : Function.Injective f := smul_right_injective X (Int.natCast_ne_zero.mpr hn.ne')
  let g : X →+ Additive M :=
    AddMonoidHom.mk' (fun x => Additive.ofMul (φ (.ofAdd x))) (fun x y => by simp)
  obtain ⟨h, hh⟩ := hB.extension_property_addMonoidHom f hf g
  refine ⟨MonoidHom.mk' (fun x => (h x.toAdd).toMul) (fun x y => by simp), fun χ => ?_⟩
  have hχ := DFunLike.congr_fun hh χ.toAdd
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, f, g,
    AddMonoidHom.mk'_apply, map_zsmul] at hχ
  change (h χ.toAdd).toMul ^ n = φ χ
  rw [← toMul_nsmul, ← natCast_zsmul, hχ]
  rfl

end Lattice

section Pinning

open scoped MonObj

/-- A point of the pinned torus at which every simple root is `1` is killed by every root. -/
theorem pointCharacters_root_of_simpleRoots {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] {p : SplitPinning G}
    {Z : Over (Spec (CommRingCat.of k))} (z : Z ⟶ p.torus.X)
    (hz : ∀ j ∈ p.base.support,
      characterLattice.pointCharacters p.torus Z z (.ofAdd (p.rootDatum.root j)) = 1)
    (b : p.rootIndex) :
    characterLattice.pointCharacters p.torus Z z (.ofAdd (p.rootDatum.root b)) = 1 := by
  suffices H : ∀ χ ∈ Submodule.span ℤ (p.rootDatum.root '' p.base.support),
      characterLattice.pointCharacters p.torus Z z (.ofAdd χ) = 1 from
    H _ (p.base.root_mem_span_int b)
  intro χ hχ
  induction hχ using Submodule.span_induction with
  | mem χ hχ =>
      obtain ⟨j, hj, rfl⟩ := hχ
      exact hz j hj
  | zero => exact map_one _
  | add χ ψ _ _ hχ hψ =>
      rw [ofAdd_add, map_mul, hχ, hψ, one_mul]
  | smul n χ _ hχ =>
      rw [ofAdd_zsmul, map_zpow, hχ, one_zpow]

/-- Points of the pinned torus at which every simple root is `1` have central image. -/
theorem mem_center_of_simpleRoots {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] {p : SplitPinning G}
    {Z : Over (Spec (CommRingCat.of k))} (z : Z ⟶ p.torus.X)
    (hz : ∀ j ∈ p.base.support,
      characterLattice.pointCharacters p.torus Z z (.ofAdd (p.rootDatum.root j)) = 1) :
    z ≫ p.inclusion.hom.hom ∈ (center G).carrier Z := by
  refine (splitRootKernelCenter k G p.torus p.inclusion p.isConnectedReductive p.isSplitTorus
    p.isMaximalTorus Z _).2 ⟨z, rfl, ?_⟩
  intro β hβ
  rw [← p.isRootDatum.2.1] at hβ
  obtain ⟨b, rfl⟩ := hβ
  exact pointCharacters_root_of_simpleRoots z hz b

/-- For a pinned automorphism `θ` of a split pinning over an algebraically closed field and a
rational point `x` of the pinned torus fixed by `θ`, some point `y` of the torus has
`θ`-norm `∏_{k < m} θ^k y` equal to `x` up to a central point. -/
theorem exists_norm_mem_center {K : Type u} [Field K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] {p : SplitPinning G}
    (θ : p.Iso p) {m : ℕ} (hm : 0 < m) (x : rationalPoints p.torus.toGrp)
    (hx : rationalPoints.map (CommGroupScheme.groupHom θ.torusIso.hom) x = x) :
    ∃ y : rationalPoints p.torus.toGrp,
      rationalPoints.map p.inclusion (x⁻¹ * ∏ k ∈ Finset.range m,
        (rationalPoints.map (CommGroupScheme.groupHom θ.torusIso.hom))^[k] y) ∈
        Subgroup.center (rationalPoints G) := by
  classical
  set t := rationalPoints.map (CommGroupScheme.groupHom θ.torusIso.hom) with ht
  let U : Over (Spec (CommRingCat.of K)) := Over.mk (𝟙 _)
  let pc := characterLattice.pointCharacters p.torus U
  have hpos : ∀ n : ℕ, 0 < n → ∀ u : (Γ(U.left, ⊤))ˣ, ∃ v, v ^ n = u :=
    fun n hn u => exists_pow_eq_unit hn u
  choose ρ hρ using hpos m hm
  obtain ⟨φ, hφ⟩ := exists_hom_of_linearIndependent hpos
    (fun j : p.base.support => p.rootDatum.root j) p.base.linearIndepOn_root
    (fun j => ρ (pc x (.ofAdd (p.rootDatum.root j))))
  obtain ⟨y, hy⟩ := (characterLattice.pointCharacters_bijective p.torus p.isSplitTorus U).2 φ
  have hθ : ∀ (z : rationalPoints p.torus.toGrp) (a : p.rootIndex),
      pc (t z) (.ofAdd (p.rootDatum.root (θ.indexEquiv a))) =
        pc z (.ofAdd (p.rootDatum.root a)) := by
    intro z a
    rw [← θ.root_eq a]
    have hc : characterLattice.comapHom (CommGroupScheme.groupHom θ.torusIso.hom)
        (characterLattice.congr θ.torusIso (p.rootDatum.root a)) = p.rootDatum.root a := by
      change θ.torusIso.hom ≫ θ.torusIso.inv ≫ p.rootDatum.root a = p.rootDatum.root a
      rw [Iso.hom_inv_id_assoc]
    have h := characterLattice.pointCharacters_comp_hom
      (CommGroupScheme.groupHom θ.torusIso.hom) U z
      (characterLattice.congr θ.torusIso (p.rootDatum.root a))
    rw [hc] at h
    exact h
  have hstep : ∀ k, ∀ c ∈ p.base.support,
      pc (t^[k] y) (.ofAdd (p.rootDatum.root c)) = ρ (pc x (.ofAdd (p.rootDatum.root c))) := by
    intro k
    induction k with
    | zero =>
      intro c hc
      rw [Function.iterate_zero_apply, hy]
      exact hφ ⟨c, hc⟩
    | succ k ih =>
      intro c hc
      obtain ⟨a, rfl⟩ := θ.indexEquiv.surjective c
      have ha : a ∈ p.base.support := (θ.simple_iff a).mpr hc
      rw [Function.iterate_succ_apply', hθ, ih a ha, ← hθ x a, hx]
  have hprod : ∀ c ∈ p.base.support,
      pc (x⁻¹ * ∏ k ∈ Finset.range m, t^[k] y) (.ofAdd (p.rootDatum.root c)) = 1 := by
    intro c hc
    rw [map_mul, map_inv, map_prod, MonoidHom.mul_apply, MonoidHom.inv_apply,
      MonoidHom.finsetProd_apply, Finset.prod_congr rfl (fun k _ => hstep k c hc),
      Finset.prod_const, Finset.card_range, hρ, inv_mul_cancel]
  refine ⟨y, ?_⟩
  have h := mem_center_of_simpleRoots (p := p) (Z := U)
    (x⁻¹ * ∏ k ∈ Finset.range m, t^[k] y) hprod
  change _ ∈ schemeCenterPoints G at h
  rw [infiniteFieldCenterComparison K G p.isConnectedReductive] at h
  exact h

/-- The norm `∑_{k < m} β ^ k` of an endomorphism `β` of a commutative group scheme `T`
lifting an automorphism `α` of order dividing `m` along a monomorphism `t`: it is fixed by
`β`, and on rational points it is the product of the `β`-iterates. -/
theorem exists_norm_prod {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    (α : Aut G) {m : ℕ} (hαm : α ^ m = 1) {T : CommGroupScheme (Spec (CommRingCat.of K))}
    (t : T.toGrp ⟶ G) (β : T ⟶ T) [Mono t.hom.hom]
    (hβ : CommGroupScheme.groupHom β ≫ t = t ≫ α.asIso.hom) :
    ∃ Nm : T ⟶ T, Nm ≫ β = Nm ∧ ∀ v : rationalPoints T.toGrp,
      rationalPoints.map (CommGroupScheme.groupHom Nm) v =
        ∏ k ∈ Finset.range m, (rationalPoints.map (CommGroupScheme.groupHom β))^[k] v := by
  classical
  set q : ℕ → (T ⟶ T) := fun n => (fun f => f ≫ β)^[n] (𝟙 T) with hq
  have hq0 : q 0 = 𝟙 T := rfl
  have hqsucc : ∀ n, q (n + 1) = q n ≫ β := fun n =>
    Function.iterate_succ_apply' (fun f => f ≫ β) n (𝟙 T)
  have hqi : ∀ n, CommGroupScheme.groupHom (q n) ≫ t = t ≫ (α ^ n).asIso.hom := by
    intro n
    induction n with
    | zero =>
      rw [hq0, pow_zero]
      exact (Category.id_comp t).trans (Category.comp_id t).symm
    | succ n ih =>
      rw [hqsucc, pow_succ', Aut.mul_asIso, Iso.trans_hom]
      change CommGroupScheme.groupHom (q n) ≫ CommGroupScheme.groupHom β ≫ t = _
      rw [hβ, ← Category.assoc, ih, Category.assoc]
  have hqm : q m = 𝟙 T := by
    have h := hqi m
    rw [hαm] at h
    have h' : CommGroupScheme.groupHom (q m) = 𝟙 T.toGrp := by
      apply Grp.hom_ext
      apply (cancel_mono t.hom.hom).mp
      simpa using congrArg (fun x => x.hom.hom) h
    exact h'
  set Nm : T ⟶ T := ∑ k ∈ Finset.range m, q k with hNm
  refine ⟨Nm, ?_, ?_⟩
  · have h1 : Nm ≫ β = ∑ k ∈ Finset.range m, q (k + 1) := by
      rw [hNm, Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun k _ => (hqsucc k).symm
    have h2 := (Finset.sum_range_succ' q m).symm.trans (Finset.sum_range_succ q m)
    rw [hqm, hq0] at h2
    rw [h1, hNm]
    exact add_right_cancel h2
  · intro v
    have hqv : ∀ k, rationalPoints.map (CommGroupScheme.groupHom (q k)) v =
        (rationalPoints.map (CommGroupScheme.groupHom β))^[k] v := by
      intro k
      induction k with
      | zero =>
        rw [hq0, Function.iterate_zero_apply]
        change v ≫ (𝟙 T.toGrp : T.toGrp ⟶ T.toGrp).hom.hom = v
        simp
      | succ k ih =>
        rw [hqsucc, Function.iterate_succ_apply', ← ih]
        change rationalPoints.map
          (CommGroupScheme.groupHom (q k) ≫ CommGroupScheme.groupHom β) v = _
        rw [FiniteOrderFixedComponent.rationalPoints_map_comp_apply]
    have h := map_sum (GroupScheme.evalHom T.toGrp T.toGrp (Over.mk (𝟙 _)) v) q
      (Finset.range m)
    have h' := congrArg Additive.toMul h
    rw [toMul_sum] at h'
    change rationalPoints.map (CommGroupScheme.groupHom Nm) v =
      ∏ k ∈ Finset.range m, rationalPoints.map (CommGroupScheme.groupHom (q k)) v at h'
    rw [h']
    exact Finset.prod_congr rfl fun k _ => hqv k

/-- A point whose conjugate is central is central. -/
theorem mem_center_of_conj_mem {H : Type*} [Group H] (g c : H)
    (hc : g * c * g⁻¹ ∈ Subgroup.center H) : c ∈ Subgroup.center H := by
  have h1 := Subgroup.mem_center_iff.mp hc g⁻¹
  have h2 : c = g⁻¹ * (g * c * g⁻¹) * g := by group
  rw [h2, h1, inv_mul_cancel_right]
  exact hc

/-- Over an algebraically closed field of characteristic zero, let a stable torus `s` of `G`
be conjugate by `g` to the pinned torus, compatibly with an automorphism `β` of `S` and the
pinned automorphism `θ`. Then every `β`-fixed rational point of `S` is, up to a central point,
the image of a point of the neutral fixed torus `w` of `β`. -/
theorem exists_mul_inv_mem_center {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] {p : SplitPinning G}
    (θ : p.Iso p) {S W : CommGroupScheme (Spec (CommRingCat.of K))} (s : S.toGrp ⟶ G)
    [Mono s.hom.hom] (α : Aut G) {m : ℕ} (hm : 0 < m) (hαm : α ^ m = 1) (β : Aut S.toGrp)
    (hβ : β.asIso.hom ≫ s = s ≫ α.asIso.hom)
    (w : W.toGrp ⟶ S.toGrp) (hw : IsConnectedFixed β w) (hS : IsTorus S.toGrp)
    (e : S ≅ p.torus) (g : rationalPoints G)
    (heg : CommGroupScheme.groupHom e.hom ≫ p.inclusion = s ≫ (G.innerIso g).hom)
    (he : CommGroupScheme.groupHom e.hom ≫ CommGroupScheme.groupHom θ.torusIso.hom =
      β.asIso.hom ≫ CommGroupScheme.groupHom e.hom)
    (y : rationalPoints S.toGrp) (hy : rationalPoints.map β.asIso.hom y = y) :
    ∃ v : rationalPoints W.toGrp,
      rationalPoints.map s y * (rationalPoints.map (w ≫ s) v)⁻¹ ∈
        Subgroup.center (rationalPoints G) := by
  classical
  have hSs : IsSplitTorus S.toGrp := toriAreSplit_of_isSepClosed K S.toGrp hS
  have hR : IsConnectedReductive S.toGrp := hSs.isConnectedReductive
  have : IsAffineHom S.toGrp.X.hom := hR.isAffineHom
  have : Smooth S.toGrp.X.hom := hR.smooth
  have : ConnectedSpace S.X.left := hS.connectedSpace
  let bβ : S ⟶ S := Additive.ofMul β.asIso.hom
  obtain ⟨Nm, hNm, hNmv⟩ := exists_norm_prod α hαm s bβ hβ
  set te := rationalPoints.map (CommGroupScheme.groupHom e.hom) with hte
  set tθ := rationalPoints.map (CommGroupScheme.groupHom θ.torusIso.hom) with htθ
  set tβ := rationalPoints.map β.asIso.hom with htβ
  have hcomm : Function.Semiconj te tβ tθ := by
    intro z
    rw [hte, htθ, htβ, ← FiniteOrderFixedComponent.rationalPoints_map_comp_apply,
      ← FiniteOrderFixedComponent.rationalPoints_map_comp_apply, he]
  have hx : tθ (te y) = te y := by rw [← hcomm, hy]
  obtain ⟨y', hy'⟩ := exists_norm_mem_center θ hm (te y) hx
  set z := rationalPoints.map (CommGroupScheme.groupHom e.inv) y' with hzdef
  have hz : te z = y' := by
    rw [hte, hzdef, ← FiniteOrderFixedComponent.rationalPoints_map_comp_apply]
    change rationalPoints.map (CommGroupScheme.groupHom (e.inv ≫ e.hom)) y' = y'
    rw [e.inv_hom_id]
    change y' ≫ (𝟙 p.torus.toGrp : p.torus.toGrp ⟶ p.torus.toGrp).hom.hom = y'
    simp
  set N := rationalPoints.map (CommGroupScheme.groupHom Nm) z with hN
  have hNz : te N = ∏ k ∈ Finset.range m, tθ^[k] y' := by
    rw [hN, hNmv, map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← hz]
    exact hcomm.iterate_right k z
  obtain ⟨v, hv⟩ := TwistCentralLifts.map_mem_range_of_stable hw (𝟙 _) bβ
    (by rw [Category.comp_id, Category.id_comp]; rfl) Nm hNm z
  refine ⟨v, ?_⟩
  have hvN : rationalPoints.map (w ≫ s) v = rationalPoints.map s N := by
    rw [FiniteOrderFixedComponent.rationalPoints_map_comp_apply, hv]
    change rationalPoints.map s (N ≫ (𝟙 S.toGrp : S.toGrp ⟶ S.toGrp).hom.hom) = _
    simp
  have hX : rationalPoints.map s y * (rationalPoints.map s N)⁻¹ =
      (rationalPoints.map s (y⁻¹ * N))⁻¹ := by
    have h1 : y * N⁻¹ = (y⁻¹ * N)⁻¹ := by rw [mul_inv_rev, inv_inv, mul_comm]
    rw [← map_inv (rationalPoints.map s) N, ← map_mul, h1, map_inv]
  rw [hvN, hX]
  refine inv_mem (mem_center_of_conj_mem g _ ?_)
  have hconj : rationalPoints.map p.inclusion (te (y⁻¹ * N)) =
      g * rationalPoints.map s (y⁻¹ * N) * g⁻¹ := by
    rw [hte, ← FiniteOrderFixedComponent.rationalPoints_map_comp_apply, heg]
    change (y⁻¹ * N) ≫ (s ≫ (G.innerIso g).hom).hom.hom = _
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self]
    rfl
  rw [← hconj, map_mul, map_inv, hNz]
  exact hy'

/-- Over an algebraically closed field every rational point of a split torus has all roots. -/
theorem exists_pow_eq_point {K : Type u} [Field K] [IsAlgClosed K]
    {T : CommGroupScheme (Spec (CommRingCat.of K))} (hT : IsSplitTorus T.toGrp) {n : ℕ}
    (hn : 0 < n) (x : rationalPoints T.toGrp) : ∃ y, y ^ n = x := by
  have := (TorusSurjectionIsogenySection.characterLattice_free_finite hT).1
  let U : Over (Spec (CommRingCat.of K)) := Over.mk (𝟙 _)
  have hbij := characterLattice.pointCharacters_bijective T hT U
  have hpos : ∀ k : ℕ, 0 < k → ∀ u : (Γ(U.left, ⊤))ˣ, ∃ v, v ^ k = u :=
    fun k hk u => exists_pow_eq_unit hk u
  obtain ⟨ψ, hψ⟩ := exists_hom_pow_eq hpos hn (characterLattice.pointCharacters T U x)
  obtain ⟨y, hy⟩ := hbij.2 ψ
  refine ⟨y, hbij.1 ?_⟩
  rw [map_pow, hy]
  refine MonoidHom.ext fun χ => ?_
  rw [← hψ χ]
  rfl

/-- Let `c` identify a torus `t` of `G` with the pinned torus, and let the pinned automorphism
`θ` lie over `θ_G` with `t θ_G = α t`. If `c'` intertwines `β` with `α`, then the composite
`c' c` intertwines `β` with the torus part of `θ`. -/
theorem groupHom_trans_torusIso {K : Type u} [Field K]
    {G : GroupScheme (Spec (CommRingCat.of K))} {_ : IsAffineHom G.X.hom} (p : SplitPinning G)
    (θ : p.Iso p) {S T : CommGroupScheme (Spec (CommRingCat.of K))} (c' : S ≅ T)
    (c : T ≅ p.torus) (t : T.toGrp ⟶ G) (θG : G ⟶ G) (α : T.toGrp ⟶ T.toGrp)
    (β : S.toGrp ⟶ S.toGrp) (hθ : θ.groupIso.hom = θG)
    (hc : CommGroupScheme.groupHom c.hom ≫ p.inclusion = t) (hres : t ≫ θG = α ≫ t)
    (hint : β ≫ CommGroupScheme.groupHom c'.hom = CommGroupScheme.groupHom c'.hom ≫ α) :
    CommGroupScheme.groupHom (c' ≪≫ c).hom ≫ CommGroupScheme.groupHom θ.torusIso.hom =
      β ≫ CommGroupScheme.groupHom (c' ≪≫ c).hom := by
  have : Mono p.inclusion.hom.hom := p.isMaximalTorus.2.1.mono_overHom
  have hcomp : CommGroupScheme.groupHom (c' ≪≫ c).hom =
      CommGroupScheme.groupHom c'.hom ≫ CommGroupScheme.groupHom c.hom := rfl
  have hc' : ∀ {Z : GroupScheme (Spec (CommRingCat.of K))} (h : G ⟶ Z),
      CommGroupScheme.groupHom c.hom ≫ p.inclusion ≫ h = t ≫ h := fun h => by
    rw [← Category.assoc, hc]
  have heq : (CommGroupScheme.groupHom (c' ≪≫ c).hom ≫ CommGroupScheme.groupHom θ.torusIso.hom) ≫
      p.inclusion = (β ≫ CommGroupScheme.groupHom (c' ≪≫ c).hom) ≫ p.inclusion := by
    simp only [Category.assoc]
    rw [← θ.square, hθ, hcomp]
    simp only [Category.assoc]
    rw [hc', hc, hres, ← Category.assoc (CommGroupScheme.groupHom c'.hom) α t, ← hint,
      Category.assoc β]
  apply Grp.hom_ext
  apply (cancel_mono p.inclusion.hom.hom).mp
  exact congrArg (fun x => x.hom.hom) heq

end Pinning

section Transport

open scoped MonObj

variable {F : Type u} [Field F]

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "𝕓" => GaloisPointComparison.baseMap F (SeparableClosure F)

/-- Points of a composite are computed in two steps. -/
theorem affinePointsTarget_comp_apply {G H J : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ H) (g : H ⟶ J) (x : G.affinePoints 𝔸) :
    G.affinePointsTarget (f ≫ g) 𝔸 x = H.affinePointsTarget g 𝔸 (G.affinePointsTarget f 𝔸 x) := by
  simp

/-- A monomorphism of group schemes is injective on points. -/
theorem affinePointsTarget_injective {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ H) [Mono f.hom.hom] : Function.Injective (G.affinePointsTarget f 𝔸) :=
  fun _ _ h => (cancel_mono f.hom.hom).mp h

/-- A group isomorphism carries central elements to central elements. -/
theorem mulEquiv_mem_center {H H' : Type*} [Group H] [Group H'] (e : H ≃* H') {x : H}
    (hx : x ∈ Subgroup.center H) : e x ∈ Subgroup.center H' := by
  rw [Subgroup.mem_center_iff] at hx ⊢
  intro z
  obtain ⟨z, rfl⟩ := e.surjective z
  rw [← map_mul, ← map_mul, hx]

/-- A geometric point commuting with the points of a torus `w ≫ s` whose centralizer is
represented by `s` is a point of `s`. -/
theorem mem_range_of_commute_affine {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] {S W : CommGroupScheme (Spec (CommRingCat.of F))}
    (s : S.toGrp ⟶ G) (w : W.toGrp ⟶ S.toGrp) (hW : IsTorus W.toGrp)
    (hc : (torusCentralizer (w ≫ s)).IsRepresentedBy s) (g : G.affinePoints 𝔸)
    (hg : ∀ v : affinePoints W.toGrp 𝔸, Commute g (affinePointsTarget W.toGrp (w ≫ s) 𝔸 v)) :
    g ∈ (affinePointsTarget S.toGrp s 𝔸).range := by
  let K := SeparableClosure F
  let b := 𝕓
  let eG := GaloisPointComparison.baseChangeCoeffEquiv F K G
  let eS := GaloisPointComparison.baseChangeCoeffEquiv F K S.toGrp
  let eW := GaloisPointComparison.baseChangeCoeffEquiv F K W.toGrp
  have hWK : IsSplitTorus ((CommGroupScheme.baseChange b).obj W).toGrp :=
    toriAreSplit_of_isSepClosed K _ (IsTorus.baseChange (K := K) hW)
  have hm := mem_torusCentralizer_of_commute hWK ((GroupScheme.baseChange b).map (w ≫ s))
    (eG.symm g) fun v => by
      have h := (hg (eW v)).map eG.symm
      rwa [← GaloisPointComparison.baseChangeCoeffEquiv_map, MulEquiv.symm_apply_apply] at h
  rw [torusCentralizer_baseChange, ← (hc.baseChange b).2] at hm
  obtain ⟨y, hy⟩ := hm
  refine ⟨eS y, ?_⟩
  rw [← GaloisPointComparison.baseChangeCoeffEquiv_map]
  exact (congrArg eG hy).trans (eG.apply_symm_apply g)

variable [CharZero F]

/-- A geometric point of a connected reductive `D` whose image under a monomorphism `i` is
central lies in every maximal torus `a` of `D`. -/
theorem mem_range_of_mem_center_affine {G D : GroupScheme (Spec (CommRingCat.of F))}
    {W : CommGroupScheme (Spec (CommRingCat.of F))} (i : D ⟶ G) (hD : IsConnectedReductive D)
    (a : W.toGrp ⟶ D) (ha : IsMaximalTorus a)
    (hi : Function.Injective (D.affinePointsTarget i 𝔸)) (d : D.affinePoints 𝔸)
    (hd : D.affinePointsTarget i 𝔸 d ∈ Subgroup.center (G.affinePoints 𝔸)) :
    D.affinePointsTarget i 𝔸 d ∈ (affinePointsTarget W.toGrp (a ≫ i) 𝔸).range := by
  let K := SeparableClosure F
  have : IsAlgClosed K := IsSepClosed.isAlgClosed_of_perfectField K
  let b := 𝕓
  let eD := GaloisPointComparison.baseChangeCoeffEquiv F K D
  let eW := GaloisPointComparison.baseChangeCoeffEquiv F K W.toGrp
  have hcen : d ∈ Subgroup.center (D.affinePoints 𝔸) := by
    rw [Subgroup.mem_center_iff] at hd ⊢
    intro x
    apply hi
    rw [map_mul, map_mul, hd]
  have hcenK : eD.symm d ∈ Subgroup.center (rationalPoints ((GroupScheme.baseChange b).obj D)) := by
    rw [Subgroup.mem_center_iff] at hcen ⊢
    intro x
    apply eD.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply, hcen]
  have : Smooth D.X.hom := hD.smooth
  have : IsAffineHom D.X.hom := hD.isAffineHom
  have haK := maximalTorusBaseChangeForward F K D W a ha
  obtain ⟨v, hv⟩ := mem_range_of_mem_center _ (hD.baseChange_fieldPoint b) _ haK (eD.symm d) hcenK
  refine ⟨eW v, ?_⟩
  rw [affinePointsTarget_comp_apply, ← GaloisPointComparison.baseChangeCoeffEquiv_map]
  exact congrArg (D.affinePointsTarget i 𝔸) ((congrArg eD hv).trans (eD.apply_symm_apply d))

/-- The geometric points of a torus, and hence their image under any homomorphism, have all
roots. -/
theorem hasAllRoots_range_affine {W : CommGroupScheme (Spec (CommRingCat.of F))}
    {H : GroupScheme (Spec (CommRingCat.of F))} (hW : IsTorus W.toGrp) (f : W.toGrp ⟶ H) :
    HasAllRoots (affinePointsTarget W.toGrp f 𝔸).range := by
  let K := SeparableClosure F
  have : IsAlgClosed K := IsSepClosed.isAlgClosed_of_perfectField K
  let eW := GaloisPointComparison.baseChangeCoeffEquiv F K W.toGrp
  have hWK : IsSplitTorus ((CommGroupScheme.baseChange 𝕓).obj W).toGrp :=
    toriAreSplit_of_isSepClosed K _ (IsTorus.baseChange (K := K) hW)
  rintro n hn _ ⟨x, rfl⟩
  obtain ⟨u, hu⟩ := exists_pow_eq_point hWK hn (eW.symm x)
  refine ⟨affinePointsTarget W.toGrp f 𝔸 (eW u), ⟨_, rfl⟩, ?_⟩
  rw [← map_pow, ← map_pow, hu, MulEquiv.apply_symm_apply]

/-- **The splitting of fixed torus points.** For a maximal torus `s` stable under an
automorphism `α` of order dividing `m` through `β`, conjugate over the separable closure to a
pinned torus compatibly with a pinned automorphism, every `β`-fixed geometric point of `S` is,
up to a central point, a point of the neutral fixed torus `w` of `β`. -/
theorem exists_mul_inv_mem_center_affine {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {S W : CommGroupScheme (Spec (CommRingCat.of F))}
    (s : S.toGrp ⟶ G) (hs : IsMaximalTorus s) (α : Aut G) {m : ℕ} (hm : 0 < m)
    (hαm : α ^ m = 1) (β : Aut S.toGrp) (hβ : β.asIso.hom ≫ s = s ≫ α.asIso.hom)
    (w : W.toGrp ⟶ S.toGrp) (hw : IsConnectedFixed β w)
    {_ : IsAffineHom ((GroupScheme.baseChange 𝕓).obj G).X.hom}
    (p : SplitPinning ((GroupScheme.baseChange 𝕓).obj G)) (θ : p.Iso p)
    (e : (CommGroupScheme.baseChange 𝕓).obj S ≅ p.torus)
    (g : rationalPoints ((GroupScheme.baseChange 𝕓).obj G))
    (heg : CommGroupScheme.groupHom e.hom ≫ p.inclusion =
      (GroupScheme.baseChange 𝕓).map s ≫ (((GroupScheme.baseChange 𝕓).obj G).innerIso g).hom)
    (he : CommGroupScheme.groupHom e.hom ≫ CommGroupScheme.groupHom θ.torusIso.hom =
      (GroupScheme.baseChange 𝕓).map β.asIso.hom ≫ CommGroupScheme.groupHom e.hom)
    (y : affinePoints S.toGrp 𝔸) (hy : affinePointsTarget S.toGrp β.asIso.hom 𝔸 y = y) :
    ∃ u : affinePoints W.toGrp 𝔸, affinePointsTarget S.toGrp s 𝔸 y *
      (affinePointsTarget W.toGrp (w ≫ s) 𝔸 u)⁻¹ ∈ Subgroup.center (G.affinePoints 𝔸) := by
  let K := SeparableClosure F
  have : IsAlgClosed K := IsSepClosed.isAlgClosed_of_perfectField K
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let b := 𝕓
  let eG := GaloisPointComparison.baseChangeCoeffEquiv F K G
  let eS := GaloisPointComparison.baseChangeCoeffEquiv F K S.toGrp
  let eW := GaloisPointComparison.baseChangeCoeffEquiv F K W.toGrp
  let αK := (GroupScheme.baseChange b).mapAut G α
  let βK := (GroupScheme.baseChange b).mapAut S.toGrp β
  have hαK : αK ^ m = 1 := by
    change (GroupScheme.baseChange b).mapAut G α ^ m = 1
    rw [← map_pow, hαm, map_one]
  have hβK : βK.asIso.hom ≫ (GroupScheme.baseChange b).map s =
      (GroupScheme.baseChange b).map s ≫ αK.asIso.hom := by
    change (GroupScheme.baseChange b).map β.asIso.hom ≫ _ =
      _ ≫ (GroupScheme.baseChange b).map α.asIso.hom
    rw [← Functor.map_comp, hβ, Functor.map_comp]
  have : Smooth G.X.hom := hG.smooth
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have hsK := maximalTorusBaseChangeForward F K G S s hs
  have : Mono ((GroupScheme.baseChange b).map s).hom.hom := hsK.2.1.mono_overHom
  have hwK := hw.baseChange b
  have hyK : rationalPoints.map βK.asIso.hom (eS.symm y) = eS.symm y := by
    apply eS.injective
    change eS (rationalPoints.map ((GroupScheme.baseChange b).map β.asIso.hom) (eS.symm y)) = _
    rw [GaloisPointComparison.baseChangeCoeffEquiv_map, MulEquiv.apply_symm_apply, hy]
  obtain ⟨v, hv⟩ := exists_mul_inv_mem_center (S := (CommGroupScheme.baseChange b).obj S)
    (W := (CommGroupScheme.baseChange b).obj W) θ ((GroupScheme.baseChange b).map s) αK hm hαK
    βK hβK ((GroupScheme.baseChange b).map w) hwK hsK.1 e g heg he (eS.symm y) hyK
  refine ⟨eW v, ?_⟩
  have hv' : rationalPoints.map ((GroupScheme.baseChange b).map s) (eS.symm y) *
      (rationalPoints.map ((GroupScheme.baseChange b).map (w ≫ s)) v)⁻¹ ∈
        Subgroup.center (rationalPoints ((GroupScheme.baseChange b).obj G)) := by
    rw [Functor.map_comp]
    exact hv
  have h1 : affinePointsTarget S.toGrp s 𝔸 y =
      eG (rationalPoints.map ((GroupScheme.baseChange b).map s) (eS.symm y)) := by
    rw [GaloisPointComparison.baseChangeCoeffEquiv_map, MulEquiv.apply_symm_apply]
  have h2 : affinePointsTarget W.toGrp (w ≫ s) 𝔸 (eW v) =
      eG (rationalPoints.map ((GroupScheme.baseChange b).map (w ≫ s)) v) :=
    (GaloisPointComparison.baseChangeCoeffEquiv_map F K (w ≫ s) v).symm
  have key := mulEquiv_mem_center eG hv'
  rw [map_mul, map_inv, ← h1, ← h2] at key
  exact key

end Transport

section Diagram

open scoped MonObj ValuativeRel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

omit [CharZero F] in
/-- The connected centralizer of a twisted point is fixed by it. -/
theorem N_le_centralizer {G : GroupScheme (Spec (CommRingCat.of F))}
    {M : IntegralModel ↥𝒪[F] F G} {X : Type v} {B : TwistedSpace (G.affinePoints 𝔸) X}
    (T : HyperspecialTwistData M B) : T.N ≤ B.centralizer T.base := by
  rintro _ ⟨d, rfl⟩
  rw [mem_centralizer_iff]
  change (B.ad T.base).toMonoidHom _ = _
  rw [T.action, ← affinePointsTarget_comp_apply, IsConnectedFixed.comp_eq T.neutral]

/-- The connected centralizer has finite index in `I`. -/
theorem relIndex_N_ne_zero {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {M : IntegralModel ↥𝒪[F] F G} {X : Type v}
    {B : TwistedSpace (G.affinePoints 𝔸) X} (T : HyperspecialTwistData M B) :
    T.N.relIndex (twistIsotropy (B.ad T.base).toMonoidHom T.N) ≠ 0 := by
  have hfl := (twistCentralLifts F G hG T.α _ T.m (CharZeroLocalField.residueChar_prime F)
    T.pos T.tame T.power T.D T.i T.neutral).1
  rw [T.action]
  exact @Subgroup.index_ne_zero_of_finite _ _ _ hfl

variable {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

/-- The neutral fixed torus lies in the connected centralizer. -/
theorem fixedTorus_le_N (Q : DiagramUnramified O ε) :
    (affinePointsTarget Q.torus.W.toGrp (Q.torus.w ≫ Q.pair.s) 𝔸).range ≤ Q.point.twist.N := by
  rintro _ ⟨v, rfl⟩
  refine ⟨affinePointsTarget Q.torus.W.toGrp Q.torus.a 𝔸 v, ?_⟩
  rw [← affinePointsTarget_comp_apply, Q.torus.square]

/-- Fixed central points of the connected centralizer lie in the neutral fixed torus. -/
theorem twistCenter_inf_N_le (Q : DiagramUnramified O ε) :
    twistCenter (B.ad Q.point.twist.base).toMonoidHom ⊓ Q.point.twist.N ≤
      (affinePointsTarget Q.torus.W.toGrp (Q.torus.w ≫ Q.pair.s) 𝔸).range := by
  rintro x ⟨hxC, d, rfl⟩
  have := IsConnectedFixed.mono_hom Q.point.twist.neutral
  have h := mem_range_of_mem_center_affine Q.point.twist.i Q.point.red Q.torus.a
    Q.torus.maximal (affinePointsTarget_injective Q.point.twist.i) d hxC.1
  rwa [Q.torus.square] at h

/-- Every fixed point of the stable torus is a fixed central point times a point of the
neutral fixed torus. -/
theorem exists_twistCenter_mul_mem (hpin : D.HasPinning) (Q : DiagramUnramified O ε) :
    ∀ x ∈ (affinePointsTarget Q.pair.S.toGrp Q.pair.s 𝔸).range,
      x ∈ B.centralizer Q.point.twist.base →
      ∃ c ∈ twistCenter (B.ad Q.point.twist.base).toMonoidHom,
        c⁻¹ * x ∈ (affinePointsTarget Q.torus.W.toGrp (Q.torus.w ≫ Q.pair.s) 𝔸).range := by
  have hGa : IsAffineHom D.G.X.hom := D.redG.isAffineHom
  obtain ⟨p, θ, c, hθ1, hc2⟩ := hpin
  have hβ : Q.pair.β.asIso.hom ≫ Q.pair.s = Q.pair.s ≫ Q.point.twist.α.asIso.hom :=
    Q.point.restrict.symm
  have hsmono : Mono Q.pair.s.hom.hom := Q.pair.maxS.2.1.mono_overHom
  have heg : CommGroupScheme.groupHom (Q.pair.c ≪≫ c).hom ≫ p.inclusion =
      (GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map Q.pair.s ≫
        (((GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).obj D.G).innerIso
          (GeometricLie.sectionOver (SeparableClosure F)
            (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 Q.pair.g₀))).hom := by
    change (CommGroupScheme.groupHom Q.pair.c.hom ≫ CommGroupScheme.groupHom c.hom) ≫
      p.inclusion = _
    rw [Category.assoc, hc2]
    exact Q.pair.conjG
  have he := groupHom_trans_torusIso p θ Q.pair.c c
    ((GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map D.t)
    ((GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map D.θ.asIso.hom)
    ((GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map D.α.asIso.hom)
    ((GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map Q.pair.β.asIso.hom)
    (by rw [hθ1, Functor.mapIso_hom]) hc2
    (by rw [← Functor.map_comp, D.restrict, Functor.map_comp]) Q.intertwine
  rintro _ ⟨y, rfl⟩ hx
  have hy : affinePointsTarget Q.pair.S.toGrp Q.pair.β.asIso.hom 𝔸 y = y := by
    apply affinePointsTarget_injective Q.pair.s
    rw [← affinePointsTarget_comp_apply, hβ, affinePointsTarget_comp_apply]
    have h : (B.ad Q.point.twist.base).toMonoidHom (affinePointsTarget Q.pair.S.toGrp Q.pair.s 𝔸 y) =
        affinePointsTarget Q.pair.S.toGrp Q.pair.s 𝔸 y :=
      ((mem_centralizer_iff B) _ Q.point.twist.base).mp hx
    rw [Q.point.twist.action] at h
    exact h
  obtain ⟨u, hu⟩ := exists_mul_inv_mem_center_affine D.redG Q.pair.s Q.pair.maxS
    Q.point.twist.α Q.point.twist.pos Q.point.twist.power Q.pair.β hβ Q.torus.w Q.torus.fixed
    p θ (Q.pair.c ≪≫ c) _ heg he y hy
  exact exists_twistCenter_of_mul_inv B _ _ _ (fixedTorus_le_N Q)
    (N_le_centralizer Q.point.twist) hx ⟨u, rfl⟩ hu

end Diagram

end DiagramTorusComponents

open scoped MonObj in
open DiagramTorusComponents in
/-- **Components of the fixed torus in a matching diagram.** On geometric points the
`η`-fixed points of the stable torus `S` are the fixed center times the neutral fixed torus
`W`, and for every translate `s(a) η` with commutative centralizer, that centralizer is
`C W`, lies in `I`, meets the connected centralizer in `W`, and has `W` as torus part. -/
theorem diagramTorusComponents : DiagramTorusComponentsStatement.{u, v, l} := by
  intro F _ _ _ _ _ D hpin A Z X B O ε Q T s W C
  have hGa : IsAffineHom D.G.X.hom := D.redG.isAffineHom
  have hW : IsTorus Q.torus.W.toGrp := Q.torus.maximal.1
  have hR : ∀ x ∈ s.range, ∀ y ∈ s.range, Commute x y := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    change s a * s b = s b * s a
    rw [← map_mul, ← map_mul, mul_comm]
  have hWR : W ≤ s.range := by
    rintro _ ⟨v, rfl⟩
    exact ⟨affinePointsTarget Q.torus.W.toGrp Q.torus.w A v,
      (affinePointsTarget_comp_apply Q.torus.w Q.pair.s v).symm⟩
  have hcent : ∀ g, (∀ w ∈ W, Commute g w) → g ∈ s.range := fun g hg =>
    mem_range_of_commute_affine Q.pair.s Q.torus.w hW Q.torus.centralizer g fun v => hg _ ⟨v, rfl⟩
  obtain ⟨h1, h2⟩ := core B T.base s.range W T.N hR hWR (fixedTorus_le_N Q)
    (N_le_centralizer T) hcent (twistCenter_inf_N_le Q) (relIndex_N_ne_zero D.redG T)
    (hasAllRoots_range_affine hW _) (exists_twistCenter_mul_mem hpin Q)
  exact ⟨h1, fun a hcomm => h2 (s a) ⟨a, rfl⟩ hcomm⟩

end Langlands.Endoscopy.Weighted
