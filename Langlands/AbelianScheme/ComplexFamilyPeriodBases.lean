import Langlands.AbelianScheme.ComplexFamilyPeriods

/-! # Integral period bases of complex abelian families -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits
open Set Filter Topology Metric Matrix
open _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme.ComplexFamily

open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.PointManifold
open Langlands.Analysis.AdaptedChart Langlands.Analysis.LocalGroupLaw

attribute [local instance] rationalSchemeTopology

/-- Complex scalar multiplication by a real number on `ℂⁿ` is real scalar multiplication. -/
theorem ofReal_smul_pi {d : ℕ} (t : ℝ) (x : Fin d → ℂ) : ((t : ℂ)) • x = t • x := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]

/-- A function on a subset is continuous if it is the restriction of a function continuous at
every point of the subset. -/
theorem continuous_subtype_of_continuousAt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set X} {G : X → Y} (h : ∀ q ∈ U, ContinuousAt G q) : Continuous fun q : U => G q.1 :=
  continuous_iff_continuousAt.2 fun q =>
    ContinuousAt.comp (g := G) (f := Subtype.val) (h q.1 q.2) continuous_subtype_val.continuousAt

/-- Constant multiples of a function continuous at a point, in lambda form. -/
theorem continuousAt_fun_const_smul {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] {G : X → E} {x : X} (c : ℂ) (h : ContinuousAt G x) :
    ContinuousAt (fun y => c • G y) x := by
  fun_prop

variable {S : Over ComplexBase} {A : AbelianScheme S.left}

/-! ## Endomorphisms on the total space -/

/-- An endomorphism of the abelian scheme, acting on the total space. -/
def endTot (f : A ⟶ A) : complexAbelianTotal A ⟶ complexAbelianTotal A :=
  Over.homMk (AbelianScheme.hom f) (by
    change ((AbelianScheme.groupHom f).hom.hom.left ≫ A.X.hom) ≫ S.hom = A.X.hom ≫ S.hom
    rw [Over.w])

/-- The base change of an endomorphism acts on the fibre points as the endomorphism of the total
space. -/
theorem fiberPoint_map (f : A ⟶ A) (q : RationalPoint ℂ S)
    (x : ComplexPoints (complexAbelianFiber A q)) :
    complexAbelianFiberPoint A q (complexPointMap ((AbelianScheme.baseChange q.left).map f) x) =
      complexAbelianFiberPoint A q x ≫ endTot f := by
  apply Over.OverMorphism.ext
  change (x.toMul ≫ (AbelianScheme.groupHom ((AbelianScheme.baseChange q.left).map f)).hom.hom).left
      ≫ pullback.fst A.X.hom q.left =
    (x.toMul.left ≫ pullback.fst A.X.hom q.left) ≫ AbelianScheme.hom f
  rw [Over.comp_left, Category.assoc, Category.assoc]
  congr 1
  exact pullback.lift_fst _ _ _

variable {p : RationalPoint ℂ S} {D : ChartData A p}

namespace ChartData.Window

variable (W : D.Window)

/-! ## Linear families intertwined with a continuous map -/

section Intertwining

variable {g : RationalPoint ℂ (complexAbelianTotal A) → RationalPoint ℂ (complexAbelianTotal A)}

/-- The logarithm of the image under `g` of the fibre exponential. -/
def lgComp (g : RationalPoint ℂ (complexAbelianTotal A) → RationalPoint ℂ (complexAbelianTotal A))
    (x : RationalPoint ℂ S × D.K) : D.K :=
  W.lg (g (W.expTot x.1 x.2))

/-- The pairs over which `lgComp` is defined by the local logarithm. -/
def compDom (g : RationalPoint ℂ (complexAbelianTotal A) → RationalPoint ℂ (complexAbelianTotal A)) :
    Set (RationalPoint ℂ S × D.K) :=
  {x | x.1 ∈ W.qball ∧ g (W.expTot x.1 x.2) ∈ W.tball}

theorem continuousAt_gExp (hg : Continuous g) {x : RationalPoint ℂ S × D.K} (hx : x.1 ∈ W.qball) :
    ContinuousAt (fun y : RationalPoint ℂ S × D.K => g (W.expTot y.1 y.2)) x :=
  ContinuousAt.comp (g := g) (f := fun y : RationalPoint ℂ S × D.K => W.expTot y.1 y.2)
    hg.continuousAt (W.continuousAt_exp hx x.2)

theorem isOpen_compDom (hg : Continuous g) : IsOpen (W.compDom g) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  filter_upwards [(W.isOpen_qball.preimage continuous_fst).mem_nhds hx.1,
    (W.continuousAt_gExp hg hx.1).preimage_mem_nhds (W.isOpen_tball.mem_nhds hx.2)] with y h1 h2
  exact ⟨h1, h2⟩

theorem continuousAt_lgComp (hg : Continuous g) {x : RationalPoint ℂ S × D.K}
    (hx : x ∈ W.compDom g) : ContinuousAt (W.lgComp g) x :=
  ContinuousAt.comp (g := W.lg) (f := fun y : RationalPoint ℂ S × D.K => g (W.expTot y.1 y.2))
    (W.continuousOn_lg.continuousAt (W.isOpen_tball.mem_nhds hx.2)) (W.continuousAt_gExp hg hx.1)

variable {φ : RationalPoint ℂ S → D.K →ₗ[ℂ] D.K}

theorem exp_lgComp_sub (hφ : ∀ q ∈ W.qball, ∀ v, W.expTot q (φ q v) = g (W.expTot q v))
    {q : RationalPoint ℂ S} {v : D.K} (hx : (q, v) ∈ W.compDom g) :
    W.exp q (W.lgComp g (q, v) - φ q v) = 0 := by
  have hz : g (W.expTot q v) ≫ proj A = q := by
    rw [← hφ q hx.1 v]
    exact W.expTot_proj q _
  have h := (W.exp_lg hx.1 hx.2 hz).2
  rw [W.exp_sub hx.1]
  change W.exp q (W.lg (g (W.expTot q v))) - _ = 0
  rw [h, ← hφ q hx.1 v, expTot, toFiber_fiberPoint, sub_self]

theorem expTot_zero {q : RationalPoint ℂ S} (hq : q ∈ W.qball) :
    W.expTot q 0 = q ≫ zeroSec A := by
  rw [expTot, W.exp_zero hq, fiberPoint_zero]

theorem mem_compDom_zero (hφ : ∀ q ∈ W.qball, ∀ v, W.expTot q (φ q v) = g (W.expTot q v))
    {q : RationalPoint ℂ S} (hq : q ∈ W.qball) : (q, (0 : D.K)) ∈ W.compDom g := by
  refine ⟨hq, ?_⟩
  change g (W.expTot q 0) ∈ W.tball
  rw [← hφ q hq 0, map_zero, W.expTot_zero hq]
  exact W.zeroSec_mem_tball hq

theorem lgComp_zero (hφ : ∀ q ∈ W.qball, ∀ v, W.expTot q (φ q v) = g (W.expTot q v))
    {q : RationalPoint ℂ S} (hq : q ∈ W.qball) : W.lgComp g (q, 0) = 0 := by
  change W.lg (g (W.expTot q 0)) = 0
  rw [← hφ q hq 0, map_zero, W.expTot_zero hq, W.lg_zeroSec hq]

/-- Near a base point, the linear family agrees with the logarithm of `g` on small vectors. -/
theorem exists_eq_lgComp (hg : Continuous g)
    (hφ : ∀ q ∈ W.qball, ∀ v, W.expTot q (φ q v) = g (W.expTot q v))
    {q₀ : RationalPoint ℂ S} (hq₀ : q₀ ∈ W.qball) :
    ∃ U ∈ 𝓝 q₀, ∃ δ > 0, ∀ q ∈ U, ∀ v ∈ ball (0 : D.K) δ,
      (q, v) ∈ W.compDom g ∧ φ q v = W.lgComp g (q, v) := by
  obtain ⟨U, hU, V, hV, hUV⟩ :=
    mem_nhds_prod_iff.1 ((W.isOpen_compDom hg).mem_nhds (W.mem_compDom_zero hφ hq₀))
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨U, hU, δ, hδ, fun q hq v hv => ?_⟩
  have hmem : ∀ w ∈ ball (0 : D.K) δ, (q, w) ∈ W.compDom g := fun w hw =>
    hUV (Set.mk_mem_prod hq (hδV hw))
  refine ⟨hmem v hv, ?_⟩
  have hqb : q ∈ W.qball := (hmem 0 (mem_ball_self hδ)).1
  have hcont : ContinuousOn (fun w => W.lgComp g (q, w) - φ q w) (ball (0 : D.K) δ) := by
    intro w hw
    refine ContinuousAt.continuousWithinAt (ContinuousAt.sub ?_
      (φ q).continuous_of_finiteDimensional.continuousAt)
    exact ContinuousAt.comp (g := W.lgComp g) (f := fun w => (q, w))
      (W.continuousAt_lgComp hg (hmem w hw)) (continuousAt_const.prodMk continuousAt_id)
  have hmaps : MapsTo (fun w => W.lgComp g (q, w) - φ q w) (ball (0 : D.K) δ)
      {k : D.K | W.exp q k = 0} := fun w hw => W.exp_lgComp_sub hφ (hmem w hw)
  have hc : W.lgComp g (q, v) - φ q v = W.lgComp g (q, 0) - φ q 0 :=
    (convex_ball (0 : D.K) δ).isPreconnected.constant_of_mapsTo (W.isDiscrete_ker hqb) hcont
      hmaps hv (mem_ball_self hδ)
  rw [W.lgComp_zero hφ hqb, map_zero, sub_zero] at hc
  exact (sub_eq_zero.1 hc).symm

/-- A linear family intertwining the fibre exponentials with a continuous map of the total space
is continuous in the base point. -/
theorem continuousAt_apply (hg : Continuous g)
    (hφ : ∀ q ∈ W.qball, ∀ v, W.expTot q (φ q v) = g (W.expTot q v))
    {q₀ : RationalPoint ℂ S} (hq₀ : q₀ ∈ W.qball) {u : RationalPoint ℂ S → D.K}
    (hu : ContinuousAt u q₀) : ContinuousAt (fun q => φ q (u q)) q₀ := by
  obtain ⟨U, hU, δ, hδ, hUδ⟩ := W.exists_eq_lgComp hg hφ hq₀
  obtain ⟨N, hN, hNb⟩ := exists_nat_bound (x := ‖u q₀‖ + 1) (c := δ) hδ
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hw : ContinuousAt (fun q => (N : ℂ)⁻¹ • u q) q₀ := by fun_prop
  have h0 : (N : ℂ)⁻¹ • u q₀ ∈ ball (0 : D.K) δ := by
    rw [mem_ball_zero_iff, norm_natCast_inv_smul, div_lt_iff₀ hNr]
    linarith
  have hsmall : ∀ᶠ q in 𝓝 q₀, (N : ℂ)⁻¹ • u q ∈ ball (0 : D.K) δ :=
    hw.preimage_mem_nhds (isOpen_ball.mem_nhds h0)
  have heq : (fun q => (N : ℂ) • W.lgComp g (q, (N : ℂ)⁻¹ • u q)) =ᶠ[𝓝 q₀]
      fun q => φ q (u q) := by
    filter_upwards [hU, hsmall] with q hq hs
    rw [← (hUδ q hq _ hs).2, ← map_smul, smul_smul, mul_inv_cancel₀ hN0, one_smul]
  have hc : ContinuousAt (fun q => W.lgComp g (q, (N : ℂ)⁻¹ • u q)) q₀ :=
    ContinuousAt.comp (g := W.lgComp g) (f := fun q => (q, (N : ℂ)⁻¹ • u q))
      (W.continuousAt_lgComp hg (hUδ q₀ (mem_of_mem_nhds hU) _ h0).1) (continuousAt_id.prodMk hw)
  exact (continuousAt_fun_const_smul (N : ℂ) hc).congr heq

end Intertwining

/-! ## The transported differentials of endomorphisms -/

/-- The differential of the base change of `f` to the fibre over `q`, transported to the fibre
direction by the comparison with the complex exponential of the system. -/
def endLin (u : ComplexExponentialSystem) (f : A ⟶ A) (q : RationalPoint ℂ S) :
    D.K →ₗ[ℂ] D.K := by
  classical
  exact if hq : q ∈ W.qball then
    (W.cmpEquiv hq (u.obj _)).toLinearMap ∘ₗ
      u.coordinateDifferential ((AbelianScheme.baseChange q.left).map f) ∘ₗ
        (W.cmpEquiv hq (u.obj _)).symm.toLinearMap
  else 0

theorem endLin_apply (u : ComplexExponentialSystem) (f : A ⟶ A) {q : RationalPoint ℂ S}
    (hq : q ∈ W.qball) (v : D.K) :
    W.endLin u f q v = W.cmpEquiv hq (u.obj _)
      (u.coordinateDifferential ((AbelianScheme.baseChange q.left).map f)
        ((W.cmpEquiv hq (u.obj _)).symm v)) := by
  rw [endLin, dite_eq_left hq]
  rfl

theorem expTot_endLin (u : ComplexExponentialSystem) (f : A ⟶ A) {q : RationalPoint ℂ S}
    (hq : q ∈ W.qball) (v : D.K) : W.expTot q (W.endLin u f q v) = W.expTot q v ≫ endTot f := by
  have hnat := u.naturality ((AbelianScheme.baseChange q.left).map f)
    ((W.cmpEquiv hq (u.obj (complexAbelianFiber A q))).symm v)
  have hT := W.exp_cmpEquiv hq ((W.cmpEquiv hq (u.obj (complexAbelianFiber A q))).symm v)
  rw [LinearEquiv.apply_symm_apply] at hT
  rw [W.endLin_apply u f hq, expTot, expTot, W.exp_cmpEquiv hq, ← fiberPoint_map, hT]
  exact congrArg _ hnat

/-! ## Integral bases from frames -/

namespace Frame

variable {W} {r : ℕ} (F : W.Frame r)

/-- The base points over which the lattice sections form an integral basis of the kernel. -/
def Gen (q : RationalPoint ℂ S) : Prop :=
  q ∈ F.good ∧ ∀ s ∈ Icc (0 : Fin r → ℝ) 1, q ∈ F.good →
    W.exp q (∑ j, (s j : ℂ) • F.sec j q) = 0 → ∃ n : Fin r → ℤ, s = fun j => (n j : ℝ)

theorem eventually_gen [IsSeparated S.hom] : ∀ᶠ q in 𝓝 p, F.Gen q :=
  Filter.Eventually.and (F.isOpen_good.mem_nhds F.mem_good_self) F.eventually_forall_int

/-- Real coordinates with respect to the lattice sections. -/
def coords (q : RationalPoint ℂ S) (k : D.K) : Fin r → ℝ := (F.mat q)⁻¹ *ᵥ F.κ k

theorem eq_sum_coords {q : RationalPoint ℂ S} (hq : q ∈ F.good) (k : D.K) :
    k = ∑ j, (F.coords q k j : ℂ) • F.sec j q := by
  refine F.κ_injective ?_
  rw [F.kappa_sum]
  change F.κ k = F.mat q *ᵥ ((F.mat q)⁻¹ *ᵥ F.κ k)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hq.2),
    Matrix.one_mulVec]

theorem continuousAt_coords {q₀ : RationalPoint ℂ S} (hq₀ : q₀ ∈ F.good)
    {u : RationalPoint ℂ S → D.K} (hu : ContinuousAt u q₀) :
    ContinuousAt (fun q => F.coords q (u q)) q₀ := by
  have hdet : ContinuousAt Ring.inverse (F.mat q₀).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hq₀.2
  have hinv : ContinuousAt (fun q => (F.mat q)⁻¹) q₀ :=
    ContinuousAt.comp (g := Inv.inv) (f := F.mat) (continuousAt_matrix_inv _ hdet)
      (F.continuousAt_mat hq₀.1)
  have hk : ContinuousAt (fun q => F.κ (u q)) q₀ :=
    ContinuousAt.comp (g := F.κ) (f := u) F.continuous_κ.continuousAt hu
  exact ContinuousAt.comp
    (g := fun x : Matrix (Fin r) (Fin r) ℝ × (Fin r → ℝ) => x.1 *ᵥ x.2)
    (f := fun q => ((F.mat q)⁻¹, F.κ (u q)))
    (continuous_fst.matrix_mulVec continuous_snd).continuousAt (hinv.prodMk hk)

variable {q : RationalPoint ℂ S}

theorem Gen.mem_qball (hq : F.Gen q) : q ∈ W.qball := hq.1.1.1

/-- The periods corresponding to the lattice sections. -/
def perVec (hq : F.Gen q) (e : ComplexExponential (complexAbelianFiber A q)) (j : Fin r) :
    e.periodLattice :=
  ⟨(W.cmpEquiv (Gen.mem_qball F hq) e).symm (F.sec j q),
    (W.mem_periodLattice_iff (Gen.mem_qball F hq) _).2
      (by rw [LinearEquiv.apply_symm_apply]; exact F.exp_sec hq.1.1 j)⟩

theorem perVec_coe (hq : F.Gen q) (e : ComplexExponential (complexAbelianFiber A q))
    (j : Fin r) :
    (F.perVec hq e j : Fin e.dimension → ℂ) =
      (W.cmpEquiv (Gen.mem_qball F hq) e).symm (F.sec j q) := rfl

theorem perVec_linearIndependent (hq : F.Gen q)
    (e : ComplexExponential (complexAbelianFiber A q)) : LinearIndependent ℤ (F.perVec hq e) := by
  rw [Fintype.linearIndependent_iff]
  intro n hn
  have h2 : ((∑ j, n j • F.perVec hq e j : e.periodLattice) : Fin e.dimension → ℂ) = 0 := by
    rw [hn]
    rfl
  rw [Submodule.coe_sum] at h2
  have h3 := congrArg (W.cmpEquiv (Gen.mem_qball F hq) e) h2
  simp only [map_sum, SetLike.val_smul, map_zsmul, perVec_coe, LinearEquiv.apply_symm_apply,
    map_zero] at h3
  exact congrFun (F.int_independent hq.1 n h3)

theorem perVec_span (hq : F.Gen q) (e : ComplexExponential (complexAbelianFiber A q)) :
    ⊤ ≤ Submodule.span ℤ (Set.range (F.perVec hq e)) := by
  rintro ⟨w, hw⟩ -
  have hk : W.exp q (W.cmpEquiv (Gen.mem_qball F hq) e w) = 0 :=
    (W.mem_periodLattice_iff (Gen.mem_qball F hq) w).1 hw
  obtain ⟨n, hn⟩ := F.span_sec hq.1 hq.2 _ hk
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨n, Subtype.ext ?_⟩
  rw [Submodule.coe_sum]
  apply (W.cmpEquiv (Gen.mem_qball F hq) e).injective
  simp only [map_sum, SetLike.val_smul, map_zsmul, perVec_coe, LinearEquiv.apply_symm_apply]
  exact hn.symm

/-- The integral basis of the period lattice given by the lattice sections. -/
def perBasis (hq : F.Gen q) (e : ComplexExponential (complexAbelianFiber A q)) :
    Module.Basis (Fin r) ℤ e.periodLattice :=
  Module.Basis.mk (F.perVec_linearIndependent hq e) (F.perVec_span hq e)

theorem perBasis_apply (hq : F.Gen q) (e : ComplexExponential (complexAbelianFiber A q))
    (j : Fin r) :
    (F.perBasis hq e j : Fin e.dimension → ℂ) =
      (W.cmpEquiv (Gen.mem_qball F hq) e).symm (F.sec j q) := by
  rw [perBasis, Module.Basis.mk_apply, perVec_coe]

/-- The real coordinates in the real basis of a period basis are the real coordinates with
respect to the lattice sections. -/
theorem equivFun_ofZLatticeBasis (hq : F.Gen q) (e : ComplexExponential (complexAbelianFiber A q))
    (k : D.K) :
    ((F.perBasis hq e).ofZLatticeBasis ℝ e.periodLattice).equivFun
      ((W.cmpEquiv (Gen.mem_qball F hq) e).symm k) = F.coords q k := by
  have h : (W.cmpEquiv (Gen.mem_qball F hq) e).symm k =
      ((F.perBasis hq e).ofZLatticeBasis ℝ e.periodLattice).equivFun.symm (F.coords q k) := by
    rw [Module.Basis.equivFun_symm_apply]
    conv_lhs => rw [F.eq_sum_coords hq.1 k]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Module.Basis.ofZLatticeBasis_apply, F.perBasis_apply, ofReal_smul_pi]
  rw [h, LinearEquiv.apply_symm_apply]

/-- The matrix of multiplication by `i` in a period basis. -/
theorem complexStructure_eq (hq : F.Gen q) (e : ComplexExponential (complexAbelianFiber A q))
    (i j : Fin r) :
    complexStructureInPeriodBasis e (F.perBasis hq e) i j =
      F.coords q (Complex.I • F.sec j q) i := by
  have hsingle : ((F.perBasis hq e).ofZLatticeBasis ℝ e.periodLattice).equivFun.symm
      (Pi.single j 1) = (F.perBasis hq e).ofZLatticeBasis ℝ e.periodLattice j := by
    rw [Module.Basis.equivFun_symm_apply]
    simp [Pi.single_apply]
  change ((F.perBasis hq e).ofZLatticeBasis ℝ e.periodLattice).equivFun
    (Complex.I • ((F.perBasis hq e).ofZLatticeBasis ℝ e.periodLattice).equivFun.symm
      (Pi.single j 1)) i = _
  rw [hsingle, Module.Basis.ofZLatticeBasis_apply, F.perBasis_apply, ← map_smul,
    F.equivFun_ofZLatticeBasis]

/-- The entries of the matrix of an endomorphism in a period basis. -/
theorem endMatrix_eq (hq : F.Gen q) (u : ComplexExponentialSystem) (f : A ⟶ A) (i j : Fin r) :
    (((F.perBasis hq (u.obj _)).repr (u.periodMap ((AbelianScheme.baseChange q.left).map f)
      (F.perBasis hq (u.obj _) j)) i : ℤ) : ℝ) =
      F.coords q (W.endLin u f q (F.sec j q)) i := by
  rw [← Module.Basis.ofZLatticeBasis_repr_apply ℝ, ← Module.Basis.equivFun_apply]
  have h : ((u.periodMap ((AbelianScheme.baseChange q.left).map f)
      (F.perBasis hq (u.obj _) j)) : Fin _ → ℂ) =
      (W.cmpEquiv (Gen.mem_qball F hq) (u.obj _)).symm (W.endLin u f q (F.sec j q)) := by
    rw [W.endLin_apply u f (Gen.mem_qball F hq), LinearEquiv.symm_apply_apply]
    change u.coordinateDifferential ((AbelianScheme.baseChange q.left).map f)
      (F.perBasis hq (u.obj (complexAbelianFiber A q)) j :
        Fin (u.obj (complexAbelianFiber A q)).dimension → ℂ) = _
    rw [F.perBasis_apply]
  rw [h, F.equivFun_ofZLatticeBasis]

/-- The torsion section of level `n` attached to a period basis vector. -/
theorem fiberPoint_torsion (hq : F.Gen q) (u : ComplexExponentialSystem) (n : ℕ) (hn : 0 < n)
    (i : Fin r) :
    complexAbelianFiberPoint A q
      (GroupScheme.Tate.toSection (complexAbelianFiber A q).toGrp complexTest n
        ((u.obj (complexAbelianFiber A q)).periodTorsionMap n hn (F.perBasis hq _ i))) =
      W.expTot q ((n : ℂ)⁻¹ • F.sec i q) := by
  rw [ComplexExponential.toSection_periodTorsionMap, F.perBasis_apply, ← map_smul,
    ← W.exp_cmpEquiv (Gen.mem_qball F hq), LinearEquiv.apply_symm_apply]
  rfl

end Frame

end ChartData.Window

end Langlands.AbelianScheme.ComplexFamily
