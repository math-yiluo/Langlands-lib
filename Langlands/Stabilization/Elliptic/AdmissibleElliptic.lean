import Langlands.Stabilization.Elliptic.RationalTransferSteps
import Langlands.Stabilization.Elliptic.DualModelCentreProof
import Langlands.Stabilization.Elliptic.RegularTransferReduction
import Langlands.Endoscopy.LocalDuality.NormalizerCocycleLiftProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof
import Mathlib.Algebra.Category.Grp.Injective

/-! # Ellipticity transported by a rational admissible isomorphism of tori -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Multiplicative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace AdmissibleElliptic

section Lift

variable {Γ Λ₁ Λ : Type*} [Group Γ] [AddCommGroup Λ₁] [AddCommGroup Λ]

/-- A homomorphism trivial on a subgroup of finite index has finite image. -/
theorem finite_range_of_trivial_on {E : Type*} [Monoid E] (ρ : Γ →* E) (N : Subgroup Γ)
    [N.FiniteIndex] (h : ∀ g ∈ N, ρ g = 1) : (Set.range ρ).Finite := by
  refine (Set.finite_range fun q : Γ ⧸ N => ρ q.out).subset ?_
  rintro _ ⟨σ, rfl⟩
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N σ
  refine ⟨(σ : Γ ⧸ N), ?_⟩
  change ρ (Quotient.out (σ : Γ ⧸ N)) = ρ σ
  rw [hn, map_mul, h n n.property, mul_one]

/-- A rational valued additive map on a finitely generated group becomes integral after
multiplication by a nonzero natural number. -/
theorem exists_int_multiple [Module.Finite ℤ Λ] (ν : Λ →+ ℚ) :
    ∃ (d : ℕ) (μ : Λ →+ ℤ), d ≠ 0 ∧ ∀ x, (μ x : ℚ) = d * ν x := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := Λ)
  let d : ℕ := ∏ x ∈ s, (ν x).den
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => (ν x).den_nz
  let P : Submodule ℤ Λ :=
    { carrier := {x | ∃ k : ℤ, (k : ℚ) = d * ν x}
      add_mem' := by
        rintro x y ⟨k, hk⟩ ⟨l, hl⟩
        exact ⟨k + l, by rw [Int.cast_add, hk, hl, map_add, mul_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c x ⟨k, hk⟩
        refine ⟨c * k, ?_⟩
        rw [map_zsmul, zsmul_eq_mul, Int.cast_mul, hk]
        ring }
  have hsP : (s : Set Λ) ⊆ P := by
    intro g hg
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun x => (ν x).den) hg
    refine ⟨m * (ν g).num, ?_⟩
    have hd' : (d : ℚ) = ((ν g).den : ℚ) * m := by exact_mod_cast hm
    rw [hd', Int.cast_mul, ← Rat.mul_den_eq_num, Int.cast_natCast]
    ring
  have hP : ∀ x, ∃ k : ℤ, (k : ℚ) = d * ν x := by
    intro x
    have hle := Submodule.span_le.mpr hsP
    rw [hs] at hle
    exact hle Submodule.mem_top
  choose k hk using hP
  refine ⟨d, { toFun := k, map_zero' := ?_, map_add' := ?_ }, hd, hk⟩
  · have h0 := hk 0
    rw [map_zero, mul_zero] at h0
    exact_mod_cast h0
  · intro x y
    have hxy := hk (x + y)
    rw [map_add, mul_add, ← hk x, ← hk y] at hxy
    exact_mod_cast hxy

/-- A functional on a sublattice, invariant under a group acting with finite image,
extends after multiplication by a nonzero integer to an invariant functional. -/
theorem exists_invariant_extension [Module.Finite ℤ Λ]
    (ρ₁ : Γ →* (Λ₁ →ₗ[ℤ] Λ₁)) (ρ : Γ →* (Λ →ₗ[ℤ] Λ)) (hfin : (Set.range ρ).Finite)
    (i : Λ₁ →ₗ[ℤ] Λ) (hi : Function.Injective i) (hcomm : ∀ σ y, ρ σ (i y) = i (ρ₁ σ y))
    (φ : Λ₁ →ₗ[ℤ] ℤ) (hφ : ∀ σ y, φ (ρ₁ σ y) = φ y) :
    ∃ (N : ℤ) (μ : Λ →+ ℤ), N ≠ 0 ∧ (∀ σ x, μ (ρ σ x) = μ x) ∧ ∀ y, μ (i y) = N * φ y := by
  obtain ⟨ψ, hψ⟩ := Module.Baer.extension_property_addMonoidHom (Module.Baer.of_divisible ℚ)
    i.toAddMonoidHom hi ((Int.castAddHom ℚ).comp φ.toAddMonoidHom)
  have hψi : ∀ y, ψ (i y) = φ y := fun y => DFunLike.congr_fun hψ y
  let ν : Λ →+ ℚ := ∑ g ∈ hfin.toFinset, ψ.comp g.toAddMonoidHom
  have hν : ∀ x, ν x = ∑ g ∈ hfin.toFinset, ψ (g x) := fun x => by
    simp only [ν, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe]
  have hνinv : ∀ σ x, ν (ρ σ x) = ν x := by
    intro σ x
    rw [hν, hν]
    refine Finset.sum_nbij' (fun g => g * ρ σ) (fun g => g * ρ σ⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro g hg
      simp only [Set.Finite.mem_toFinset] at hg ⊢
      obtain ⟨τ, rfl⟩ := hg
      exact ⟨τ * σ, map_mul ρ τ σ⟩
    · intro g hg
      simp only [Set.Finite.mem_toFinset] at hg ⊢
      obtain ⟨τ, rfl⟩ := hg
      exact ⟨τ * σ⁻¹, map_mul ρ τ σ⁻¹⟩
    · intro g _
      rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    · intro g _
      rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
    · intro g _
      rfl
  have hνi : ∀ y, ν (i y) = hfin.toFinset.card * φ y := by
    intro y
    rw [hν, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [Set.Finite.mem_toFinset] at hg
    obtain ⟨τ, rfl⟩ := hg
    rw [hcomm, hψi, hφ]
  have hT : hfin.toFinset.card ≠ 0 := by
    refine Finset.card_ne_zero_of_mem (a := ρ 1) ?_
    rw [Set.Finite.mem_toFinset]
    exact ⟨1, rfl⟩
  obtain ⟨d, μ, hd, hμ⟩ := exists_int_multiple ν
  refine ⟨d * hfin.toFinset.card, μ, ?_, fun σ x => ?_, fun y => ?_⟩
  · exact mul_ne_zero (by exact_mod_cast hd) (by exact_mod_cast hT)
  · have h := hμ (ρ σ x)
    rw [hνinv, ← hμ x] at h
    exact_mod_cast h
  · have h := hμ (i y)
    rw [hνi] at h
    have h' : ((μ (i y) : ℤ) : ℚ) = ((d * hfin.toFinset.card * φ y : ℤ) : ℚ) := by
      rw [h]; push_cast; ring
    exact_mod_cast h'

end Lift

/-- The one-parameter family of complex points of a dual torus attached to an integral
functional on the cocharacters: `x ↦ exp (s μ(x))`. -/
def expPoint {Λ : Type*} [AddCommGroup Λ] (μ : Λ →+ ℤ) (s : ℂ) : Multiplicative Λ →* ℂˣ where
  toFun x := Units.mk0 (Complex.exp (s * μ x.toAdd)) (Complex.exp_ne_zero _)
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [mul_add, Complex.exp_add]

theorem expPoint_val {Λ : Type*} [AddCommGroup Λ] (μ : Λ →+ ℤ) (s : ℂ) (x : Λ) :
    (expPoint μ s (ofAdd x) : ℂ) = Complex.exp (s * μ x) := rfl

theorem expPoint_mul_neg {Λ : Type*} [AddCommGroup Λ] (μ : Λ →+ ℤ) (s : ℂ) :
    expPoint μ s * expPoint μ (-s) = 1 := by
  ext x
  change Complex.exp (s * μ x) * Complex.exp (-s * μ x) = 1
  rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]

theorem expPoint_comp {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ'] (μ : Λ →+ ℤ)
    (g : Λ' →+ Λ) (s : ℂ) (y : Λ') :
    ((expPoint μ s).comp g.toMultiplicative (ofAdd y) : ℂ) = Complex.exp (s * μ (g y)) := rfl

theorem expPoint_comp_eq_self {Λ : Type*} [AddCommGroup Λ] (μ : Λ →+ ℤ) (g : Λ →+ Λ)
    (hg : ∀ x, μ (g x) = μ x) (s : ℂ) : (expPoint μ s).comp g.toMultiplicative = expPoint μ s := by
  refine MonoidHom.ext fun x => Units.ext ?_
  change Complex.exp (s * μ (g x.toAdd)) = Complex.exp (s * μ x.toAdd)
  rw [hg]

theorem expPoint_comp_eq_one {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ'] (μ : Λ →+ ℤ)
    (g : Λ' →+ Λ) (hg : ∀ x, μ (g x) = 0) (s : ℂ) :
    (expPoint μ s).comp g.toMultiplicative = 1 := by
  refine MonoidHom.ext fun x => Units.ext ?_
  change Complex.exp (s * μ (g x.toAdd)) = 1
  rw [hg, Int.cast_zero, mul_zero, Complex.exp_zero]

theorem expPoint_zero {Λ : Type*} [AddCommGroup Λ] (μ : Λ →+ ℤ) : expPoint μ 0 = 1 := by
  ext x
  change Complex.exp (0 * μ x) = 1
  rw [zero_mul, Complex.exp_zero]

theorem commute_of_conj {Gp : Type*} [Group Gp] {h g g' : Gp}
    (hc1 : g * g'⁻¹ * h = h * (g * g'⁻¹)) (hc2 : g' * h * g'⁻¹ = h) : g * h = h * g := by
  have hc2' : g' * h = h * g' := mul_inv_eq_iff_eq_mul.mp hc2
  calc g * h = (g * g'⁻¹) * (g' * h) := by group
    _ = (g * g'⁻¹) * (h * g') := by rw [hc2']
    _ = ((g * g'⁻¹) * h) * g' := by group
    _ = (h * (g * g'⁻¹)) * g' := by rw [hc1]
    _ = h * g := by group

theorem inl_commute {Gp W : Type*} [Group Gp] [Group W] (h : Gp) (y : Gp × W)
    (hc : y.1 * h = h * y.1) : MonoidHom.inl Gp W h * y = y * MonoidHom.inl Gp W h := by
  ext
  · simp [hc]
  · simp

theorem inl_mul_inv_mem {Gp W : Type*} [Group Gp] [Group W] {S : Subgroup (Gp × W)}
    {y : Gp × W} {g' : Gp} (hy : y ∈ S) (hg' : (g', y.2) ∈ S) :
    y.1 * g'⁻¹ ∈ S.comap (MonoidHom.inl Gp W) := by
  rw [Subgroup.mem_comap]
  have : MonoidHom.inl Gp W (y.1 * g'⁻¹) = y * (g', y.2)⁻¹ := by ext <;> simp
  rw [this]
  exact mul_mem hy (inv_mem hg')

end AdmissibleElliptic

open AdmissibleElliptic

set_option maxHeartbeats 1000000 in
/-- Kottwitz (1986), §6.10(b), ellipticity step: a rational maximal torus of the ambient
group admitting a rational admissible isomorphism from an elliptic maximal torus of the
endoscopic group is elliptic. -/
theorem admissibleElliptic : AdmissibleEllipticStatement := by
  intro F _ _ G L M hQS _ A b a f x hx hb φ hφ
  by_contra hne
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, φ y₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (LinearMap.ext h)
  -- the Galois action on the cocharacters of `T_a` has finite image
  have hU : IsTorus a.torus.toGrp := a.isMaximal.1
  have : Module.Finite ℤ (a.lattice (AlgebraicClosure F)) :=
    (isSplitTorus_baseChange_of_isSepClosure a.torus hU).finite_cocharacterLattice
  obtain ⟨L₀, hL₀⟩ := Endoscopy.LocalDuality.NormalizerCocycleLift.exists_finiteGalois_torusAction_eq
    F (AlgebraicClosure F) a.torus hU
  have : L₀.toIntermediateField.fixingSubgroup.FiniteIndex := by
    refine Subgroup.FiniteIndex.mk ?_
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  have hfin : (Set.range (torusAction a)).Finite :=
    finite_range_of_trivial_on (torusAction a) L₀.toIntermediateField.fixingSubgroup
      fun g hg => LinearMap.ext (hL₀ g hg)
  -- an invariant integral functional on `X_*(T_a)` restricting to a multiple of `φ`
  obtain ⟨N, μ, hN, hμinv, hμi⟩ := exists_invariant_extension (scAction a) (torusAction a) hfin
    (a.corootMap (AlgebraicClosure F)) (a.corootMap_injective (AlgebraicClosure F))
    (fun σ y => a.corootMap_galois (AlgebraicClosure F) σ y) φ hφ
  -- the transported functional on `X_*(T_b)`
  let νb : b.lattice (AlgebraicClosure F) →+ ℤ :=
    { toFun := fun v => μ (v ≫ (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map f.hom)
      map_zero' := by simp
      map_add' := fun v v' => by simp [Preadditive.add_comp] }
  have hνbinv : ∀ σ v, νb (torusAction b σ v) = νb v := by
    intro σ v
    change μ (torusAction b σ v ≫ (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map f.hom) = μ (v ≫ (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map f.hom)
    rw [← cocharacter_galois_comp f.hom σ v]
    exact hμinv σ _
  let z : ℂ → TorusDualPoints a := expPoint μ
  let w : ℂ → TorusDualPoints b := expPoint νb
  have hw : ∀ s, dualPullback b a ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map f.hom) (z s) = w s := fun s => MonoidHom.ext fun _ => rfl
  have hzfix : ∀ s σ, (z s).comp (torusAction a σ).toAddMonoidHom.toMultiplicative = z s :=
    fun s σ => expPoint_comp_eq_self μ (torusAction a σ).toAddMonoidHom (hμinv σ) s
  have hwfix : ∀ s σ, (w s).comp (torusAction b σ).toAddMonoidHom.toMultiplicative = w s := by
    intro s σ
    rw [← hw s, ← dualPullback_galois b a f.hom σ (z s), hzfix]
  -- the points `w s` are trivial on the simply connected torus of `H`
  let ν₁ : b.scLattice (AlgebraicClosure F) →ₗ[ℤ] ℤ :=
    (νb.comp (b.corootMap (AlgebraicClosure F)).toAddMonoidHom).toIntLinearMap
  have hν₁ : ν₁ = 0 := by
    refine hb ν₁ fun σ y => ?_
    change νb (b.corootMap _ (scAction b σ y)) = νb (b.corootMap _ y)
    rw [← b.corootMap_galois (AlgebraicClosure F) σ y]
    exact hνbinv σ _
  have hsc : ∀ s, toScDual b (w s) = 1 := by
    intro s
    change (expPoint νb s).comp (b.corootMap (AlgebraicClosure F)).toAddMonoidHom.toMultiplicative = 1
    refine expPoint_comp_eq_one νb (b.corootMap (AlgebraicClosure F)).toAddMonoidHom
      (fun y => ?_) s
    rw [LinearMap.toAddMonoidHom_coe]
    exact DFunLike.congr_fun hν₁ y
  set j := A.model.embed b
  have hcen : ∀ s, j (w s) ∈ Endoscopy.Data.center ⟨L.n, A.D.group, A.connected⟩ := fun s =>
    (dualModelCentre A.model A.quasiSplit.isConnectedReductive b (w s)).mpr (hsc s)
  -- continuity of `s ↦ j (w s)`
  obtain ⟨p, wv, hdiag⟩ := (A.model.isDual b).2.2.1
  have hval : Continuous fun s => (j (w s) : Matrix (Fin L.n) (Fin L.n) ℂ) := by
    have he : ∀ s, (j (w s) : Matrix (Fin L.n) (Fin L.n) ℂ) =
        (↑p⁻¹ : Matrix (Fin L.n) (Fin L.n) ℂ) *
          Matrix.diagonal (fun i => Complex.exp (s * νb (wv i))) *
          (p : Matrix (Fin L.n) (Fin L.n) ℂ) := by
      intro s
      have h1 : (j (w s) : Matrix (Fin L.n) (Fin L.n) ℂ) =
          (↑p⁻¹ : Matrix (Fin L.n) (Fin L.n) ℂ) *
            (↑(p * j (w s) * p⁻¹) : Matrix (Fin L.n) (Fin L.n) ℂ) *
            (p : Matrix (Fin L.n) (Fin L.n) ℂ) := by
        rw [← Units.val_mul, ← Units.val_mul]
        congr 1
        group
      rw [h1, hdiag]
      rfl
    simp only [he]
    refine (continuous_const.matrix_mul (Continuous.matrix_diagonal ?_)).matrix_mul
      continuous_const
    exact continuous_pi fun i =>
      Complex.continuous_exp.comp (continuous_id.mul continuous_const)
  have hinv : ∀ s, (j (w s))⁻¹ = j (w (-s)) := by
    intro s
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← map_mul]
    change j (expPoint νb s * expPoint νb (-s)) = 1
    rw [expPoint_mul_neg, map_one]
  have hcont : Continuous fun s => j (w s) := by
    refine Units.continuous_iff.mpr ⟨hval, ?_⟩
    simp only [hinv]
    exact hval.comp continuous_neg
  -- they lie in the fixed centre of `Ĥ`, hence by ellipticity in the centre of `Ĝ`
  have hZ : ∀ s, j (w s) ∈ Endoscopy.Data.center L := by
    intro s
    have hE := A.elliptic
    unfold Endoscopy.Data.EndoscopicDatum.IsElliptic at hE
    refine hE ((isConnected_range hcont).isPreconnected.subset_connectedComponentIn ?_ ?_
      ⟨s, rfl⟩)
    · refine ⟨0, ?_⟩
      change j (expPoint νb 0) = 1
      rw [expPoint_zero, map_one]
    · rintro _ ⟨s', rfl⟩
      refine ⟨(hcen s').1, fun y hy => ?_⟩
      obtain ⟨g', hg'mem, hg'⟩ := (A.model.isDual b).2.2.2.2.2 y.2
      have hq := inl_mul_inv_mem hy hg'mem
      have hc1 := Subgroup.mem_centralizer_iff.mp (hcen s').2 _ hq
      have hc2 := hg' (w s')
      rw [hwfix] at hc2
      exact inl_commute _ y (commute_of_conj (Gp := ComplexGL L.n) hc1 hc2)
  -- hence the points `z s` are central, so trivial on the simply connected torus of `G`
  have hzc : ∀ s, toScDual a (z s) = 1 := by
    intro s
    refine (dualModelCentre M hQS.isConnectedReductive a (z s)).mp ?_
    have h := hx.2 (z s)
    simp only at h
    change x * A.model.embed b (dualPullback b a ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map f.hom) (z s)) * x⁻¹ = M.embed a (z s) at h
    rw [hw] at h
    rw [← h, Subgroup.mem_centralizer_iff.mp (hZ s).2 x hx.1, mul_inv_cancel_right]
    exact hZ s
  have h1 : (expPoint μ 1).comp
      (a.corootMap (AlgebraicClosure F)).toAddMonoidHom.toMultiplicative = 1 := hzc 1
  have h3 := congrArg Units.val (DFunLike.congr_fun h1 (ofAdd y₀))
  rw [expPoint_comp, MonoidHom.one_apply, Units.val_one, LinearMap.toAddMonoidHom_coe, hμi,
    one_mul] at h3
  have h2 : Complex.exp (((N * φ y₀ : ℤ) : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_intCast]
    exact h3
  rw [← Complex.ofReal_exp, Complex.ofReal_eq_one, Real.exp_eq_one_iff] at h2
  exact mul_ne_zero hN hy₀ (by exact_mod_cast h2)

end Langlands.Stabilization.Elliptic
