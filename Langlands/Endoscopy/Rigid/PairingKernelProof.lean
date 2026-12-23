import Langlands.Endoscopy.Rigid.PairingStatement
import Langlands.Endoscopy.Rigid.KottwitzFields
import Langlands.Endoscopy.LocalDuality.TorusFundamentalProof
import Langlands.ClassFieldTheory.Local.UnramifiedExtensionDegreeProof
import Langlands.GroupScheme.Rational.ReductiveSolvableTorus
import Langlands.GroupScheme.Torus.Geometry
import Langlands.GroupScheme.Torus.MaximalAmbient
import Langlands.GroupScheme.Torus.RationalCocharacterLift
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.SmoothProducts
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Corollary 5.4 of Kaletha 2016: the kernels of the pairing of `H¹_ab` with `π₀(Z(Ĝ̄)⁺)` -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry GroupScheme
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u

namespace PairingKernel

/-! ### Complex characters separate the points of an abelian group -/

/-- `r ↦ e^{2πi r}` on `ℚ`, with values in `ℂˣ` written additively. -/
def expRat : ℚ →+ Additive ℂˣ where
  toFun r := Additive.ofMul
    (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))) (Complex.exp_ne_zero _))
  map_zero' := by
    apply Additive.toMul.injective
    ext
    simp
  map_add' r s := by
    apply Additive.toMul.injective
    ext
    simp [mul_add, Complex.exp_add]

theorem expRat_apply_coe (r : ℚ) :
    ((Additive.toMul (expRat r) : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) :=
  rfl

/-- `ℚ/ℤ → ℂˣ`, `r ↦ e^{2πi r}`. -/
def expCircle : AddCircle (1 : ℚ) →+ Additive ℂˣ :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ)) expRat (by
    rintro _ ⟨n, rfl⟩
    apply Additive.toMul.injective
    ext
    rw [expRat_apply_coe]
    simp only [zsmul_eq_mul, mul_one, Rat.cast_intCast, toMul_zero, Units.val_one]
    rw [show 2 * Real.pi * Complex.I * (n : ℂ) = n * (2 * Real.pi * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I n)

theorem expCircle_injective : Function.Injective expCircle := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) = 1 := by
      have h := congrArg (fun a : Additive ℂˣ => ((Additive.toMul a : ℂˣ) : ℂ)) hx
      exact h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h3 : ((r : ℚ) : ℂ) = ((n : ℚ) : ℂ) := by
      apply mul_left_cancel₀ h2
      rw [hn]
      push_cast
      ring
    have hr : r = n := by exact_mod_cast h3
    rw [hr]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨n, by simp⟩

/-- A point of an abelian group killed by every character with values in `ℂˣ` is zero. -/
theorem eq_zero_of_forall_character {M : Type*} [AddCommGroup M] (m : M)
    (h : ∀ s : Multiplicative M →* ℂˣ, s (Multiplicative.ofAdd m) = 1) : m = 0 := by
  apply CharacterModule.eq_zero_of_character_apply
  intro c
  apply expCircle_injective
  rw [map_zero]
  let s : Multiplicative M →* ℂˣ :=
    { toFun := fun x => Additive.toMul (expCircle (c (Multiplicative.toAdd x)))
      map_one' := by simp
      map_mul' := fun x y => by simp [toAdd_mul, map_add, toMul_add] }
  have hs := h s
  change Additive.toMul (expCircle (c m)) = 1 at hs
  rw [← ofMul_toMul (expCircle (c m)), hs, ofMul_one]

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

/-! ### `ι` sends `0` to the trivial class -/

/-- A family with the naturality of Theorem 4.11 sends `0` to the class of the trivial cocycle:
naturality for the zero endomorphisms of `[Z → G]`. -/
theorem iota_zero {W : UExtension F K} {iotaT : TorusFamily W} {iota : ReductiveFamily W}
    (h : IsKalethaReductiveFamily W iotaT iota) (X : ReductiveObject F) (hX : X.IsValid K) :
    iota X hX 0 =
      AbelianizedH1.mk W X.z (X.π ≫ X.d) (RigidH1.mk W (trivialRigidCocycle W _ _)) := by
  obtain ⟨x, hx⟩ := Quot.exists_rep (iota X hX 0)
  have hz : X.z ≫ (0 : X.G ⟶ X.G) = (0 : X.Z ⟶ X.Z) ≫ X.z := by rw [comp_zero, zero_comp]
  have hq : X.q ≫ (0 : X.Gbar ⟶ X.Gbar) = (0 : X.G ⟶ X.G) ≫ X.q := by rw [comp_zero, zero_comp]
  have key := h.natural X X hX hX 0 0 0 hz hq 0 0 0 (by simp) (by simp) x hx
  rw [← key]
  congr 1
  induction x using Quotient.inductionOn with
  | h z =>
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    apply Subtype.ext
    funext w
    change z.val.val w ≫ (0 : X.G ⟶ X.G).hom.hom = 1
    exact MonObj.comp_one _

/-! ### Norms of levels -/

section Norm

variable {Y : Type*} [AddCommGroup Y] (ρ : Representation ℤ (K ≃ₐ[F] K) Y)

/-- The norm `∑_{τ ∈ Γ/N} τ` of a level, with chosen representatives of the classes. -/
def levelNorm (i : Level F K) : Y →ₗ[ℤ] Y := ∑ τ : i.Quot, ρ (Quotient.out τ)

theorem levelNorm_apply (i : Level F K) (y : Y) :
    levelNorm ρ i y = ∑ τ : i.Quot, ρ (Quotient.out τ) y :=
  LinearMap.sum_apply _ _ _

/-- If the group of the level acts trivially, the norm is invariant under the Galois action. -/
theorem levelNorm_invariant (i : Level F K)
    (hi : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) → ∀ m : Y, ρ σ m = m)
    (σ : K ≃ₐ[F] K) (x : Y) : levelNorm ρ i (ρ σ x) = levelNorm ρ i x := by
  rw [levelNorm_apply, levelNorm_apply]
  refine Fintype.sum_equiv (Equiv.mulRight (σ : i.Quot)) _ _ (fun τ => ?_)
  rw [Equiv.coe_mulRight, ← Module.End.mul_apply, ← map_mul]
  have hmem : (Quotient.out τ * σ)⁻¹ * Quotient.out (τ * (σ : i.Quot)) ∈
      (i.subgroup : Subgroup (K ≃ₐ[F] K)) := by
    rw [← QuotientGroup.eq, QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
  have h := hi _ hmem x
  calc ρ (Quotient.out τ * σ) x =
      ρ (Quotient.out τ * σ) (ρ ((Quotient.out τ * σ)⁻¹ * Quotient.out (τ * (σ : i.Quot))) x) := by
        rw [h]
    _ = _ := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]

/-- Passing to a smaller group `N' ≤ N`: on an element fixed by `N`, the norm of `N'` is
`[N : N']` times the norm of `N`. -/
theorem levelNorm_of_le (i j : Level F K)
    (hle : (j.subgroup : Subgroup (K ≃ₐ[F] K)) ≤ i.subgroup) (m : Y)
    (hi : ∀ σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)), ρ σ m = m) :
    levelNorm ρ j m =
      (j.subgroup : Subgroup (K ≃ₐ[F] K)).relIndex i.subgroup • levelNorm ρ i m := by
  classical
  let e := Subgroup.quotientEquivProdOfLE hle
  have hout : ∀ g : K ≃ₐ[F] K, ρ (Quotient.out (g : i.Quot)) m = ρ g m := by
    intro g
    have hmem : (Quotient.out (g : i.Quot))⁻¹ * g ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
    calc ρ (Quotient.out (g : i.Quot)) m
        = ρ (Quotient.out (g : i.Quot)) (ρ ((Quotient.out (g : i.Quot))⁻¹ * g) m) := by
          rw [hi _ hmem]
      _ = ρ g m := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  have he1 : ∀ x : j.Quot, ((e x).1 : i.Quot) = ((Quotient.out x : K ≃ₐ[F] K) : i.Quot) := by
    intro x
    conv_lhs => rw [← QuotientGroup.out_eq' x]
    rfl
  have : Finite (↥(i.subgroup : Subgroup (K ≃ₐ[F] K)) ⧸
      (j.subgroup : Subgroup (K ≃ₐ[F] K)).subgroupOf i.subgroup) := by
    have : Finite (i.Quot × (↥(i.subgroup : Subgroup (K ≃ₐ[F] K)) ⧸
        (j.subgroup : Subgroup (K ≃ₐ[F] K)).subgroupOf i.subgroup)) := Finite.of_equiv _ e
    exact Finite.prod_right i.Quot
  let := Fintype.ofFinite (↥(i.subgroup : Subgroup (K ≃ₐ[F] K)) ⧸
      (j.subgroup : Subgroup (K ≃ₐ[F] K)).subgroupOf i.subgroup)
  rw [levelNorm_apply, levelNorm_apply, Subgroup.relIndex, Subgroup.index,
    Nat.card_eq_fintype_card, Finset.smul_sum]
  calc ∑ x : j.Quot, ρ (Quotient.out x) m = ∑ x : j.Quot, ρ (Quotient.out ((e x).1)) m := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [he1, hout]
    _ = ∑ p : i.Quot × (↥(i.subgroup : Subgroup (K ≃ₐ[F] K)) ⧸
          (j.subgroup : Subgroup (K ≃ₐ[F] K)).subgroupOf i.subgroup),
          ρ (Quotient.out p.1) m := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Finset.sum_const, Finset.card_univ]

end Norm

variable {X : ReductiveObject F}

/-- The norm of a level whose group acts trivially on `π₁(Ḡ)` kills `I π₁(G)`. -/
theorem levelNorm_augmentation (hX : X.IsValid K) (i : Level F K)
    (hi : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m, fundamentalGroupGalois F X.Gbar K hX.reductive_bar σ m = m)
    {x : fundamentalGroup F X.Gbar K hX.reductive_bar} (hx : x ∈ augmentationImageRed hX) :
    levelNorm (fundamentalGroupGalois F X.Gbar K hX.reductive_bar) i x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, y, rfl⟩ := hx
    rw [map_sub, levelNorm_invariant _ i hi, sub_self]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_zsmul, hx, smul_zero]

/-- Some level's group acts trivially on `π₁(Ḡ)`: one splitting the chosen maximal torus. -/
theorem exists_trivial_level (hX : X.IsValid K) : ∃ i : Level F K,
    ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m, fundamentalGroupGalois F X.Gbar K hX.reductive_bar σ m = m := by
  let a := chosenChoice F X.Gbar hX.reductive_bar
  obtain ⟨N, hN⟩ := KottwitzFields.exists_level (K := K) (S := a.torus) a.isMaximal.1
  refine ⟨⟨N, 1⟩, fun σ hσ m => ?_⟩
  obtain ⟨ν, rfl⟩ := (a.corootImage K).mkQ_surjective m
  exact congrArg (a.projection K) (hN σ hσ ν)

/-- The torsion of `π₁(Ḡ)/I π₁(G)` lies in `Ȳ_{+,tor}` as soon as every `m ∈ π₁(Ḡ)` whose norm
for a level acting trivially is torsion is killed by the norm of some (possibly other) level. -/
theorem torsion_le_of_step (hX : X.IsValid K)
    (hstep : ∀ i : Level F K, (∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
        ∀ m, fundamentalGroupGalois F X.Gbar K hX.reductive_bar σ m = m) →
      ∀ (m : fundamentalGroup F X.Gbar K hX.reductive_bar) (n : ℤ), n ≠ 0 →
        n • levelNorm (fundamentalGroupGalois F X.Gbar K hX.reductive_bar) i m = 0 →
          IsNormZero hX m) :
    Submodule.torsion ℤ (YbarPlusRed hX) ≤ YbarPlusTorRed hX := by
  intro x hx
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp hx
  rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at ha
  obtain ⟨i, hi⟩ := exists_trivial_level hX
  have h0 := levelNorm_augmentation hX i hi ha
  rw [map_zsmul] at h0
  exact Submodule.subset_span ⟨m, hstep i hi m a (nonZeroDivisors.coe_ne_zero a) h0, rfl⟩

/-! ### Nonarchimedean local fields: levels of every index -/

section Local

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Over a nonarchimedean local field, `Gal(K/F)` has an open normal subgroup of every positive
index `n`: the kernel of the residue degree modulo `n`. -/
theorem exists_openNormal_index (n : ℕ) [NeZero n] :
    ∃ H : OpenNormalSubgroup (K ≃ₐ[F] K), (H : Subgroup (K ≃ₐ[F] K)).index = n := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  let φ := (profiniteModProjection n).comp (Weil.Local.SepClosed.localResidueDegree F K)
  have hφ : Function.Surjective φ := (profiniteModProjection_surjective n).comp
    (Weil.Local.SepClosed.localResidueDegree_surjective F K)
  have : Finite ((ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of Weil.Degree)).obj
      (degreeModSubgroup n)) := by
    change Finite (Weil.Degree ⧸ (degreeModSubgroup n).toSubgroup)
    infer_instance
  refine ⟨{ toSubgroup := φ.toMonoidHom.ker
            isOpen' := φ.continuous.isOpen_preimage {1} (isOpen_discrete _)
            isNormal' := inferInstance }, ?_⟩
  change φ.toMonoidHom.ker.index = n
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hφ, Subgroup.card_top]
  exact degreeModSubgroup_index n

/-- Over a nonarchimedean local field, a level can be refined so that the index of the new group
in the old one is divisible by a given `k ≠ 0`. -/
theorem exists_refine_dvd (i : Level F K) (k : ℕ) (hk : k ≠ 0) :
    ∃ j : Level F K, (j.subgroup : Subgroup (K ≃ₐ[F] K)) ≤ i.subgroup ∧
      k ∣ (j.subgroup : Subgroup (K ≃ₐ[F] K)).relIndex i.subgroup := by
  have hd := index_ne_zero_of_openNormal i.subgroup
  have : NeZero (k * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index) := ⟨mul_ne_zero hk hd⟩
  obtain ⟨H, hH⟩ := exists_openNormal_index (F := F) (K := K)
    (k * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index)
  have hle : ((i.subgroup ⊓ H : OpenNormalSubgroup (K ≃ₐ[F] K)) : Subgroup (K ≃ₐ[F] K)) ≤
      i.subgroup := fun _ hx => hx.1
  have hle' : ((i.subgroup ⊓ H : OpenNormalSubgroup (K ≃ₐ[F] K)) : Subgroup (K ≃ₐ[F] K)) ≤
      H := fun _ hx => hx.2
  refine ⟨⟨i.subgroup ⊓ H, 1⟩, hle, ?_⟩
  have h2 := Subgroup.index_dvd_of_le hle'
  rw [hH, ← Subgroup.relIndex_mul_index hle] at h2
  exact Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero hd) h2

/-- Over a nonarchimedean local field, an element of `π₁(Ḡ)` whose norm for a level acting
trivially is torsion is killed by the norm of a refined level. -/
theorem isNormZero_of_local (hX : X.IsValid K) (i : Level F K)
    (hi : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m, fundamentalGroupGalois F X.Gbar K hX.reductive_bar σ m = m)
    (m : fundamentalGroup F X.Gbar K hX.reductive_bar) (n : ℤ) (hn : n ≠ 0)
    (h : n • levelNorm (fundamentalGroupGalois F X.Gbar K hX.reductive_bar) i m = 0) :
    IsNormZero hX m := by
  obtain ⟨j, hle, hdvd⟩ := exists_refine_dvd i n.natAbs (Int.natAbs_ne_zero.mpr hn)
  obtain ⟨c, hc⟩ := Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr hdvd)
  refine ⟨j, fun σ hσ => hi σ (hle hσ), ?_⟩
  rw [← levelNorm_apply, levelNorm_of_le _ i j hle m (fun σ hσ => hi σ hσ m),
    ← Nat.cast_smul_eq_nsmul ℤ, hc, mul_comm, mul_smul, h, smul_zero]

end Local

/-! ### Tori: `π₁(Ḡ)` is torsion-free -/

/-- If `G` is a torus, `Ḡ` is commutative: `Ḡ(K)` is a quotient of the commutative group `G(K)`,
the `K`-points of the smooth `K`-group `Ḡ_K` are dense, and commutativity descends along
`Spec K → Spec F`. -/
theorem isCommMonObj_Gbar (hX : X.IsValid K) (hG : IsTorus X.G) : IsCommMonObj X.Gbar.X := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  obtain ⟨hsurj, hflat, hqc⟩ := fieldExtension_fpqc F K
  have hcommG : IsCommMonObj X.G.X := hG.isCommMonObj
  have hpts : ∀ a b : X.Gbar.affinePoints (CommAlgCat.of F K), a * b = b * a := by
    intro a b
    obtain ⟨a, rfl⟩ := hX.surjective a
    obtain ⟨b, rfl⟩ := hX.surjective b
    rw [← map_mul, ← map_mul, mul_comm a b]
  refine isCommMonObj_of_baseChange (GaloisPointComparison.baseMap F K) X.Gbar ?_
  have : Smooth X.Gbar.X.hom := hX.reductive_bar.smooth
  have : IsAffineHom X.Gbar.X.hom := hX.reductive_bar.isAffineHom
  have : Smooth (GaloisPointComparison.baseChanged F K X.Gbar).X.hom :=
    inferInstanceAs (Smooth (pullback.snd X.Gbar.X.hom _))
  have : IsAffineHom (GaloisPointComparison.baseChanged F K X.Gbar).X.hom :=
    inferInstanceAs (IsAffineHom (pullback.snd X.Gbar.X.hom _))
  have : Smooth ((GaloisPointComparison.baseChanged F K X.Gbar).X ⊗
      (GaloisPointComparison.baseChanged F K X.Gbar).X).hom :=
    smooth_tensor _ _ inferInstance inferInstance
  have : IsReduced ((GaloisPointComparison.baseChanged F K X.Gbar).X ⊗
      (GaloisPointComparison.baseChanged F K X.Gbar).X).left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      ((GaloisPointComparison.baseChanged F K X.Gbar).X ⊗
        (GaloisPointComparison.baseChanged F K X.Gbar).X).hom
  have hptsH : ∀ x y : (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      (GaloisPointComparison.baseChanged F K X.Gbar).X), x * y = y * x := by
    intro x y
    apply (GaloisPointComparison.baseChangeCoeffEquiv F K X.Gbar).injective
    rw [map_mul, map_mul, hpts]
  refine ⟨Langlands.AlgebraicGeometry.PointTopology.hom_ext_of_denseRationalPoints
    (Langlands.AlgebraicGeometry.PointTopology.hasDenseRationalPoints_of_smooth_of_isSepClosed
      K _) fun z => ?_⟩
  let x := z ≫ fst _ _
  let y := z ≫ snd _ _
  have hz : lift x y = z := by simp [x, y]
  rw [← hz, ← Category.assoc, lift_braiding_hom, ← Hom.mul_def, ← Hom.mul_def]
  exact hptsH y x

/-- If `G` is a torus, `π₁(Ḡ)` is torsion-free: `Ḡ` is then a torus and `π₁(Ḡ) ≅ X_*(Ḡ)`. -/
theorem fundamentalGroup_eq_zero_of_smul (hX : X.IsValid K) (hG : IsTorus X.G)
    (y : fundamentalGroup F X.Gbar K hX.reductive_bar) (n : ℤ) (hn : n ≠ 0) (h : n • y = 0) :
    y = 0 := by
  have hc : IsCommMonObj X.Gbar.X := isCommMonObj_Gbar hX hG
  have hT : IsTorus X.Gbar := hX.reductive_bar.isTorus_of_isSolvableGroupScheme
    (isSolvableGroupScheme_of_isCommMonObj X.Gbar)
  let T : CommGroupScheme (Spec (CommRingCat.of F)) := { X.Gbar with comm := hc }
  have hT' : IsTorus T.toGrp := hT
  have hbij := (LocalDuality.torusFundamental F K T hT').1
  have : Module.IsTorsionFree ℤ (Ylat F K T) :=
    RationalCocharacterLift.torsionFree_cocharacterLattice K (IsTorus.baseChange (K := K) hT')
  obtain ⟨ν, rfl⟩ := hbij.2 y
  rw [← map_zsmul] at h
  have h0 : n • ν = 0 := hbij.1 (h.trans (map_zero _).symm)
  rw [(smul_eq_zero_iff_right hn).mp h0, map_zero]

/-- If `G` is a torus, an element of `π₁(Ḡ)` whose norm is torsion has zero norm. -/
theorem isNormZero_of_torus (hX : X.IsValid K) (hG : IsTorus X.G) (i : Level F K)
    (hi : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m, fundamentalGroupGalois F X.Gbar K hX.reductive_bar σ m = m)
    (m : fundamentalGroup F X.Gbar K hX.reductive_bar) (n : ℤ) (hn : n ≠ 0)
    (h : n • levelNorm (fundamentalGroupGalois F X.Gbar K hX.reductive_bar) i m = 0) :
    IsNormZero hX m :=
  ⟨i, hi, by rw [← levelNorm_apply]; exact fundamentalGroup_eq_zero_of_smul hX hG _ n hn h⟩

end PairingKernel

open PairingKernel in
/-- Corollary 5.4 of Kaletha 2016 (with `H¹_ab`): the pairing of `H¹_ab(u → W, Z → G)` with
`Z(Ĝ̄)⁺` has trivial left kernel, and its right kernel is the identity component when `F` is a
nonarchimedean local field or `G` is a torus. -/
theorem pairingKernel : PairingKernelStatement.{u} := by
  intro F K _ _ _ _ inv _ W _ iotaT _ iota hiota X hX
  refine ⟨fun x hx => ?_, fun hcase s hs => ?_⟩
  · have h1 : (iota X hX).symm x = 0 :=
      Subtype.ext (eq_zero_of_forall_character _ fun s => hx s)
    rw [← (iota X hX).apply_symm_apply x, h1]
    exact iota_zero hiota X hX
  · have hle : Submodule.torsion ℤ (YbarPlusRed hX) ≤ YbarPlusTorRed hX := by
      rcases hcase with hG | ⟨v, t, hloc⟩
      · exact torsion_le_of_step hX fun i hi m n hn h => isNormZero_of_torus hX hG i hi m n hn h
      · let := v
        let := t
        have := hloc
        exact torsion_le_of_step hX fun i hi m n hn h => isNormZero_of_local hX i hi m n hn h
    intro m hm
    have h := hs (iota X hX ⟨m, hle hm⟩)
    rw [reductivePairing, Equiv.symm_apply_apply] at h
    exact h

end Langlands.Endoscopy.Rigid
