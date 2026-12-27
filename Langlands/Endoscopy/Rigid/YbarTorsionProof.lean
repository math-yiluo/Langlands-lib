import Langlands.Endoscopy.Rigid.PairingKernelProof
import Langlands.Endoscopy.Rigid.ArchimedeanGalois
import Langlands.Endoscopy.Rigid.TorusTorsionObject
import Langlands.GroupScheme.AlgebraicFundamentalGroupMapProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.NormalizerPointsInfiniteFieldProof
import Langlands.GroupScheme.Rational.FiniteQuotientCompactness
import Langlands.GroupScheme.Rational.RelativeRoots

/-! # The norm kernels in the torsion of `π₁(Ḡ)/I π₁(G)` -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup GroupScheme.GaloisPointComparison PairingKernel
open scoped _root_.CategoryTheory.MonObj

universe u

namespace YbarTorsion

/-- A conjugation trivial modulo a finite central subgroup fixes the corresponding
powers, with exponent the order of that subgroup. -/
private theorem commute_pow {A B : Type*} [Group A] [Group B] (p : A →* B)
    (Z : Subgroup A) (hc : Z ≤ Subgroup.center A) (hk : ∀ x, p x = 1 → x ∈ Z)
    (g t : A) (h : p g * p t = p t * p g) :
    t ^ Nat.card Z * g = g * t ^ Nat.card Z := by
  let z := MulAut.conj g t * t⁻¹
  have hz : z ∈ Z := by
    apply hk
    rw [show z = g * t * g⁻¹ * t⁻¹ from rfl, map_mul, map_mul, map_mul, map_inv, map_inv,
      h, mul_inv_cancel_right, mul_inv_cancel]
  have hpow : z ^ Nat.card Z = 1 := congrArg Subtype.val
    (pow_card_eq_one' (x := (⟨z, hz⟩ : Z)))
  have hcomm : Commute z t := (Subgroup.mem_center_iff.mp (hc hz) t).symm
  have he : MulAut.conj g t = z * t := (inv_mul_cancel_right _ _).symm
  have ht : MulAut.conj g (t ^ Nat.card Z) = t ^ Nat.card Z := by
    rw [map_pow, he, hcomm.mul_pow, hpow, one_mul]
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at ht
  exact ht.symm

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {X : ReductiveObject F}

section Lift

variable [CharZero F]

/-- A geometric point centralizing all geometric points of a maximal torus belongs to it. -/
private theorem mem_torus {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (a : Choice F G) (g : G.affinePoints (CommAlgCat.of F K))
    (hc : ∀ t, affinePointsTarget a.torus.toGrp a.inclusion (CommAlgCat.of F K) t * g =
      g * affinePointsTarget a.torus.toGrp a.inclusion (CommAlgCat.of F K) t) :
    ∃ t, affinePointsTarget a.torus.toGrp a.inclusion (CommAlgCat.of F K) t = g := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have := hG.smooth
  have := hG.isAffineHom
  let T := (CommGroupScheme.baseChange (baseMap F K)).obj a.torus
  let i : T.toGrp ⟶ baseChanged F K G := (GroupScheme.baseChange (baseMap F K)).map a.inclusion
  have hmax : IsMaximalTorus i := (maximalTorusBaseChange F K G a.torus a.inclusion
    a.isMaximal.1 a.isMaximal.2.1).mp a.isMaximal
  have hred := connectedReductiveFieldExtensionStatement F K G hG
  have hsplit : IsSplitSubtorus i :=
    ⟨isSplitTorus_baseChange_of_isSepClosure a.torus a.isMaximal.1, hmax.2.1⟩
  obtain ⟨x, rfl⟩ := (baseChangeCoeffEquiv F K G).surjective g
  have hx : x ∈ (torusCentralizer i).carrier (Over.mk (𝟙 _)) := by
    rw [torusCentralizer_carrier_base, (normalizerPointsInfiniteField K _ hred T i hsplit).2]
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.mp hy
    apply (baseChangeCoeffEquiv F K G).injective
    change baseChangeCoeffEquiv F K G (rationalPoints.map i t * x) =
      baseChangeCoeffEquiv F K G (x * rationalPoints.map i t)
    have ht : baseChangeCoeffEquiv F K G (rationalPoints.map i t) =
        affinePointsTarget a.torus.toGrp a.inclusion (CommAlgCat.of F K)
          (baseChangeCoeffEquiv F K a.torus.toGrp t) := baseChangeCoeffEquiv_map F K a.inclusion t
    rw [map_mul, map_mul, ht]
    exact hc _
  rw [maximalTorusCentralizer K _ hred T i hmax, SubgroupFunctor.mem_range] at hx
  obtain ⟨t, rfl⟩ := hx
  exact ⟨_, (baseChangeCoeffEquiv_map F K a.inclusion t).symm⟩

/-- A restriction to a containing maximal torus is onto on geometric points. -/
private theorem torus_surjective (hX : X.IsValid K) (a : Choice F X.G) (b : Choice F X.Gbar)
    (e : a.torus ⟶ b.torus) (he : a.inclusion ≫ X.q = CommGroupScheme.groupHom e ≫ b.inclusion) :
    Function.Surjective (affinePointsTarget a.torus.toGrp (CommGroupScheme.groupHom e)
      (CommAlgCat.of F K)) := by
  let Z := pointSubgroup K X.z
  have : Finite Z := by
    have := hX.finite
    have : Finite (X.Z.affinePoints (CommAlgCat.of F K)) :=
      AlgebraicGeometry.PointTopology.finite_ringPoint_of_isFinite F X.Z.X K
    exact Set.Finite.to_subtype (by
      unfold Z pointSubgroup
      rw [MonoidHom.coe_range]
      exact Set.finite_range _)
  let p := X.G.affinePointsTarget X.q (CommAlgCat.of F K)
  let i := affinePointsTarget a.torus.toGrp a.inclusion (CommAlgCat.of F K)
  let j := affinePointsTarget b.torus.toGrp b.inclusion (CommAlgCat.of F K)
  let f := affinePointsTarget a.torus.toGrp (CommGroupScheme.groupHom e) (CommAlgCat.of F K)
  have hfac (t) : p (i t) = j (f t) := by
    change (t ≫ a.inclusion.hom.hom) ≫ X.q.hom.hom =
      (t ≫ (CommGroupScheme.groupHom e).hom.hom) ≫ b.inclusion.hom.hom
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, he]
  intro y
  obtain ⟨g, hg⟩ := hX.surjective (j y)
  change p g = j y at hg
  have hcomm (t) : i t * g = g * i t := by
    obtain ⟨s, hs⟩ := (torusTorsionObject_valid (K := K) a.isMaximal.1
      (Nat.card_pos (α := Z))).surjective t
    change affinePoints a.torus.toGrp (CommAlgCat.of F K) at s
    change s ≫ (multiplication a.torus.toGrp (Nat.card Z : ℤ)).hom.hom = t at hs
    rw [points_multiplication, zpow_natCast] at hs
    rw [← hs, map_pow]
    apply commute_pow p Z (pointSubgroup_le_center hX.central) (fun x => (hX.ker x).mp)
    rw [hg, hfac, ← map_mul, ← map_mul, mul_comm y]
  obtain ⟨t, ht⟩ := mem_torus hX.reductive a g hcomm
  have : Mono b.inclusion.hom.hom.left := b.isMaximal.2.1.mono
  have : Mono b.inclusion.hom.hom := Over.mono_of_mono_left _
  refine ⟨t, (cancel_mono b.inclusion.hom.hom).mp ?_⟩
  change j (f t) = j y
  rw [← hfac, ht, hg]

/-- The quotient map on algebraic fundamental groups is surjective up to multiples. -/
private theorem exists_lift_smul (hX : X.IsValid K)
    (x : fundamentalGroup F X.Gbar K hX.reductive_bar) :
    ∃ (n : ℤ) (y : fundamentalGroup F X.G K hX.reductive), n ≠ 0 ∧
      fundamentalGroupMap F K X.G X.Gbar hX.reductive hX.reductive_bar X.q y = n • x := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let a := chosenChoice F X.G hX.reductive
  let c := chosenChoice F X.Gbar hX.reductive_bar
  obtain ⟨b, e, he⟩ := a.exists_torusFactorization c X.q
  let f := (CommGroupScheme.baseChange (algebraBaseMap F K)).map e
  have hfac : a.IsTorusFactorization K b X.q f := by
    change (GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map X.q =
      (GroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.groupHom e) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map b.inclusion
    rw [← Functor.map_comp, ← Functor.map_comp, he]
  have hsurj : ∀ t : Lie.AffinePoints
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus).toGrp K,
      ∃ s, s ≫ (CommGroupScheme.groupHom f).hom.hom = t := by
    intro t
    obtain ⟨s, hs⟩ := torus_surjective hX a b e he (Lie.affineBaseChangeEquiv F K b.torus.toGrp K t)
    refine ⟨(Lie.affineBaseChangeEquiv F K a.torus.toGrp K).symm s, ?_⟩
    apply (Lie.affineBaseChangeEquiv F K b.torus.toGrp K).injective
    have h := affineBaseChangeEquiv_comp_baseChange F K
      (CommGroupScheme.groupHom e) ((Lie.affineBaseChangeEquiv F K a.torus.toGrp K).symm s)
    rw [MulEquiv.apply_symm_apply] at h
    exact h.trans hs
  have hcomp := (algebraicFundamentalGroupComparison F K X.Gbar hX.reductive_bar).1 b c
  obtain ⟨z, hz⟩ := hcomp.2.2.1.surjective x
  obtain ⟨ν, hν⟩ := (b.corootImage K).mkQ_surjective z
  obtain ⟨n, lam, hn, hlam⟩ := RationalCocharacterLift.exists_cocharacterMapInt_eq_smul K f
    (IsTorus.baseChange (K := K) a.isMaximal.1) (IsTorus.baseChange (K := K) b.isMaximal.1)
    hsurj ⟨-1, by intro h; have := congrArg Units.val h; norm_num at this⟩ ν
  refine ⟨n, a.projection K lam, hn, ?_⟩
  have hmap := algebraicFundamentalGroupMap F K X.G X.Gbar hX.reductive hX.reductive_bar a c X.q
  change a.mapTo K c X.q (a.projection K lam) = n • x
  change lam ≫ f = n • ν at hlam
  change b.projection K ν = z at hν
  rw [hmap.2.1.2 b f hfac lam, hlam, map_zsmul, map_zsmul, hν, hz]

/-- If the level norm annihilates `x` and `n x` comes from `π₁(G)`, then the
class of `x` is killed by `n` times the order of the level quotient. -/
theorem le_torsion (hX : X.IsValid K) :
    YbarPlusTorRed hX ≤ Submodule.torsion ℤ (YbarPlusRed hX) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, ⟨i, _, hx⟩, rfl⟩
  obtain ⟨n, y, hn, hy⟩ := exists_lift_smul hX x
  have hcard : (Fintype.card i.Quot : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [SetLike.mem_coe, Submodule.mem_torsion_iff]
  refine ⟨⟨(Fintype.card i.Quot : ℤ) * n, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hcard hn)⟩,
    ?_⟩
  rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  let ρ := fundamentalGroupGalois F X.Gbar K hX.reductive_bar
  have hzero : levelNorm ρ i (n • x) = 0 := by
    rw [map_zsmul, levelNorm_apply, show (∑ τ : i.Quot, ρ (Quotient.out τ) x) = 0 from hx,
      smul_zero]
  have hsum : ((Fintype.card i.Quot : ℤ) * n) • x =
      ∑ τ : i.Quot, (n • x - ρ (Quotient.out τ) (n • x)) := by
    rw [Finset.sum_sub_distrib, ← levelNorm_apply, hzero, sub_zero, Finset.sum_const,
      Finset.card_univ, mul_smul, natCast_zsmul]
  rw [hsum]
  refine Submodule.sum_mem _ fun τ _ => ?_
  rw [← neg_sub, ← hy]
  exact Submodule.neg_mem _ (Submodule.subset_span ⟨Quotient.out τ, y, rfl⟩)

end Lift

/-- Over a real field the trivial subgroup gives a level, with norm `1 + σ`. -/
private theorem real_level (e : F ≃+* ℝ) (σ : K ≃ₐ[F] K) (hσ : σ ≠ 1)
    {M : Type*} [AddCommGroup M] (ρ : Representation ℤ (K ≃ₐ[F] K) M) :
    ∃ i : Level F K, (i.subgroup : Subgroup (K ≃ₐ[F] K)) = ⊥ ∧
      ∀ x, levelNorm ρ i x = x + ρ σ x := by
  classical
  have := ArchimedeanGalois.discreteTopology_of_archimedean (K := K) (Or.inl ⟨e⟩)
  let N : OpenNormalSubgroup (K ≃ₐ[F] K) :=
    { toSubgroup := ⊥
      isOpen' := isOpen_discrete _
      isNormal' := inferInstance }
  let i : Level F K := ⟨N, 1⟩
  let q := QuotientGroup.mk' (i.subgroup : Subgroup (K ≃ₐ[F] K))
  have hout (g : K ≃ₐ[F] K) : Quotient.out (q g) = g := by
    have h : (Quotient.out (q g))⁻¹ * g ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' (q g))
    exact inv_mul_eq_one.mp h
  have hne : q 1 ≠ q σ := by
    intro h
    exact hσ ((hout σ).symm.trans ((congrArg Quotient.out h.symm).trans (hout 1)))
  have : Finite i.Quot :=
    Subgroup.quotient_finite_of_isOpen _ i.subgroup.toOpenSubgroup.isOpen
  let _ : Fintype i.Quot := Fintype.ofFinite _
  have hall : (Finset.univ : Finset i.Quot) = {q 1, q σ} := by
    ext τ
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    have hτ : q (Quotient.out τ) = τ := QuotientGroup.out_eq' τ
    have hs := (ArchimedeanGalois.eq_one_or_eq_conj e σ).resolve_left hσ
    rcases ArchimedeanGalois.eq_one_or_eq_conj e (Quotient.out τ) with h | h
    · exact Or.inl (hτ.symm.trans (congrArg q h))
    · exact Or.inr (hτ.symm.trans (congrArg q (h.trans hs.symm)))
  refine ⟨i, rfl, fun x => ?_⟩
  rw [levelNorm_apply, hall, Finset.sum_pair hne, hout, hout, map_one, Module.End.one_apply]

/-- At a level with trivial subgroup, its norm tests membership of the class of
any representative. This norm factors through the augmentation quotient. -/
private theorem mem_iff_norm_zero (hX : X.IsValid K) (i : Level F K)
    (hi : (i.subgroup : Subgroup (K ≃ₐ[F] K)) = ⊥)
    (x : fundamentalGroup F X.Gbar K hX.reductive_bar) :
    Submodule.Quotient.mk x ∈ YbarPlusTorRed hX ↔
      levelNorm (fundamentalGroupGalois F X.Gbar K hX.reductive_bar) i x = 0 := by
  let ρ := fundamentalGroupGalois F X.Gbar K hX.reductive_bar
  have hfix : ∀ σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)), ∀ m, ρ σ m = m := by
    intro σ hσ m
    rw [hi, Subgroup.mem_bot] at hσ
    rw [hσ, map_one, Module.End.one_apply]
  constructor
  · let N : YbarPlusRed hX →ₗ[ℤ] fundamentalGroup F X.Gbar K hX.reductive_bar :=
      (augmentationImageRed hX).liftQ (levelNorm ρ i) (fun _ h => levelNorm_augmentation hX i hfix h)
    have hker : YbarPlusTorRed hX ≤ LinearMap.ker N := by
      apply Submodule.span_le.mpr
      rintro _ ⟨y, ⟨j, hj, hy⟩, rfl⟩
      change levelNorm ρ i y = 0
      have hle : (i.subgroup : Subgroup (K ≃ₐ[F] K)) ≤ j.subgroup := by rw [hi]; exact bot_le
      rw [levelNorm_of_le ρ j i hle y (fun σ hσ => hj σ hσ y),
        show levelNorm ρ j y = 0 from (levelNorm_apply ρ j y).trans hy, smul_zero]
    exact fun hx => hker hx
  · intro hx
    exact Submodule.subset_span ⟨x, ⟨i, hfix, (levelNorm_apply ρ i x).symm.trans hx⟩, rfl⟩

end YbarTorsion

open YbarTorsion in
/-- Kaletha, Proposition 5.3. The norm kernels give torsion classes, exhaust the
torsion for tori and over nonarchimedean local fields, and over a real field
correspond to the annihilator of the image of the norm on the dual centre. -/
theorem ybarTorsion : YbarTorsionStatement.{u} := by
  refine ⟨?_, ?_, ?_⟩
  · intro F K _ _ _ _ _ X hX
    refine ⟨le_torsion hX, fun hG => le_antisymm (le_torsion hX) ?_⟩
    exact torsion_le_of_step hX (isNormZero_of_torus hX hG)
  · intro F K _ _ _ _ _ _ _ _ X hX
    exact le_antisymm (le_torsion hX) (torsion_le_of_step hX (isNormZero_of_local hX))
  · rintro F K _ _ _ _ ⟨e⟩ X hX σ hσ m
    have : CharZero F := e.toRingHom.charZero
    let ρ := fundamentalGroupGalois F X.Gbar K hX.reductive_bar
    obtain ⟨i, hi, hN⟩ := real_level e σ hσ ρ
    constructor
    · intro hm
      refine ⟨le_torsion hX hm, fun s x hx => ?_⟩
      have hzero : x + ρ σ x = 0 := by
        rw [← hN, ← mem_iff_norm_zero hX i hi, hx]
        exact hm
      rw [← map_mul, ← ofAdd_add, hzero, ofAdd_zero, map_one]
    · rintro ⟨_, hs⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      rw [mem_iff_norm_zero hX i hi, hN]
      apply eq_zero_of_forall_character
      intro s
      rw [ofAdd_add, map_mul]
      exact hs s x rfl

end Langlands.Endoscopy.Rigid
