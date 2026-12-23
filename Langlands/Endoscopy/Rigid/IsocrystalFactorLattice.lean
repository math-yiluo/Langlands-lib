import Langlands.Endoscopy.Rigid.KottwitzEvaluation
import Langlands.Endoscopy.Rigid.BasicTorusMap
import Langlands.GroupScheme.Torus.LatticeGaloisContinuityProof
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCocharacters
import Langlands.Endoscopy.Rigid.TransferFactor
import Langlands.Endoscopy.Rigid.TorusLevelEvaluation

/-! # Lattice facts for the comparison of normalized transfer factors
("vs isocrystals", §4.2)

Splitting levels of tori, the comparison of two Newton levels on `𝔻`, divisibility of a
cocharacter killing the `n`-th roots of unity, and the element `ȳ` attached to a cocharacter whose
norm is `Z`-valued on the image of `u`. -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj TensorProduct

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- Every torus is split by some finite Galois level: an open normal subgroup of `Gal(K/F)` acts
trivially on `X_*(S)`. -/
theorem exists_splitsAt [IsGalois F K] [IsSepClosure F K]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (hS : IsTorus S.toGrp) :
    ∃ N : OpenNormalSubgroup (K ≃ₐ[F] K), SplitsAt S N := by
  obtain ⟨L, hL, hfix⟩ := torusLatticeGaloisContinuity F K S
    (AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) S hS)
  have : FiniteDimensional F L := hL
  let U : OpenSubgroup (K ≃ₐ[F] K) := ⟨L.fixingSubgroup, L.fixingSubgroup_isOpen⟩
  obtain ⟨N, hN⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    (W := (U : Set (K ≃ₐ[F] K))) ⟨U.isClosed, U.isOpen⟩ U.one_mem
  refine ⟨N, fun σ hσ m => ?_⟩
  have hσL : σ ∈ L.fixingSubgroup := hN hσ
  have h1 := (hfix σ fun x hx => (IntermediateField.mem_fixingSubgroup_iff L σ).1 hσL x hx).2
  change cocharacterLattice.galoisRepresentation F K S σ m = m
  rw [h1]
  rfl

/-- A cocharacter of a torus that is trivial on the `n`-th roots of unity is divisible by `n`. -/
theorem exists_nsmul_eq_of_eval_roots [CharZero F] [IsSepClosure F K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (hT : IsTorus T.toGrp) {n : ℕ} (hn : 0 < n)
    (ν : Ylat F K T) (h : ∀ ζ : Kˣ, ζ ^ n = 1 → cocharacterEvalHom ν ζ = 1) :
    ∃ ν' : Ylat F K T, (n : ℤ) • ν' = ν := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  let A := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T
  have hA : IsSplitTorus A.toGrp :=
    AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) T hT
  have : NeZero (n : K) := ⟨by exact_mod_cast hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  let v : Kˣ := (hζ.isUnit hn.ne').unit
  have hv : IsPrimitiveRoot v n := hζ.isUnit_unit hn.ne'
  have hpt : CocharacterUniformizer.cocharacterPoints K A ν v = 1 := by
    have h1 : GaloisPointComparison.baseChangeCoeffEquiv F K T.toGrp
        (CocharacterUniformizer.cocharacterPoints K A ν v) = 1 := h v hv.pow_eq_one
    exact (MulEquiv.map_eq_one_iff _).1 h1
  have hdiv : ∀ χ : characterLattice A, (n : ℤ) ∣
      Geometry.Building.Kottwitz.cocharacterDualEquiv A hA ν χ := by
    intro χ
    have h2 := CocharacterUniformizer.rationalCharacterEval_cocharacterPoints K A χ ν v
    rw [hpt, map_one] at h2
    exact (hv.zpow_eq_one_iff_dvd _).1 h2.symm
  let φ := Geometry.Building.Kottwitz.cocharacterDualEquiv A hA ν
  let φ' : Module.Dual ℤ (characterLattice A) :=
    { toFun := fun χ => φ χ / n
      map_add' := fun a b => by
        simp only [map_add]
        exact Int.add_ediv_of_dvd_left (hdiv a)
      map_smul' := fun c a => by
        simp only [map_zsmul, smul_eq_mul, RingHom.id_apply]
        exact Int.mul_ediv_assoc c (hdiv a) }
  refine ⟨(Geometry.Building.Kottwitz.cocharacterDualEquiv A hA).symm φ', ?_⟩
  apply (Geometry.Building.Kottwitz.cocharacterDualEquiv A hA).injective
  rw [map_zsmul, LinearEquiv.apply_symm_apply]
  ext χ
  change (n : ℤ) * (φ χ / n) = φ χ
  exact Int.mul_ediv_cancel' (hdiv χ)

/-- Two Newton levels on `𝔻` agree up to positive multiples: if `a` evaluated at level `N`
equals `b` evaluated at level `M` on all of `𝔻(K)`, then `k • a = m • b` with `k ≠ 0`. -/
theorem exists_nsmul_eq_of_dPoints_eval [IsGalois F K] [CharZero F] [IsSepClosure F K]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (hS : IsTorus S.toGrp)
    (N M : OpenNormalSubgroup (K ≃ₐ[F] K)) (a b : Ylat F K S)
    (h : ∀ x : DPoints F K, cocharacterEvalHom a (x.val N) = cocharacterEvalHom b (x.val M)) :
    ∃ k m : ℕ, k ≠ 0 ∧ k • a = m • b := by
  let L := N ⊓ M
  have hLN : (L : Subgroup (K ≃ₐ[F] K)) ≤ N := fun _ hx => hx.1
  have hLM : (L : Subgroup (K ≃ₐ[F] K)) ≤ M := fun _ hx => hx.2
  refine ⟨(L : Subgroup (K ≃ₐ[F] K)).relIndex N, (L : Subgroup (K ≃ₐ[F] K)).relIndex M, ?_, ?_⟩
  · apply left_ne_zero_of_mul (b := (N : Subgroup (K ≃ₐ[F] K)).index)
    rw [Subgroup.relIndex_mul_index hLN]
    exact index_ne_zero_of_openNormal L
  · apply dPoints_eval_ext hS L
    intro x
    rw [cocharacterEvalHom_nsmul, cocharacterEvalHom_nsmul, x.property N L hLN,
      x.property M L hLM]
    exact h x

/-- `[Γ : N] • y - N y` lies in the augmentation submodule after applying `q`. -/
theorem latticeMap_index_sub_norm_mem [IsGalois F K]
    {S Sbar : CommGroupScheme (Spec (CommRingCat.of F))} (q : S ⟶ Sbar)
    (N : OpenNormalSubgroup (K ≃ₐ[F] K)) (y : Ylat F K S) :
    latticeMap q (((N : Subgroup (K ≃ₐ[F] K)).index : ℤ) • y - cocharacterNorm N y) ∈
      augmentationImage (K := K) q := by
  have hcard : ((N : Subgroup (K ≃ₐ[F] K)).index : ℤ) • y =
      ∑ _τ : (Level.ofSubgroup N).Quot, y := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Subgroup.index_eq_card, natCast_zsmul]
    rfl
  rw [hcard, cocharacterNorm, ← Finset.sum_sub_distrib, map_sum]
  refine Submodule.sum_mem _ fun τ _ => ?_
  rw [map_sub, latticeMap_torusAction, ← neg_sub]
  exact Submodule.neg_mem _ (Submodule.subset_span ⟨Quotient.out τ, y, rfl⟩)

/-- An element `ȳ` with `[Γ:N] ȳ = q_*([Γ:N] y - N y)` defines a torsion class in `Ȳ_+`. -/
theorem ybarPlus_mk_mem_torsion [IsGalois F K]
    {S Sbar : CommGroupScheme (Spec (CommRingCat.of F))} (q : S ⟶ Sbar)
    (N : OpenNormalSubgroup (K ≃ₐ[F] K)) (y : Ylat F K S) (ybar : Ylat F K Sbar)
    (h : ((N : Subgroup (K ≃ₐ[F] K)).index : ℤ) • ybar =
      latticeMap q (((N : Subgroup (K ≃ₐ[F] K)).index : ℤ) • y - cocharacterNorm N y)) :
    YbarPlus.mk (K := K) q ybar ∈ Submodule.torsion ℤ (YbarPlus (K := K) q) := by
  have hn : ((N : Subgroup (K ≃ₐ[F] K)).index : ℤ) ∈ nonZeroDivisors ℤ :=
    mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr (index_ne_zero_of_openNormal N))
  refine (Submodule.mem_torsion_iff _).2 ⟨⟨_, hn⟩, ?_⟩
  change ((N : Subgroup (K ≃ₐ[F] K)).index : ℤ) •
    Submodule.Quotient.mk (p := augmentationImage (K := K) q) ybar = 0
  rw [← Submodule.Quotient.mk_smul, h, Submodule.Quotient.mk_eq_zero]
  exact latticeMap_index_sub_norm_mem q N y

open Classical in
/-- The value of `N_{E/F}` on the element `δ_e(x)` of `u_{E/F,n}` is `x`. -/
theorem levelCharacter_levelDelta [IsGalois F K] (N : OpenNormalSubgroup (K ≃ₐ[F] K)) (x : Kˣ)
    (hx : x ^ ((Level.ofSubgroup N).order : ℕ) = 1) :
    levelCharacter (Level.ofSubgroup N) 1 (Level.ofSubgroup_dvd N)
      (levelDelta (Level.ofSubgroup N) x hx) = x := by
  change ∏ τ : (Level.ofSubgroup N).Quot, (if τ = 1 then x else 1) ^ 1 = x
  simp

/-- Every `[Γ : N]`-th root of unity is the level-`N` component of the image of `u` in `𝔻`. -/
theorem exists_phiToD_eq [IsGalois F K]
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (N : OpenNormalSubgroup (K ≃ₐ[F] K)) (ζ : Kˣ)
    (hζ : ζ ^ (N : Subgroup (K ≃ₐ[F] K)).index = 1) :
    ∃ x : U F K, (phiToD x).val N = ζ := by
  have h' : ζ⁻¹ ^ ((Level.ofSubgroup N).order : ℕ) = 1 := by
    rw [inv_pow]
    change (ζ ^ (N : Subgroup (K ≃ₐ[F] K)).index)⁻¹ = 1
    rw [hζ, inv_one]
  obtain ⟨x, hx⟩ := hsurj (Level.ofSubgroup N) (levelDelta (Level.ofSubgroup N) ζ⁻¹ h')
  refine ⟨x, ?_⟩
  change (levelCharacter (Level.ofSubgroup N) 1 (Level.ofSubgroup_dvd N)
    (levelProj (Level.ofSubgroup N) x))⁻¹ = ζ
  rw [hx, levelCharacter_levelDelta, inv_inv]

/-- The element `ȳ` of (4.7): if the norm `N y` is `Z`-valued on the image of `u` at the splitting
level `N`, then `q_*([Γ:N] y - N y)` is divisible by `[Γ:N]`. -/
theorem exists_ybar [IsGalois F K] [CharZero F] [IsSepClosure F K]
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    {X : TorusObject F} (hX : X.IsValid K) (N : OpenNormalSubgroup (K ≃ₐ[F] K))
    (y : Ylat F K X.S)
    (hZ : ∀ x : U F K, cocharacterEvalHom (cocharacterNorm N y) ((phiToD x).val N) ∈
      pointSubgroup K X.z) :
    ∃ ybar : Ylat F K X.Sbar, ((N : Subgroup (K ≃ₐ[F] K)).index : ℤ) • ybar =
      latticeMap X.q (((N : Subgroup (K ≃ₐ[F] K)).index : ℤ) • y - cocharacterNorm N y) := by
  have hn := Nat.pos_of_ne_zero (index_ne_zero_of_openNormal N)
  obtain ⟨ν', hν'⟩ := exists_nsmul_eq_of_eval_roots hX.isTorus_bar hn
    (latticeMap X.q (cocharacterNorm N y)) fun ζ hζ => by
      obtain ⟨x, rfl⟩ := exists_phiToD_eq hsurj N ζ hζ
      rw [cocharacterEvalHom_map]
      exact (hX.ker _).2 (hZ x)
  refine ⟨latticeMap X.q y - ν', ?_⟩
  rw [smul_sub, hν', map_sub, map_zsmul]

/-- Every maximal torus `j : T → H` of a connected reductive group has a canonical projection
`X_*(T_K) → π₁(H)`: conjugate `j` over `K` onto the torus of the chosen presentation of `π₁(H)`. -/
theorem exists_isTorusProjection [IsSepClosure F K] {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] (hH : IsConnectedReductive H)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (j : T.toGrp ⟶ H) (hj : IsMaximalTorus j) :
    ∃ p : Ylat F K T →ₗ[ℤ] fundamentalGroup F H K hH, IsTorusProjection hH j p := by
  let b := AlgebraicFundamentalGroup.chosenChoice F H hH
  let a : AlgebraicFundamentalGroup.Choice F H :=
    { torus := T, inclusion := j, isMaximal := hj, derived := b.derived, cover := b.cover,
      derivedInclusion := b.derivedInclusion, covering := b.covering, isCover := b.isCover }
  obtain ⟨g, e, he⟩ := AlgebraicFundamentalGroup.Choice.exists_isConjugationComparison K hH a b
  let ec : Ylat F K T →ₗ[ℤ] b.lattice K :=
    (AddMonoidHom.mk' (fun ν => ν ≫ e.hom)
      (fun _ _ => Preadditive.add_comp _ _ _ _ _ _)).toIntLinearMap
  exact ⟨(b.projection K).comp ec, g, e, he, fun _ => rfl⟩

end Langlands.Endoscopy.Rigid
