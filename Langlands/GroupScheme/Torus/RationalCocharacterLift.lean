import Langlands.GroupScheme.Torus.EquivariantCharacterValueDescentProof
import Langlands.GroupScheme.Torus.CommonFiniteGaloisSplitting
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCharacters
import Langlands.GroupScheme.Absolute.CocharacterDescentLattice
import Langlands.GroupScheme.Torus.LatticeBaseInvariants
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.Rational.SplitTorusIsogenyCocharacterLinear
import Langlands.GroupScheme.Rational.AnisotropicQuinticTorusSections
import Langlands.GroupScheme.Rational.KernelCentralizerLie
import Langlands.GroupScheme.Lie.TorusCentralizer
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof
import Langlands.GroupScheme.Torus.BaseChange
import Langlands.GroupScheme.Torus.MultiplicativeType
import Langlands.GroupScheme.Torus.MultiplicativeTypeGeometry
import Langlands.GroupScheme.Rational.RelativeCentralDirections
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Lifting rational cocharacters along a surjection of tori, up to a multiple

Let `f : S → S̄` be a homomorphism of tori over a field `k` that is surjective on `k`-points,
and suppose `k` has a unit different from `1`. The theorem `exists_cocharacterMapInt_eq_smul`
shows that for every `k`-rational cocharacter `ν` of `S̄` there are an integer `m ≠ 0` and a
`k`-rational cocharacter `λ` of `S` with `f ∘ λ = m • ν`. The proof works over a finite Galois
extension `E` splitting both tori; the key step `eq_zero_of_invariant_of_comp_eq_zero` uses
the `k`-points `∏_σ σ(y)^{⟨-, σν₀⟩}` produced by Galois descent of character values. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace RationalCocharacterLift

/-- A finite Galois extension of a field with a unit different from `1` has a unit whose
product of Galois conjugates is different from `1`. -/
theorem exists_prod_galois_ne_one (k E : Type u) [Field k] [Field E] [Algebra k E]
    [FiniteDimensional k E] [IsGalois k E] (hk : ∃ c : kˣ, c ≠ 1) :
    ∃ y : Eˣ, (∏ σ : E ≃ₐ[k] E, σ (y : E)) ≠ 1 := by
  classical
  by_cases hfin : Finite k
  · have : Fintype k := Fintype.ofFinite k
    have : Finite E := Module.finite_of_finite k
    obtain ⟨c, hc⟩ := hk
    obtain ⟨x, hx⟩ := FiniteField.norm_surjective k E (c : k)
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [Algebra.norm_zero] at hx
      exact c.ne_zero hx.symm
    refine ⟨Units.mk0 x hx0, ?_⟩
    rw [Units.val_mk0, ← Algebra.norm_eq_prod_automorphisms, hx]
    intro h
    apply hc
    apply Units.ext
    exact (algebraMap k E).injective (by rw [h, Units.val_one, map_one])
  · have : Infinite k := not_finite_iff_infinite.mp hfin
    let n := Fintype.card (E ≃ₐ[k] E)
    have hn : 0 < n := Fintype.card_pos
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
      (insert (0 : k) (Polynomial.nthRoots n (1 : k)).toFinset)
    rw [Finset.mem_insert, not_or, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn] at hc
    have hc0 : algebraMap k E c ≠ 0 := by
      rw [map_ne_zero]
      exact hc.1
    refine ⟨Units.mk0 _ hc0, ?_⟩
    simp only [Units.val_mk0, AlgEquiv.commutes, Finset.prod_const, Finset.card_univ]
    rw [← map_pow]
    intro h
    exact hc.2 ((algebraMap k E).injective (by rw [h, map_one]))

/-- A nonzero character of a split torus is a nonzero multiple of a character pairing to `1`
with some cocharacter. -/
theorem exists_primitive_of_ne_zero {E : Type u} [Field E]
    {T : CommGroupScheme (Spec (CommRingCat.of E))} (hT : IsSplitTorus T.toGrp)
    {a : characterLattice T} (ha : a ≠ 0) :
    ∃ (d : ℤ) (a₀ : characterLattice T) (ν₀ : cocharacterLattice T),
      d ≠ 0 ∧ a = d • a₀ ∧ latticePairing T a₀ ν₀ = 1 := by
  have hP := hT.isPerfPair_latticePairing
  set φ := latticePairing T a with hφ
  let I : Submodule ℤ ℤ := LinearMap.range φ
  let d := Submodule.IsPrincipal.generator I
  have hdI : d ∈ I := Submodule.IsPrincipal.generator_mem I
  obtain ⟨ν₀, hν₀⟩ := hdI
  have hdvd : ∀ ν, d ∣ φ ν := fun ν =>
    (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp ⟨ν, rfl⟩
  have hd : d ≠ 0 := by
    intro hd0
    apply ha
    apply (LinearMap.IsPerfPair.bijective_left (latticePairing T)).injective
    rw [map_zero]
    ext ν
    have := hdvd ν
    rw [hd0, zero_dvd_iff] at this
    simpa using this
  let φ₀ : cocharacterLattice T →ₗ[ℤ] ℤ :=
    { toFun := fun ν => φ ν / d
      map_add' := fun x y => by
        simp only [map_add]
        exact Int.add_ediv_of_dvd_left (hdvd x)
      map_smul' := fun n x => by
        simp only [map_zsmul, smul_eq_mul, RingHom.id_apply]
        exact Int.mul_ediv_assoc n (hdvd x) }
  obtain ⟨a₀, ha₀⟩ := (LinearMap.IsPerfPair.bijective_left (latticePairing T)).surjective φ₀
  refine ⟨d, a₀, ν₀, hd, ?_, ?_⟩
  · apply (LinearMap.IsPerfPair.bijective_left (latticePairing T)).injective
    rw [map_zsmul, ha₀, ← hφ]
    ext ν
    change φ ν = d * (φ ν / d)
    exact (Int.mul_ediv_cancel' (hdvd ν)).symm
  · rw [ha₀]
    change φ ν₀ / d = 1
    rw [hν₀]
    exact Int.ediv_self hd

/-- A rational point, viewed over an extension, is natural in the torus. -/
theorem rationalBaseChangePoint_comp (k K : Type u) [Field k] [Field K] [Algebra k K]
    {S T : CommGroupScheme (Spec (CommRingCat.of k))} (f : S ⟶ T)
    (s : Lie.AffinePoints S.toGrp k) :
    rationalBaseChangePoint k K T (s ≫ (CommGroupScheme.groupHom f).hom.hom) =
      rationalBaseChangePoint k K S s ≫
        (CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap k K)).map f)).hom.hom := by
  apply (Lie.affineBaseChangeEquiv k K T.toGrp K).injective
  have h := affineBaseChangeEquiv_comp_baseChange k K (CommGroupScheme.groupHom f)
    (rationalBaseChangePoint k K S s)
  rw [affineBaseChangeEquiv_rationalBaseChangePoint] at h
  calc _ = Lie.affineMap T.toGrp (Algebra.ofId k K) (s ≫ (CommGroupScheme.groupHom f).hom.hom) :=
        affineBaseChangeEquiv_rationalBaseChangePoint k K T _
    _ = Lie.affineMap S.toGrp (Algebra.ofId k K) s ≫ (CommGroupScheme.groupHom f).hom.hom := rfl
    _ = _ := h.symm

/-- Pulling a character back along `t` is adjoint to pushing a cocharacter forward along `t`. -/
theorem latticePairing_cocharacterMapInt_left {k : Type u} [Field k]
    {T T' : CommGroupScheme (Spec (CommRingCat.of k))} (t : T ⟶ T')
    (χ : characterLattice T') (ν : cocharacterLattice T) :
    latticePairing T' χ (RealTorusSpace.cocharacterMapInt t ν) = latticePairing T (t ≫ χ) ν := by
  rw [latticePairing_apply, latticePairing_apply]
  change gmEndEquiv k ((ν ≫ t) ≫ χ) = gmEndEquiv k (ν ≫ (t ≫ χ))
  rw [Category.assoc]

/-- Base change of cocharacters commutes with pushing forward along a homomorphism. -/
theorem baseChange_cocharacterMapInt (k K : Type u) [Field k] [Field K] [Algebra k K]
    {S T : CommGroupScheme (Spec (CommRingCat.of k))} (f : S ⟶ T) (lam : cocharacterLattice S) :
    cocharacterLattice.baseChange (algebraBaseMap k K) T (RealTorusSpace.cocharacterMapInt f lam) =
      RealTorusSpace.cocharacterMapInt ((CommGroupScheme.baseChange (algebraBaseMap k K)).map f)
        (cocharacterLattice.baseChange (algebraBaseMap k K) S lam) := by
  change (Gm.commBaseChangeIso _).inv ≫ (CommGroupScheme.baseChange (algebraBaseMap k K)).map
      (lam ≫ f) = ((Gm.commBaseChangeIso _).inv ≫
        (CommGroupScheme.baseChange (algebraBaseMap k K)).map lam) ≫
          (CommGroupScheme.baseChange (algebraBaseMap k K)).map f
  rw [Functor.map_comp, Category.assoc]

/-- A `ℤ`-linear functional on a submodule of a finitely generated abelian group extends to the
whole group after multiplication by a nonzero integer. -/
theorem exists_extension_smul {M : Type u} [AddCommGroup M] [Module.Finite ℤ M]
    (N : Submodule ℤ M) (φ : N →ₗ[ℤ] ℤ) :
    ∃ (m : ℤ) (ψ : M →ₗ[ℤ] ℤ), m ≠ 0 ∧ ∀ x : N, ψ x = m * φ x := by
  classical
  let incl : ℤ →ₗ[ℤ] ℚ := Algebra.linearMap ℤ ℚ
  have hincl : Function.Injective incl := fun a b h => by
    simpa [incl] using h
  obtain ⟨ψℚ, hψℚ⟩ := (Module.Baer.of_divisible ℚ).extension_property N.subtype
    Subtype.val_injective (incl ∘ₗ φ)
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := M)
  let m : ℤ := ∏ x ∈ s, ((ψℚ x).den : ℤ)
  have hm : m ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun x _ => by
    exact_mod_cast (ψℚ x).den_ne_zero)
  have hrange : ∀ z, (m • ψℚ) z ∈ LinearMap.range incl := by
    intro z
    have hz : z ∈ Submodule.span ℤ (s : Set M) := hs ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem x hx =>
      refine ⟨(∏ y ∈ s.erase x, ((ψℚ y).den : ℤ)) * (ψℚ x).num, ?_⟩
      simp only [incl, m, Algebra.linearMap_apply, LinearMap.smul_apply, zsmul_eq_mul,
        algebraMap_int_eq, eq_intCast]
      rw [← Finset.mul_prod_erase s _ hx]
      push_cast
      rw [← Rat.mul_den_eq_num]
      ring
    | zero => simpa only [map_zero] using Submodule.zero_mem _
    | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
    | smul a x _ hx => simpa only [map_zsmul] using Submodule.smul_mem _ a hx
  refine ⟨m, (LinearEquiv.ofInjective incl hincl).symm.toLinearMap ∘ₗ
    (m • ψℚ).codRestrict (LinearMap.range incl) hrange, hm, fun x => ?_⟩
  apply hincl
  have key := congrArg Subtype.val ((LinearEquiv.ofInjective incl hincl).apply_symm_apply
    ((m • ψℚ).codRestrict (LinearMap.range incl) hrange x))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  refine key.trans ?_
  change m • ψℚ (x : M) = incl (m • φ x)
  have hx := LinearMap.congr_fun hψℚ x
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hx
  rw [hx, map_zsmul]

/-- The cocharacter lattice of a torus over a field is torsion-free. -/
theorem torsionFree_cocharacterLattice (k : Type u) [Field k]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (hT : IsTorus T.toGrp) :
    Module.IsTorsionFree ℤ (cocharacterLattice T) := by
  let D := IsTorus.commonFiniteGaloisSplitting hT hT
  have := IsSplitTorus.torsionFree_cocharacterLattice
    (T := (CommGroupScheme.baseChange (algebraBaseMap k D.carrier)).obj T) D.split_left
  exact (cocharacterLattice.algebraBaseChange_injective k D.carrier T).moduleIsTorsionFree _
    (fun n x => map_zsmul _ n x)

section Galois

variable (k E : Type u) [Field k] [Field E] [Algebra k E] [FiniteDimensional k E] [IsGalois k E]

local notation "BC" => CommGroupScheme.baseChange (algebraBaseMap k E)

/-- The homomorphism `χ ↦ ∏_σ σ(y)^{⟨χ, σν₀⟩}` on characters of a base-changed torus. -/
def normCharacter (S : CommGroupScheme (Spec (CommRingCat.of k))) (y : Eˣ)
    (ν₀ : cocharacterLattice ((BC).obj S)) :
    characterLattice ((BC).obj S) →+ Additive Eˣ where
  toFun χ := Additive.ofMul (∏ σ : E ≃ₐ[k] E, (Units.map (σ : E →* E) y) ^
    (latticePairing ((BC).obj S) χ (cocharacterLattice.galoisRepresentation k E S σ ν₀)))
  map_zero' := by simp
  map_add' χ χ' := by
    simp only [map_add, LinearMap.add_apply, zpow_add, Finset.prod_mul_distrib, ofMul_mul]

omit [IsGalois k E] in
theorem normCharacter_apply (S : CommGroupScheme (Spec (CommRingCat.of k))) (y : Eˣ)
    (ν₀ : cocharacterLattice ((BC).obj S)) (χ : characterLattice ((BC).obj S)) :
    ((normCharacter k E S y ν₀ χ).toMul : E) = ∏ σ : E ≃ₐ[k] E, (σ (y : E)) ^
      (latticePairing ((BC).obj S) χ (cocharacterLattice.galoisRepresentation k E S σ ν₀)) := by
  simp only [normCharacter, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul, Units.coe_prod,
    Units.val_zpow_eq_zpow_val, Units.coe_map, MonoidHom.coe_ofClass]

omit [IsGalois k E] in
theorem normCharacter_galois (S : CommGroupScheme (Spec (CommRingCat.of k))) (y : Eˣ)
    (ν₀ : cocharacterLattice ((BC).obj S)) (σ : E ≃ₐ[k] E) (χ : characterLattice ((BC).obj S)) :
    ((normCharacter k E S y ν₀ (characterLattice.galoisRepresentation k E S σ χ)).toMul : E) =
      σ ((normCharacter k E S y ν₀ χ).toMul : E) := by
  rw [normCharacter_apply, normCharacter_apply, map_prod]
  refine Fintype.prod_equiv (Equiv.mulLeft σ⁻¹) _ _ (fun τ => ?_)
  rw [map_zpow₀, Equiv.coe_mulLeft, AlgEquiv.mul_apply, AlgEquiv.aut_inv,
    AlgEquiv.apply_symm_apply]
  have hτ : cocharacterLattice.galoisRepresentation k E S τ ν₀ =
      cocharacterLattice.galoisRepresentation k E S σ
        (cocharacterLattice.galoisRepresentation k E S (σ.symm * τ) ν₀) := by
    rw [← Module.End.mul_apply, ← map_mul, ← AlgEquiv.aut_inv, mul_inv_cancel_left]
  rw [hτ, latticePairing_galoisRepresentation]

/-- Let `f : S → S̄` be a homomorphism of tori over `k`, split by the finite Galois extension
`E`, surjective on `k`-points. If some unit of `E` has norm different from `1`, then every
Galois-invariant character of `S̄_E` killed by `f` is zero. -/
theorem eq_zero_of_invariant_of_comp_eq_zero
    {S Sbar : CommGroupScheme (Spec (CommRingCat.of k))} (f : S ⟶ Sbar)
    (hS : IsSplitTorus ((BC).obj S).toGrp) (hSbar : IsSplitTorus ((BC).obj Sbar).toGrp)
    (hf : ∀ t : Lie.AffinePoints Sbar.toGrp k, ∃ s : Lie.AffinePoints S.toGrp k,
      s ≫ (CommGroupScheme.groupHom f).hom.hom = t)
    (hE : ∃ y : Eˣ, (∏ σ : E ≃ₐ[k] E, σ (y : E)) ≠ 1)
    (a : characterLattice ((BC).obj Sbar))
    (ha : ∀ σ, characterLattice.galoisRepresentation k E Sbar σ a = a)
    (hfa : (BC).map f ≫ a = 0) : a = 0 := by
  classical
  by_contra ha0
  obtain ⟨d, a₀, ν₀, hd, rfl, hν₀⟩ := exists_primitive_of_ne_zero hSbar ha0
  have := (TorusSurjectionIsogenySection.characterLattice_free_finite hSbar).1
  have := (TorusSurjectionIsogenySection.characterLattice_free_finite hS).1
  have ha₀ : ∀ σ, characterLattice.galoisRepresentation k E Sbar σ a₀ = a₀ := by
    intro σ
    apply smul_right_injective _ hd
    simpa only [map_zsmul] using ha σ
  have hfa₀ : (BC).map f ≫ a₀ = 0 := by
    apply smul_right_injective _ hd
    simp only [smul_zero]
    rw [← Preadditive.comp_zsmul]
    exact hfa
  obtain ⟨y, hy⟩ := hE
  obtain ⟨h, hh⟩ := torusEquivariantCharacterValueDescent k E Sbar hSbar
    (normCharacter k E Sbar y ν₀) (normCharacter_galois k E Sbar y ν₀)
  obtain ⟨s, rfl⟩ := hf h
  have h1 := hh a₀
  rw [rationalBaseChangePoint_comp, ← Lie.characterValue_comp, hfa₀, Lie.characterValue_zero]
    at h1
  apply hy
  have h2 := congrArg (fun u : Eˣ => (u : E)) h1
  simp only [Units.val_one] at h2
  rw [normCharacter_apply] at h2
  refine Eq.trans ?_ h2.symm
  refine Finset.prod_congr rfl (fun τ _ => ?_)
  rw [latticePairing_galoisRepresentation_right, ha₀, hν₀, zpow_one]

/-- Pullback of characters along the base change of a homomorphism. -/
def characterPullback {S Sbar : CommGroupScheme (Spec (CommRingCat.of k))} (f : S ⟶ Sbar) :
    characterLattice ((BC).obj Sbar) →ₗ[ℤ] characterLattice ((BC).obj S) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun χ => (BC).map f ≫ χ
      map_zero' := by simp
      map_add' := fun χ χ' => Preadditive.comp_add _ _ _ _ _ _ }

omit [FiniteDimensional k E] [IsGalois k E] in
theorem characterPullback_apply {S Sbar : CommGroupScheme (Spec (CommRingCat.of k))}
    (f : S ⟶ Sbar) (χ : characterLattice ((BC).obj Sbar)) :
    characterPullback k E f χ = (BC).map f ≫ χ := rfl

/-- Under the hypotheses of `eq_zero_of_invariant_of_comp_eq_zero`, every character of `S̄_E`
killed by `f` pairs to zero with every base-changed `k`-rational cocharacter of `S̄`. -/
theorem latticePairing_baseChange_eq_zero
    {S Sbar : CommGroupScheme (Spec (CommRingCat.of k))} (f : S ⟶ Sbar)
    (hS : IsSplitTorus ((BC).obj S).toGrp) (hSbar : IsSplitTorus ((BC).obj Sbar).toGrp)
    (hf : ∀ t : Lie.AffinePoints Sbar.toGrp k, ∃ s : Lie.AffinePoints S.toGrp k,
      s ≫ (CommGroupScheme.groupHom f).hom.hom = t)
    (hE : ∃ y : Eˣ, (∏ σ : E ≃ₐ[k] E, σ (y : E)) ≠ 1)
    (ν : cocharacterLattice Sbar) (a : characterLattice ((BC).obj Sbar))
    (ha : (BC).map f ≫ a = 0) :
    latticePairing ((BC).obj Sbar) a (cocharacterLattice.baseChange (algebraBaseMap k E) Sbar ν)
      = 0 := by
  classical
  have hb : ∑ σ : E ≃ₐ[k] E, characterLattice.galoisRepresentation k E Sbar σ a = 0 := by
    apply eq_zero_of_invariant_of_comp_eq_zero k E f hS hSbar hf hE
    · intro σ
      rw [map_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun τ => ?_)
      rw [Equiv.coe_mulLeft, ← Module.End.mul_apply, ← map_mul]
    · rw [Preadditive.comp_sum]
      refine Finset.sum_eq_zero (fun τ _ => ?_)
      rw [← characterLattice.galoisRepresentation_precompose, ha, map_zero]
  have hsum : latticePairing ((BC).obj Sbar)
      (∑ σ : E ≃ₐ[k] E, characterLattice.galoisRepresentation k E Sbar σ a)
        (cocharacterLattice.baseChange (algebraBaseMap k E) Sbar ν) =
      (Fintype.card (E ≃ₐ[k] E) : ℤ) * latticePairing ((BC).obj Sbar) a
        (cocharacterLattice.baseChange (algebraBaseMap k E) Sbar ν) := by
    rw [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_congr rfl (fun τ _ => ?_), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h := latticePairing_galoisRepresentation k E Sbar τ a
      (cocharacterLattice.baseChange (algebraBaseMap k E) Sbar ν)
    rwa [cocharacterLattice.galoisRepresentation_baseChange] at h
  rw [hb, map_zero, LinearMap.zero_apply] at hsum
  have hcard : (Fintype.card (E ≃ₐ[k] E) : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact (mul_eq_zero.mp hsum.symm).resolve_left hcard

/-- Let `f : S → S̄` be a homomorphism of tori over `k`, both split by the finite Galois
extension `E`, surjective on `k`-points, and suppose some unit of `E` has norm different from
`1`. Then a nonzero multiple of every `k`-rational cocharacter of `S̄` lifts to a `k`-rational
cocharacter of `S`. -/
theorem exists_cocharacterMapInt_eq_smul_of_split
    {S Sbar : CommGroupScheme (Spec (CommRingCat.of k))} (f : S ⟶ Sbar) [IsAffineHom S.X.hom]
    (hS : IsSplitTorus ((BC).obj S).toGrp) (hSbar : IsSplitTorus ((BC).obj Sbar).toGrp)
    (hf : ∀ t : Lie.AffinePoints Sbar.toGrp k, ∃ s : Lie.AffinePoints S.toGrp k,
      s ≫ (CommGroupScheme.groupHom f).hom.hom = t)
    (hE : ∃ y : Eˣ, (∏ σ : E ≃ₐ[k] E, σ (y : E)) ≠ 1)
    (ν : cocharacterLattice Sbar) :
    ∃ (m : ℤ) (lam : cocharacterLattice S), m ≠ 0 ∧
      RealTorusSpace.cocharacterMapInt f lam = m • ν := by
  classical
  have : Module.Finite ℤ (characterLattice ((BC).obj S)) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite hS).2
  have hνE : ∀ σ, cocharacterLattice.galoisRepresentation k E Sbar σ
      (cocharacterLattice.baseChange (algebraBaseMap k E) Sbar ν) =
        cocharacterLattice.baseChange (algebraBaseMap k E) Sbar ν := fun σ =>
    cocharacterLattice.galoisRepresentation_baseChange k E Sbar σ ν
  let g := characterPullback k E f
  let L : characterLattice ((BC).obj Sbar) →ₗ[ℤ] ℤ :=
    (latticePairing ((BC).obj Sbar)).flip
      (cocharacterLattice.baseChange (algebraBaseMap k E) Sbar ν)
  have hL : LinearMap.ker g ≤ LinearMap.ker L := fun a ha =>
    latticePairing_baseChange_eq_zero k E f hS hSbar hf hE ν a ha
  let φ : LinearMap.range g →ₗ[ℤ] ℤ :=
    (LinearMap.ker g).liftQ L hL ∘ₗ g.quotKerEquivRange.symm.toLinearMap
  have hφ : ∀ χ, φ ⟨g χ, LinearMap.mem_range_self g χ⟩ = L χ := by
    intro χ
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  obtain ⟨m, ψ, hm, hψ⟩ := exists_extension_smul (LinearMap.range g) φ
  obtain ⟨lam₁, hlam₁⟩ := hS.isPerfPair_latticePairing.bijective_right.surjective ψ
  have hp₁ : ∀ χ, latticePairing ((BC).obj S) χ lam₁ = ψ χ := fun χ =>
    LinearMap.congr_fun hlam₁ χ
  have h₁ : RealTorusSpace.cocharacterMapInt ((BC).map f) lam₁ =
      m • cocharacterLattice.baseChange (algebraBaseMap k E) Sbar ν := by
    apply hSbar.isPerfPair_latticePairing.bijective_right.injective
    refine LinearMap.ext fun χ => ?_
    rw [LinearMap.flip_apply, LinearMap.flip_apply, latticePairing_cocharacterMapInt_left,
      map_zsmul]
    calc latticePairing ((BC).obj S) ((BC).map f ≫ χ) lam₁ = ψ (g χ) := hp₁ _
      _ = m * φ ⟨g χ, LinearMap.mem_range_self g χ⟩ := hψ ⟨g χ, LinearMap.mem_range_self g χ⟩
      _ = m * L χ := by rw [hφ]
      _ = _ := rfl
  let lamE := ∑ σ : E ≃ₐ[k] E, cocharacterLattice.galoisRepresentation k E S σ lam₁
  have hinv : ∀ σ, cocharacterLattice.galoisRepresentation k E S σ lamE = lamE := by
    intro σ
    simp only [lamE, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun τ => ?_)
    rw [Equiv.coe_mulLeft, ← Module.End.mul_apply, ← map_mul]
  have hfE : RealTorusSpace.cocharacterMapInt ((BC).map f) lamE =
      ((Fintype.card (E ≃ₐ[k] E) : ℤ) * m) •
        cocharacterLattice.baseChange (algebraBaseMap k E) Sbar ν := by
    simp only [lamE, map_sum]
    rw [Finset.sum_congr rfl (fun τ _ => ?_), Finset.sum_const, Finset.card_univ, mul_smul,
      natCast_zsmul]
    change cocharacterLattice.galoisRepresentation k E S τ lam₁ ≫ (BC).map f = _
    rw [← cocharacterLattice.galoisRepresentation_postcompose]
    change cocharacterLattice.galoisRepresentation k E Sbar τ
      (RealTorusSpace.cocharacterMapInt ((BC).map f) lam₁) = _
    rw [h₁, map_zsmul, hνE]
  refine ⟨(Fintype.card (E ≃ₐ[k] E) : ℤ) * m, cocharacterLattice.descend k E S lamE hinv,
    mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero) hm, ?_⟩
  apply cocharacterLattice.algebraBaseChange_injective k E Sbar
  rw [baseChange_cocharacterMapInt, cocharacterLattice.baseChange_descend, hfE, map_zsmul]

end Galois

/-- Let `f : S → S̄` be a homomorphism of tori over a field `k` with a unit different from `1`,
surjective on `k`-points. Then a nonzero multiple of every `k`-rational cocharacter of `S̄` is
the image of a `k`-rational cocharacter of `S`. -/
theorem exists_cocharacterMapInt_eq_smul (k : Type u) [Field k]
    {S Sbar : CommGroupScheme (Spec (CommRingCat.of k))} (f : S ⟶ Sbar)
    (hS : IsTorus S.toGrp) (hSbar : IsTorus Sbar.toGrp)
    (hf : ∀ t : Lie.AffinePoints Sbar.toGrp k, ∃ s : Lie.AffinePoints S.toGrp k,
      s ≫ (CommGroupScheme.groupHom f).hom.hom = t)
    (hk : ∃ c : kˣ, c ≠ 1) (ν : cocharacterLattice Sbar) :
    ∃ (m : ℤ) (lam : cocharacterLattice S), m ≠ 0 ∧
      RealTorusSpace.cocharacterMapInt f lam = m • ν := by
  let D := IsTorus.commonFiniteGaloisSplitting hS hSbar
  have : IsAffineHom S.X.hom := hS.isMultiplicativeType.isAffineHom
  exact exists_cocharacterMapInt_eq_smul_of_split k D.carrier f D.split_left D.split_right hf
    (exists_prod_galois_ne_one k D.carrier hk) ν

end RationalCocharacterLift

end Langlands.GroupScheme
