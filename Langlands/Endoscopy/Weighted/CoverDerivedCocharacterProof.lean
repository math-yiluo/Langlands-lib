import Langlands.Endoscopy.Weighted.CoverDerivedCocharacter
import Langlands.Endoscopy.Weighted.CoverLeviTorusProof
import Langlands.Endoscopy.Weighted.LeviTorusPairing
import Langlands.GroupScheme.CentralIsogeny.KernelTorsion
import Langlands.GroupScheme.CentralIsogeny.PowerLift
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.Torus.CharacterMapHom
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.StandardCocharacterFiniteness
import Langlands.GroupScheme.SimplyConnected.CoverPreimageCharacters

/-!
# Cocharacters of `A_R` in the derived group come from the split centre of the cover: proof

This module proves `CoverDerivedCocharacterStatement` (Waldspurger, Math. Ann. 343 (2009), §4.4,
p. 147). A positive multiple of the cocharacter `κ` of `D_der` lifts through the central isogeny
`D_sc → D_der`, and the lift `ψ` factors through the preimage `R_sc` of `R`. The rational
characters of `R_sc` restrict injectively, with finite cokernel, to the characters of the torus
`A_{R_sc}` of the arrangement, so pairing the characters of `R_sc` with `ψ` defines, up to a
positive multiple, a cocharacter `ξ` of `A_{R_sc}`. Its image under `τ` is a multiple of `ν`,
which is checked on the characters of `A_R` restricted from `R` (`CA.compat`, `V.finiteIndex`).
The centrality of the lift in `R_sc` is not needed.

`coverDerivedCocharacter` uses `CoverDerivedCocharacter.exists_hom_comp_restrictCharacter_eq_nsmul`
for the pairing step. `CoverDerivedCocharacter.coverDerivedCocharacter` constructs an additive
section up to a multiple directly on the characters of `A_{R_sc}`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.CoverPreimage GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w w'

attribute [local instance] twistedHeightTopology

namespace CoverDerivedCocharacter

variable {k : Type u} [Field k]

/-- Restriction of characters along a composite `f ≫ g`, with `f` out of a commutative group
scheme, is restriction along `g` followed by restriction along `f`. -/
theorem restrictCharacter_comp {A : CommGroupScheme (Spec (CommRingCat.of k))}
    {M N : GroupScheme (Spec (CommRingCat.of k))} (f : A.toGrp ⟶ M) (g : M ⟶ N)
    (χ : rationalCharacters N) :
    restrictCharacter (f ≫ g) χ = restrictCharacter f (characterRestrict g χ) :=
  congrArg Additive.ofMul (Category.assoc _ _ _)

/-- **Cocharacters from functionals on characters.** Let `f : A → M` be a homomorphism from a
split torus `A` such that restriction of rational characters along `f` is injective and every
character of `A` has a positive multiple restricted from `M`. Then every additive map
`φ : X^*(M) → X^*(T)` is, up to a positive multiple `e`, restriction along `ξ ≫ f` for some
`ξ : T ⟶ A`: `ξ ≫ (χ ∘ f) = e • φ χ` for every rational character `χ` of `M`. -/
theorem exists_hom_comp_restrictCharacter_eq_nsmul
    {M : GroupScheme (Spec (CommRingCat.of k))}
    {A T : CommGroupScheme (Spec (CommRingCat.of k))} (hA : IsSplitTorus A.toGrp)
    (f : A.toGrp ⟶ M)
    (hinj : ∀ χ χ' : rationalCharacters M,
      restrictCharacter f χ = restrictCharacter f χ' → χ = χ')
    (hfin : ∀ ψ : characterLattice A, ∃ n : ℕ, 0 < n ∧
      ∃ χ : rationalCharacters M, restrictCharacter f χ = n • ψ)
    (φ : rationalCharacters M →+ characterLattice T) :
    ∃ (e : ℕ) (ξ : T ⟶ A), 0 < e ∧
      ∀ χ : rationalCharacters M, ξ ≫ restrictCharacter f χ = e • φ χ := by
  classical
  let r : rationalCharacters M →+ characterLattice A := characterRestrict f
  have hr : ∀ χ, r χ = restrictCharacter f χ := fun _ => rfl
  have hinj' : ∀ χ χ', r χ = r χ' → χ = χ' := hinj
  have := hA.finite_characterLattice
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℤ (characterLattice A)).FG)
  choose n hn χ hχ using hfin
  have he : 0 < ∏ ψ ∈ s, n ψ := Finset.prod_pos fun ψ _ => hn ψ
  have hmem : ∀ ψ : characterLattice A, ∃ χ' : rationalCharacters M,
      r χ' = (∏ ψ ∈ s, n ψ) • ψ := by
    intro ψ
    have hψ : ψ ∈ Submodule.span ℤ (s : Set (characterLattice A)) := by
      rw [hs]
      exact Submodule.mem_top
    induction hψ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem n hx
      refine ⟨m • χ x, ?_⟩
      rw [map_nsmul, hr, hχ, smul_smul, hm, mul_comm]
    | zero => exact ⟨0, by rw [map_zero, smul_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb, smul_add]⟩
    | smul c x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨c • a, by rw [map_zsmul, ha, smul_comm]⟩
  choose G hG using hmem
  let F' : characterLattice A →+ characterLattice T :=
    { toFun := fun ψ => φ (G ψ)
      map_zero' := by
        rw [hinj' (G 0) 0 (by rw [hG, smul_zero, map_zero]), map_zero]
      map_add' := fun x y => by
        rw [hinj' (G (x + y)) (G x + G y) (by rw [hG, map_add, hG, hG, smul_add]), map_add] }
  refine ⟨∏ ψ ∈ s, n ψ, hA.homOfCharacterMap F', he, fun χ' => ?_⟩
  rw [← hr, hA.homOfCharacterMap_comp]
  change φ (G (r χ')) = _
  rw [hinj' (G (r χ')) ((∏ ψ ∈ s, n ψ) • χ') (by rw [hG, map_nsmul]), map_nsmul]

private theorem groupHom_comp' {A B D : CommGroupScheme (Spec (CommRingCat.of k))}
    (f : A ⟶ B) (g : B ⟶ D) :
    CommGroupScheme.groupHom (f ≫ g) =
      CommGroupScheme.groupHom f ≫ CommGroupScheme.groupHom g :=
  rfl

/-- **Cocharacters of `A_R` in the derived group come from the split centre of the cover**
(Waldspurger §4.4, p. 147), by constructing an additive section up to a multiple on the
character lattice of `A_{R_sc}`. -/
theorem coverDerivedCocharacter : CoverDerivedCocharacterStatement.{u, v, w, w'} := by
  intro F _ _ _ _ G M _ X B U m T H _ _ i j P C L E _ _ _ A₀ i₀ R Rr V Q FLv CL CA ν κ hκ
  -- Step 1: a positive multiple of `κ` lifts through the central isogeny `D_sc → D_der`.
  have hπ := CL.isCover.isSimplyConnectedCover.isCentralIsogeny
  obtain ⟨N, hN, hk⟩ := hπ.exists_pow_eq_one_kernel
  obtain ⟨Φ, hΦ⟩ := hπ.exists_comp_eq_multiplication_comp κ hk
  have hmul : multiplication (Gm (Spec (CommRingCat.of F))).toGrp ((2 * N : ℕ) : ℤ) =
      CommGroupScheme.groupHom ((2 * N) • 𝟙 (Gm (Spec (CommRingCat.of F)))) := by
    rw [multiplication, zpow_natCast]
    rfl
  have hΦd : Φ ≫ CL.π ≫ CL.d =
      CommGroupScheme.groupHom ((2 * N) • ν) ≫ V.fM ≫ L.l ≫ L.p := by
    rw [← Category.assoc, hΦ, Category.assoc, hκ, hmul, V.inLevi, ← Category.assoc,
      ← groupHom_comp', ← Category.assoc, Preadditive.nsmul_comp, Category.id_comp,
      groupHom_comp', Category.assoc]
  -- Step 2: the lift lies in the preimage `R_sc` of `R`.
  have hle : SubgroupFunctor.range Φ ≤
      (SubgroupFunctor.range (L.l ≫ L.p)).comap (CL.π ≫ CL.d) := by
    intro S x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.1 hx
    rw [SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range]
    refine ⟨y ≫ (CommGroupScheme.groupHom ((2 * N) • ν) ≫ V.fM).hom.hom, ?_⟩
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, hΦd,
      Category.assoc]
  let φ := CL.preimageR.liftOfLE Φ hle
  have hφ : φ ≫ CL.rIncl ≫ CL.incl = Φ := CL.preimageR.liftOfLE_comp Φ hle
  have hφR : φ ≫ CL.πR = CommGroupScheme.groupHom ((2 * N) • ν) ≫ V.fM := by
    have : Mono (L.l ≫ L.p).hom.hom := V.centralizer.1
    have h : (φ ≫ CL.πR) ≫ L.l ≫ L.p =
        (CommGroupScheme.groupHom ((2 * N) • ν) ≫ V.fM) ≫ L.l ≫ L.p := by
      rw [Category.assoc, ← CL.comp_eq, Category.assoc, ← hΦd, ← hφ]
      simp only [Category.assoc]
    apply Grp.hom_ext
    apply (cancel_mono (L.l ≫ L.p).hom.hom).1
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, h]
  -- Step 3: a common multiple of the characters of `A_{R_sc}` is restricted from `R_sc`.
  let rs := restrictCharacterHom CA.Vs.fM
  have hinj : ∀ χ χ' : rationalCharacters CL.small, rs χ = rs χ' → χ = χ' :=
    fun χ χ' h => congrArg Subtype.val (CA.Vs.injective ⟨χ, fun _ => rfl⟩ ⟨χ', fun _ => rfl⟩ h)
  obtain ⟨e, he, hχe⟩ : ∃ e : ℕ, 0 < e ∧ ∀ ψ : characterLattice CA.Vs.torus,
      ∃ χ : rationalCharacters CL.small, rs χ = e • ψ := by
    classical
    have := CA.Vs.split.finite_characterLattice
    obtain ⟨s, hs⟩ :=
      (Module.Finite.fg_top : (⊤ : Submodule ℤ (characterLattice CA.Vs.torus)).FG)
    choose n hn χ hχ using CA.Vs.finiteIndex
    refine ⟨∏ ψ ∈ s, n ψ, Finset.prod_pos fun ψ _ => hn ψ, fun ψ => ?_⟩
    have hψ : ψ ∈ Submodule.span ℤ (s : Set (characterLattice CA.Vs.torus)) := by
      rw [hs]
      exact Submodule.mem_top
    induction hψ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem n hx
      refine ⟨c • (χ x).val, ?_⟩
      rw [map_nsmul, restrictCharacterHom_apply, hχ, smul_smul, hc, mul_comm]
    | zero => exact ⟨0, by rw [map_zero, smul_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb, smul_add]⟩
    | smul c x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨c • a, by rw [map_zsmul, ha, smul_comm]⟩
  choose χ hχ using hχe
  let Gχ : characterLattice CA.Vs.torus →+ rationalCharacters CL.small :=
    { toFun := χ
      map_zero' := hinj _ _ (by rw [hχ, smul_zero, map_zero])
      map_add' := fun x y => hinj _ _ (by rw [hχ, map_add, hχ, hχ, smul_add]) }
  -- The cocharacter `μs` of `A_{R_sc}` pairing with characters of `R_sc` as `e • φ`.
  let μs : cocharacterLattice CA.Vs.torus :=
    CA.Vs.split.homOfCharacterMap ((restrictCharacterHom φ).comp Gχ)
  have hμ : ∀ χ' : rationalCharacters CL.small,
      μs ≫ restrictCharacter CA.Vs.fM χ' = e • restrictCharacter φ χ' := by
    intro χ'
    have hG : Gχ (rs χ') = e • χ' := hinj _ _ (by
      change rs (χ (rs χ')) = _
      rw [hχ, map_nsmul])
    rw [← restrictCharacterHom_apply CA.Vs.fM, IsSplitTorus.homOfCharacterMap_comp,
      AddMonoidHom.comp_apply, hG, map_nsmul, restrictCharacterHom_apply]
  -- Step 4: `μs ≫ τ = (e * (2 * N)) • ν`, tested on the characters of `A_R`.
  refine ⟨e * (2 * N), Nat.mul_pos he (Nat.mul_pos (by decide) hN), μs, ?_⟩
  apply V.split.hom_ext_of_characters
  intro ψ
  obtain ⟨n, hn, χR, hχR⟩ := V.finiteIndex ψ
  have key : n • ((μs ≫ CA.τ) ≫ ψ) = n • (((e * (2 * N)) • ν) ≫ ψ) := by
    rw [← Preadditive.comp_nsmul, ← Preadditive.comp_nsmul, ← hχR, Category.assoc,
      ← restrictCharacter_groupHom_comp, ← CA.compat, restrictCharacter_comp, hμ,
      ← restrictCharacter_comp, hφR, restrictCharacter_groupHom_comp, hχR,
      Preadditive.nsmul_comp, Preadditive.nsmul_comp, Preadditive.comp_nsmul]
    simp only [smul_smul, mul_assoc]
  have h0 : n • ((μs ≫ CA.τ) ≫ ψ - ((e * (2 * N)) • ν) ≫ ψ) = 0 := by
    rw [smul_sub, key, sub_self]
  exact sub_eq_zero.1 ((isSplitTorus_gm (S := Spec (CommRingCat.of F))).eq_zero_of_nsmul_eq_zero
    hn h0)

end CoverDerivedCocharacter

open CoverDerivedCocharacter in
/-- **Cocharacters of `A_R` in the derived group come from the split centre of the cover**
(Waldspurger §4.4, p. 147): `CoverDerivedCocharacterStatement`. -/
theorem coverDerivedCocharacter : CoverDerivedCocharacterStatement.{u, v, w, w'} := by
  intro F _ _ _ _ G M _ X B U m T H _ _ i j P C L E _ _ _ A₀ i₀ R Rr V Q FLv CL CA ν κ hκ
  -- Step 1: a multiple `[2N] ≫ κ` lifts through the central isogeny `D_sc → D_der`.
  have hπ := CL.isCover.isSimplyConnectedCover.isCentralIsogeny
  have hπf := isCentralFppfCover_of_isCentralIsogeny hπ
  have := hπf.quasiCompact
  have := hπf.flat
  have := hπf.surjective
  obtain ⟨N, hNpos, hN⟩ := hπf.exponent
  obtain ⟨Φ, hΦ⟩ := CentralPowerLift.exists_comp_eq_multiplication_comp κ hπf.central hN
  have hmul : multiplication (Gm (Spec (CommRingCat.of F))).toGrp ((2 * N : ℕ) : ℤ) =
      CommGroupScheme.groupHom ((2 * N) • 𝟙 (Gm (Spec (CommRingCat.of F)))) := by
    rw [multiplication, zpow_natCast]
    rfl
  have h1 : ((2 * N) • 𝟙 (Gm (Spec (CommRingCat.of F)))) ≫ ν ≫ V.f = ((2 * N) • ν) ≫ V.f := by
    rw [Preadditive.nsmul_comp, Category.id_comp, Preadditive.nsmul_comp]
  have hΦd : Φ ≫ CL.π ≫ CL.d =
      CommGroupScheme.groupHom ((2 * N) • ν) ≫ V.fM ≫ L.l ≫ L.p := by
    rw [← Category.assoc, hΦ, Category.assoc, hκ, hmul, V.inLevi, ← Category.assoc,
      ← Category.assoc]
    exact congrArg (fun t => CommGroupScheme.groupHom t ≫ i₀) h1
  -- Step 2: the lift factors through the preimage `R_sc` of `R`.
  have hf : SubgroupFunctor.range Φ ≤
      (SubgroupFunctor.range (L.l ≫ L.p)).comap (CL.π ≫ CL.d) := by
    intro Y g hg
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.1 hg
    refine SubgroupFunctor.mem_comap.2 (SubgroupFunctor.mem_range.2
      ⟨y ≫ (CommGroupScheme.groupHom ((2 * N) • ν) ≫ V.fM).hom.hom, ?_⟩)
    have h := congrArg (fun t => y ≫ t.hom.hom) hΦd
    simp only [Grp.comp_hom_hom, Category.assoc] at h ⊢
    exact h.symm
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ CL.small,
      ψ ≫ CL.rIncl ≫ CL.incl = Φ :=
    ⟨_, SubgroupFunctor.IsRepresentedBy.factorHom_comp CL.preimageR Φ hf⟩
  have hψR : ψ ≫ CL.πR = CommGroupScheme.groupHom ((2 * N) • ν) ≫ V.fM := by
    apply V.centralizer.hom_ext
    have h := hΦd
    rw [← hψ] at h
    simp only [Category.assoc, CL.comp_eq] at h
    simpa only [Category.assoc] using h
  -- Step 3: pairing with `ψ` gives, up to a multiple, a cocharacter `ξ` of `A_{R_sc}`.
  have hinjs : ∀ χ χ' : rationalCharacters CL.small,
      restrictCharacter CA.Vs.fM χ = restrictCharacter CA.Vs.fM χ' → χ = χ' := fun χ χ' h =>
    congrArg Subtype.val (CA.Vs.injective ⟨χ, fun _ => rfl⟩ ⟨χ', fun _ => rfl⟩ h)
  have hfins : ∀ ψ' : characterLattice CA.Vs.torus, ∃ n : ℕ, 0 < n ∧
      ∃ χ : rationalCharacters CL.small, restrictCharacter CA.Vs.fM χ = n • ψ' := by
    intro ψ'
    obtain ⟨n, hn, χ, hχ⟩ := CA.Vs.finiteIndex ψ'
    exact ⟨n, hn, χ.val, hχ⟩
  let φ : rationalCharacters CL.small →+ characterLattice (Gm (Spec (CommRingCat.of F))) :=
    characterRestrict ψ
  obtain ⟨e, ξ, he, hξ⟩ :=
    exists_hom_comp_restrictCharacter_eq_nsmul CA.Vs.split CA.Vs.fM hinjs hfins φ
  -- Step 4: `ξ ≫ τ = (e * 2N) • ν`, checked on characters of `A_R` restricted from `R`.
  refine ⟨e * (2 * N), Nat.mul_pos he (by omega), ξ, ?_⟩
  apply V.split.hom_ext_of_characters
  intro c
  obtain ⟨n', hn', χ, hχ⟩ := V.finiteIndex c
  have key : (ξ ≫ CA.τ) ≫ restrictCharacter V.fM χ.val =
      (e * (2 * N)) • (ν ≫ restrictCharacter V.fM χ.val) := by
    calc (ξ ≫ CA.τ) ≫ restrictCharacter V.fM χ.val
        = ξ ≫ restrictCharacter (CA.Vs.fM ≫ CL.πR) χ.val := by
          rw [CA.compat, restrictCharacter_groupHom_comp, Category.assoc]
      _ = ξ ≫ restrictCharacter CA.Vs.fM (characterRestrict CL.πR χ.val) := by
          rw [restrictCharacter_comp]
      _ = e • φ (characterRestrict CL.πR χ.val) := hξ _
      _ = e • restrictCharacter (ψ ≫ CL.πR) χ.val := by
          rw [restrictCharacter_comp]
          rfl
      _ = e • restrictCharacter (CommGroupScheme.groupHom ((2 * N) • ν) ≫ V.fM) χ.val := by
          rw [hψR]
      _ = e • (((2 * N) • ν) ≫ restrictCharacter V.fM χ.val) := by
          rw [restrictCharacter_groupHom_comp]
      _ = (e * (2 * N)) • (ν ≫ restrictCharacter V.fM χ.val) := by
          rw [Preadditive.nsmul_comp, smul_smul]
  have h2 : n' • ((ξ ≫ CA.τ) ≫ c) = n' • (((e * (2 * N)) • ν) ≫ c) := by
    rw [← Preadditive.comp_nsmul, ← hχ, key, hχ, Preadditive.comp_nsmul,
      Preadditive.nsmul_comp, smul_comm]
  refine sub_eq_zero.1 (isSplitTorus_gm.eq_zero_of_nsmul_eq_zero hn' ?_)
  rw [smul_sub, h2, sub_self]

end Langlands.Endoscopy.Weighted
