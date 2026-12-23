import Langlands.Endoscopy.Rigid.SL2PairingRefinement
import Langlands.Endoscopy.Rigid.SL2PairingLifts
import Langlands.Endoscopy.Rigid.SL2PairingCohomology
import Langlands.Endoscopy.Rigid.SL2PairingInverse
import Langlands.Endoscopy.Rigid.TorusLevelEvaluation

/-! # Proof: the pairing term of (5.1) is `±1` on `SL₂` and `±i` on its quaternion form -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.SL2

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.Data.SL2EllipticTorus
open Langlands.Endoscopy.TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false

/-- The isomorphism `S ≅ E¹` given by an isomorphism of commutative group schemes `f : S_H → S`,
an isomorphism `iH : S_H → H` and `H ≅ E¹`. -/
def normOneIsoOfMaximal {F : Type u} [Field F] {E : Type u} [Field E] [Algebra F E]
    [FiniteDimensional F E]
    {H : GroupScheme (Spec (CommRingCat.of F))} {S TH : CommGroupScheme (Spec (CommRingCat.of F))}
    (iH : TH.toGrp ⟶ H) [IsIso iH] (f : TH ⟶ S) [IsIso f]
    (φ : H ≅ WeilGm.normOne (CommRingCat.of F) E) :
    S.toGrp ≅ WeilGm.normOne (CommRingCat.of F) E :=
  ({ hom := CommGroupScheme.groupHom f
     inv := CommGroupScheme.groupHom (inv f)
     hom_inv_id := congrArg Additive.toMul (IsIso.hom_inv_id f)
     inv_hom_id := congrArg Additive.toMul (IsIso.inv_hom_id f) } :
      TH.toGrp ≅ S.toGrp).symm ≪≫ asIso iH ≪≫ φ

/-- The square of an element of `Ȳ_+` under a character `ṡ_S` of `Ȳ_+`. -/
theorem sq_apply_mk {F K : Type u} [Field F] [Field K] [Algebra F K] {XS : TorusObject F}
    (sS : TorusDualPlus (K := K) XS) (y : Ylat F K XS.Sbar) :
    sS (Multiplicative.ofAdd (YbarPlus.mk XS.q y)) ^ 2 =
      sS (Multiplicative.ofAdd (YbarPlus.mk XS.q ((2 : ℤ) • y))) := by
  rw [← map_pow, pow_two, ← ofAdd_add, two_zsmul]
  rfl

/-- `((-1)^k)^2 = 1` in `ℂˣ`. -/
theorem neg_one_zpow_sq (k : ℤ) : ((-1 : ℂˣ) ^ k) ^ 2 = 1 := by
  rcases Int.even_or_odd k with h | h
  · rw [h.neg_one_zpow, one_pow]
  · rw [h.neg_one_zpow, neg_one_sq]

/-- **Part (i): the square of the pairing term.** -/
theorem rigidFactorTerms_sq (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K]
    [IsSepClosure F K] [IsGalois F K] (inv : cohomology (unitsModule F K) 2 → RationalModIntegers)
    (W : UExtension F K) (iotaT : TorusFamily W) (hι : IsKalethaTorusFamily inv W iotaT)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E]
    (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K)
    (WF : Type u) [Group WF] [TopologicalSpace WF] [IsTopologicalGroup WF]
    (q : WF →ₜ* (K ≃ₐ[F] K)) (hq : DenseRange q)
    (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
    (hXG : XG.IsValid K) (dG : GaloisPinningData F K XG.G)
    (jG : PinnedDualTorus dG →* ComplexGL 3)
    (xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL 3)
    (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    [IsAffineHom XH.Gbar.X.hom] (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
    (jH : PinnedDualTorus dH →* ComplexGL 3)
    (xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL 3)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
      cocharacterLattice dG.toSplitPinning.torus)
    (ζ : XG.Z ≅ XH.Z) (s : ReductiveDualPlus hXH)
    (hSL : Nonempty (XG.G ≅ SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)))
    (hcard : Nat.card (pointSubgroup K XG.z) = 2)
    (hnorm : Nonempty (XH.G ≅ WeilGm.normOne (CommRingCat.of F) E))
    (hD : IsRefinedEndoscopicDatum (quadraticDatum τ q hq h₂) q.toMonoidHom XG dG jG xG
      XH hXH dH jH xH ℓ ζ s)
    (Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ)
    (t : RigidInnerTwist W XG.G XG.z) (gH : affinePoints XH.G (CommAlgCat.of F F))
    (δ' : t.target.affinePoints (CommAlgCat.of F F)) (a : ℂ) (b : ℂˣ)
    (hab : IsRigidFactorTerms iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' a b) :
    (t.cohomologyClass = (RigidInnerTwist.trivial W XG.G XG.z).cohomologyClass → b ^ 2 = 1) ∧
      (t.cohomologyClass ≠ (RigidInnerTwist.trivial W XG.G XG.z).cohomologyClass →
        b ^ 2 = -1) := by
  obtain ⟨δ, δK, d, XS, hXS, ζS, iS, TH, iH, f, δH, κ, hκσ, hκZ, c, jbar, sS, -, -, -, h4,
    h5, -, -, -, -, h10, -, h12, h13, h14, -, hb⟩ := hab
  obtain ⟨φH⟩ := hnorm
  obtain ⟨φG⟩ := hSL
  have hTH : IsTorus XH.G := IsTorus.of_iso φH (WeilGm.normOne_isTorus_of_finite_separable F E)
  have : IsIso iH := h4.isIso_of_torus hTH
  have : IsIso f := h5
  let e : XS.S.toGrp ≅ WeilGm.normOne (CommRingCat.of F) E := normOneIsoOfMaximal iH f φH
  obtain ⟨zc, rfl⟩ : ∃ zc, RigidH1.mk W zc = c := ⟨c.out, Quotient.out_eq c⟩
  obtain ⟨ybar, hy⟩ := Submodule.mkQ_surjective _ ((iotaT XS hXS).symm (RigidH1.mk W zc)).val
  have hy' : YbarPlus.mk XS.q ybar = ((iotaT XS hXS).symm (RigidH1.mk W zc)).val := hy
  have hbval : b = sS (Multiplicative.ofAdd (YbarPlus.mk XS.q ybar)) := by
    rw [hb, hy']
    rfl
  -- the sign of `ṡ_S` on the image of `X_*(S)`
  have hex := exists_sS_latticeMap_ne_one hXH s iH f jbar sS h13 h14
    (hD.centerImage_ne_one (quadraticDatum_s_ne_one τ q hq h₂))
  obtain ⟨σ0, hσ0⟩ : ∃ σ0, σ0 ∉ ((quadraticSubgroup h₂ τ : OpenNormalSubgroup (K ≃ₐ[F] K)) :
      Subgroup (K ≃ₐ[F] K)) := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hidx := quadraticSubgroup_index h₂ τ
    rw [(Subgroup.eq_top_iff' _).2 h, Subgroup.index_top] at hidx
    exact absurd hidx (by norm_num)
  have hσ : ∀ y, LocalDuality.torusAction F K XS.S σ0 y = -y := fun y => by
    rw [normOne_torusAction h₂ τ e σ0 y]
    split_ifs with h
    · exact absurd ((mem_quadraticSubgroup h₂ τ σ0).2 h) hσ0
    · rfl
  have hsign := sS_latticeMap_eq_neg_one_zpow sS σ0 hσ (normOneCoordinate h₂ τ e) hex
  -- restriction to `u`
  have hiff := restrictCocycle_eq_one_iff_of_map_eq_invariant hXG.central hsurj d κ hκσ hκZ
    h10.1 zc h12
  have hG := exists_coboundary_of_iso_specialLinear (K := K) φG
  constructor
  · intro htriv
    have h1 : restrictCocycle W zc = 1 :=
      hiff.2 (restrictCocycle_eq_one_of_rigidH1_mk_eq_trivial W htriv)
    obtain ⟨dd, hdd⟩ :=
      exists_latticeMap_eq_of_restrictCocycle_eq_one hι hsurj h₂ τ hXS e zc ybar hy' h1
    rw [hbval, hdd, hsign dd]
    exact neg_one_zpow_sq _
  · intro hne
    obtain ⟨n, ψ, lam, hres, hlam, hψ⟩ :=
      exists_restrictCocycle_quadratic hι h₂ τ hXS e zc ybar hy'
    -- `Z(K)` has exponent `2`
    have hZ2 : ∀ g ∈ pointSubgroup K XS.z, g ^ 2 = 1 := by
      intro g hg
      have hz := hκZ g hg
      rw [Subgroup.mem_subgroupOf] at hz
      have hu : (⟨_, hz⟩ : pointSubgroup K XG.z) ^ 2 = 1 := by
        rw [← hcard]
        exact pow_card_eq_one'
      apply h10.1
      rw [map_pow, map_one]
      apply Subtype.ext
      rw [SubgroupClass.coe_pow, OneMemClass.coe_one]
      exact congrArg Subtype.val hu
    have hev : ∀ x : Kˣ, x ^ (n : ℕ) = 1 → cocharacterEval ((2 : ℤ) • lam) x = 1 := by
      intro x hx
      rw [cocharacterEval_zsmul, ← hψ x hx]
      obtain ⟨w, hw⟩ := hsurj (⟨quadraticSubgroup h₂ τ, n⟩ : Level F K)
        (levelDelta (⟨quadraticSubgroup h₂ τ, n⟩ : Level F K) x hx)
      have hmem := restrictCocycle_mem W zc w
      rw [hres, MonoidHom.comp_apply, hw] at hmem
      rw [zpow_two, ← pow_two]
      exact hZ2 _ hmem
    obtain ⟨dd, hdd⟩ := exists_zsmul_eq_of_cocharacterEval_eq_one hXS.isTorus n.pos hev
    have hn0 : (((n : ℕ) : ℤ)) ≠ 0 := by exact_mod_cast n.ne_zero
    have hqdd : latticeMap XS.q dd = (2 : ℤ) • ybar := by
      apply zsmul_cancel_of_isTorus hXS.isTorus_bar hn0
      rw [← map_zsmul, ← hdd, map_zsmul, hlam, smul_comm]
    have hb2 : b ^ 2 = (-1 : ℂˣ) ^ normOneCoordinate h₂ τ e dd := by
      rw [hbval, sq_apply_mk, ← hqdd, hsign dd]
    rcases Int.even_or_odd (normOneCoordinate h₂ τ e dd) with ⟨m, hm⟩ | hodd
    · exfalso
      apply hne
      let dd' := (normOneCoordinate h₂ τ e).symm m
      have hdd' : dd = (2 : ℤ) • dd' := by
        apply (normOneCoordinate h₂ τ e).injective
        rw [show normOneCoordinate h₂ τ e ((2 : ℤ) • dd') = (2 : ℤ) • normOneCoordinate h₂ τ e dd'
          from map_zsmul (normOneCoordinate h₂ τ e).toAddMonoidHom 2 dd',
          AddEquiv.apply_symm_apply, hm, smul_eq_mul, two_mul]
      have hyd : ybar = latticeMap XS.q dd' := by
        apply zsmul_cancel_of_isTorus hXS.isTorus_bar (two_ne_zero : (2 : ℤ) ≠ 0)
        rw [← hqdd, hdd', map_zsmul]
      have h1 := restrictCocycle_eq_one_of_latticeMap_eq hι h₂ τ hXS e zc ybar hy' dd' hyd
      exact rigidH1_mk_eq_trivial_of_restrictCocycle_eq_one W hG t.cocycle (hiff.1 h1)
    · rw [hb2, hodd.neg_one_zpow]

/-- **The pairing term of (5.1) for `SL₂` and its quaternion form** (`SL2RigidPairingStatement`):
`b² = 1` when the class of the rigid inner twist is trivial and `b² = -1` when it is not, and the
corresponding behaviour of the values of (5.1) under `ṡ ↦ ṡ⁻¹`. -/
theorem sl2RigidPairing : SL2RigidPairingStatement := by
  intro F K _ _ _ _ _ _ inv _ W _ iotaT hι hsurj E _ _ _ h₂ τ WF _ _ _ q hq XG _ _ hXG dG jG xG
    XH _ _ _ hXH dH jH xH ℓ ζ s hSL hcard hnorm hD Δ t gH δ'
  have hterms := fun a b hab => rigidFactorTerms_sq F K inv W iotaT hι hsurj E h₂ τ WF q hq
    XG hXG dG jG xG XH hXH dH jH xH ℓ ζ s hSL hcard hnorm hD Δ t gH δ' a b hab
  exact ⟨hterms, fun v hv => isRigidFactorValue_inv_of_sq hterms hv⟩

end Langlands.Endoscopy.Rigid.SL2
