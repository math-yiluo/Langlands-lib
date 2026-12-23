import Langlands.Endoscopy.Rigid.TorusLevelEvaluation
import Langlands.Endoscopy.Rigid.LevelDeltaExt
import Langlands.Endoscopy.Rigid.ClassMap.Characters
import Langlands.Geometry.Building.Kottwitz.TorusCocharacterTower
import Langlands.Geometry.Building.Kottwitz.SplitValuation
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.GroupScheme.Rational.SimpleRootFiberCoroot
import Langlands.GroupScheme.Torus.SplitSubtorusRetract
import Langlands.GroupScheme.Absolute.RegularPerturbation

/-! # Equivariant homomorphisms from the finite levels `u_{E/F,n}` to a torus

For a torus `S` over `F` and a separable closure `K` of `F` (characteristic `0`):

* `exists_eq_zsmul_of_cocharacterEval_eq_one`: a cocharacter `λ ∈ Y = X_*(S)` that is trivial
  on `μ_n(K)` lies in `n Y`;
* `exists_cocharacterEval_eq_of_pow_eq_one`: every `n`-torsion point of `S(K)` is `λ(ζ)` for a
  fixed primitive `n`-th root of unity `ζ`;
* `exists_cocharacter_of_levelU`: a Galois-equivariant homomorphism `ψ : u_{E/F,n}(K) → S(K)`
  is `δ_e(x) ↦ λ(x)` on the identity coordinate for some `λ ∈ Y`, and `N_{E/F} λ ∈ n Y`.

These are the torus analogues of the description of the equivariant characters of
`u_{E/F,n}` in Kaletha, *Rigid inner forms of real and p-adic groups*, proof of Theorem 3.1
(`exists_eq_levelCharacter`), and enter the proof of Theorem 4.8 there. -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section RootsOfUnity

/-- A separably closed field of characteristic `0` has a primitive `n`-th root of unity. -/
theorem exists_isPrimitiveRoot_units_pnat [IsSepClosed K] [CharZero K] (n : ℕ+) :
    ∃ ζ : Kˣ, IsPrimitiveRoot ζ (n : ℕ) := by
  have : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  have : NeZero ((n : ℕ) : K) := ⟨by exact_mod_cast n.ne_zero⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (n : ℕ)
  exact ⟨(hζ₀.isUnit n.ne_zero).unit, IsPrimitiveRoot.coe_units_iff.mp hζ₀⟩

/-- Every `n`-th root of unity is a power of a primitive one. -/
theorem exists_pow_eq_of_isPrimitiveRoot {n : ℕ+} {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ (n : ℕ))
    {y : Kˣ} (hy : y ^ (n : ℕ) = 1) : ∃ k : ℕ, ζ ^ k = y := by
  have : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  have hζ₀ : IsPrimitiveRoot (ζ : K) (n : ℕ) := IsPrimitiveRoot.coe_units_iff.mpr hζ
  have hy' : (y : K) ^ (n : ℕ) = 1 := by rw [← Units.val_pow_eq_pow_val, hy, Units.val_one]
  obtain ⟨k, -, hk⟩ := hζ₀.eq_pow_of_pow_eq_one hy'
  exact ⟨k, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hk)⟩

end RootsOfUnity

section Torsion

variable {S : CommGroupScheme (Spec (CommRingCat.of F))}

variable (F K S) in
/-- The identification of the rational points of `S_K` with `S(K)`. -/
abbrev basePointsEquiv :
    rationalPoints (baseChanged F K S).toGrp ≃* affinePoints S.toGrp (CommAlgCat.of F K) :=
  GaloisPointComparison.baseChangeCoeffEquiv F K S.toGrp

/-- `λ(x) ∈ S(K)` is the image of the rational point `λ(x)` of `S_K`. -/
theorem cocharacterEval_eq_basePointsEquiv (lam : Ylat F K S) (x : Kˣ) :
    cocharacterEval lam x = basePointsEquiv F K S
      (CocharacterUniformizer.cocharacterPoints K (baseChanged F K S) lam x) := rfl

/-- A character `χ` of `S_K` takes the value `x ^ ⟨χ, λ⟩` at `λ(x)`. -/
theorem rationalCharacterEval_cocharacterEval (χ : characterLattice (baseChanged F K S))
    (lam : Ylat F K S) (x : Kˣ) :
    rationalCharacterEval ((rationalCharacters.equivCharacterLattice _).symm χ)
      ((basePointsEquiv F K S).symm (cocharacterEval lam x)) =
      x ^ latticePairing _ χ lam := by
  rw [cocharacterEval_eq_basePointsEquiv, MulEquiv.symm_apply_apply,
    CocharacterUniformizer.rationalCharacterEval_cocharacterPoints]

/-- **Kernel of evaluation on `μ_n`.** A cocharacter `λ` of a torus with `λ(x) = 1` for all
`x ∈ μ_n(K)` lies in `n X_*(S)`. -/
theorem exists_eq_zsmul_of_cocharacterEval_eq_one [CharZero F] [IsSepClosure F K]
    (hS : IsTorus S.toGrp) (n : ℕ+) (lam : Ylat F K S)
    (h : ∀ x : Kˣ, x ^ (n : ℕ) = 1 → cocharacterEval lam x = 1) :
    ∃ m : Ylat F K S, lam = (n : ℤ) • m := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have hK : IsSplitTorus (baseChanged F K S).toGrp :=
    AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure S hS
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_units_pnat (K := K) n
  have hdvd : ∀ χ : characterLattice (baseChanged F K S),
      (n : ℤ) ∣ latticePairing _ χ lam := by
    intro χ
    have h1 := rationalCharacterEval_cocharacterEval χ lam ζ
    rw [h ζ hζ.pow_eq_one, map_one, map_one] at h1
    exact (hζ.zpow_eq_one_iff_dvd _).mp h1.symm
  let f : Module.Dual ℤ (characterLattice (baseChanged F K S)) :=
    { toFun := fun χ => latticePairing _ χ lam / (n : ℤ)
      map_add' := fun a b => by
        simp only [map_add, LinearMap.add_apply]
        exact Int.add_ediv_of_dvd_left (hdvd a)
      map_smul' := fun c a => by
        simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul, eq_intCast, Int.cast_id]
        exact Int.mul_ediv_assoc c (hdvd a) }
  refine ⟨(Geometry.Building.Kottwitz.cocharacterDualEquiv _ hK).symm f, ?_⟩
  apply (Geometry.Building.Kottwitz.cocharacterDualEquiv _ hK).injective
  rw [LinearEquiv.map_smul, LinearEquiv.apply_symm_apply]
  ext χ
  rw [Geometry.Building.Kottwitz.cocharacterDualEquiv_apply, LinearMap.smul_apply, smul_eq_mul]
  exact (Int.mul_ediv_cancel' (hdvd χ)).symm

/-- **Torsion points of a torus.** Over a separable closure, every `n`-torsion point of `S(K)`
is `λ(ζ)` for a cocharacter `λ`, where `ζ` is a fixed primitive `n`-th root of unity. -/
theorem exists_cocharacterEval_eq_of_pow_eq_one [IsSepClosure F K] (hS : IsTorus S.toGrp)
    {n : ℕ+} {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ (n : ℕ))
    (t : affinePoints S.toGrp (CommAlgCat.of F K)) (ht : t ^ (n : ℕ) = 1) :
    ∃ lam : Ylat F K S, cocharacterEval lam ζ = t := by
  classical
  have hK : IsSplitTorus (baseChanged F K S).toGrp :=
    AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure S hS
  obtain ⟨hfree, hfin⟩ := hK.free_finite_cocharacterLattice
  let e := Module.Free.chooseBasis ℤ (Ylat F K S)
  let eX : characterLattice (baseChanged F K S) ≃ₗ[ℤ] Module.Dual ℤ (Ylat F K S) :=
    LinearEquiv.ofBijective (latticePairing _) hK.isPerfPair_latticePairing.bijective_left
  let bX := e.dualBasis.map eX.symm
  have hbX : ∀ j y, latticePairing _ (bX j) y = e.repr y j := by
    intro j y
    have h1 : eX (bX j) = e.dualBasis j := by
      simp only [bX, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
    have h2 := LinearMap.congr_fun h1 y
    rw [Module.Basis.dualBasis_apply] at h2
    exact h2
  let c := basePointsEquiv F K S
  let ev : characterLattice (baseChanged F K S) → affinePoints S.toGrp (CommAlgCat.of F K) →
      Kˣ := fun χ p => rationalCharacterEval ((rationalCharacters.equivCharacterLattice _).symm χ)
        (c.symm p)
  have hev_add : ∀ p a b, ev (a + b) p = ev a p * ev b p := by
    intro p a b
    simp only [ev, map_add, rationalCharacterEval_add]
  have hev : ∀ χ, ev χ t ^ (n : ℕ) = 1 := by
    intro χ
    simp only [ev]
    rw [← map_pow, ← map_pow, ht, map_one, map_one]
  choose k hk using fun j => exists_pow_eq_of_isPrimitiveRoot hζ (hev (bX j))
  let lam : Ylat F K S := e.equivFun.symm (fun j => (k j : ℤ))
  refine ⟨lam, ?_⟩
  apply c.symm.injective
  apply IsSplitTorus.rationalPoint_ext hK
  intro χ
  let f : characterLattice (baseChanged F K S) →+ Additive Kˣ :=
    AddMonoidHom.mk' (fun χ => Additive.ofMul (ev χ (cocharacterEval lam ζ)))
      (fun a b => by rw [hev_add]; rfl)
  let g : characterLattice (baseChanged F K S) →+ Additive Kˣ :=
    AddMonoidHom.mk' (fun χ => Additive.ofMul (ev χ t)) (fun a b => by rw [hev_add]; rfl)
  have hfg : f.toIntLinearMap = g.toIntLinearMap := by
    refine bX.ext fun j => ?_
    change Additive.ofMul (ev (bX j) (cocharacterEval lam ζ)) = Additive.ofMul (ev (bX j) t)
    congr 1
    simp only [ev]
    rw [rationalCharacterEval_cocharacterEval, hbX]
    change _ = ev (bX j) t
    rw [← hk j]
    simp only [lam, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply, zpow_natCast]
  exact Additive.ofMul.injective (LinearMap.congr_fun hfg χ)

end Torsion

section LevelHoms

variable [IsGalois F K] {S : CommGroupScheme (Spec (CommRingCat.of F))}

omit [IsGalois F K] in
/-- Every element of `u_{E/F,n}(K)` is killed by `n`. -/
theorem levelU_pow_order (i : Level F K) (x : LevelU i) : x ^ (i.order : ℕ) = 1 := by
  induction x using QuotientGroup.induction_on with
  | H f =>
    rw [← QuotientGroup.mk_pow]
    have : f ^ (i.order : ℕ) = 1 := Subtype.ext (funext fun τ => f.property τ)
    rw [this, QuotientGroup.mk_one]

omit [IsGalois F K] in
/-- `δ_e(x)` is the class of the point of `R_{E/F}[n](K)` supported at the identity coset. -/
theorem levelDelta_eq_mk (i : Level F K) (x : Kˣ) (hx : x ^ (i.order : ℕ) = 1) :
    levelDelta i x hx = QuotientGroup.mk (levelRDelta i 1 x hx) := rfl

omit [IsGalois F K] in
/-- `δ_e(x^k) = δ_e(x)^k`. -/
theorem levelDelta_pow (i : Level F K) (x : Kˣ) (hx : x ^ (i.order : ℕ) = 1) (k : ℕ)
    (hxk : (x ^ k) ^ (i.order : ℕ) = 1) : levelDelta i (x ^ k) hxk = levelDelta i x hx ^ k := by
  rw [levelDelta_eq_mk, levelDelta_eq_mk, levelRDelta_pow i 1 x hx k hxk, QuotientGroup.mk_pow]

/-- **Equivariant homomorphisms out of `u_{E/F,n}`.** Let `S` be a torus over `F`, `K` a
separable closure of `F` of characteristic `0`, and `ψ : u_{E/F,n}(K) → S(K)` a homomorphism
whose pullback to `u(K)` is Galois equivariant. Then there are `λ, ν ∈ X_*(S)` with
`ψ(δ_e(x)) = λ(x)` for all `x ∈ μ_n(K)` and `∑_{τ ∈ Γ_{E/F}} τ λ = n ν`. -/
theorem exists_cocharacter_of_levelU [CharZero F] [IsSepClosure F K] (hS : IsTorus S.toGrp)
    (i : Level F K) (ψ : LevelU i →* affinePoints S.toGrp (CommAlgCat.of F K))
    (hψ : ∀ (σ : K ≃ₐ[F] K) (u : U F K), ψ (levelProj i (σ • u)) = σ • ψ (levelProj i u)) :
    ∃ lam nu : Ylat F K S,
      (∀ (x : Kˣ) (hx : x ^ (i.order : ℕ) = 1), ψ (levelDelta i x hx) = cocharacterEval lam x) ∧
      ∑ τ : i.Quot, LocalDuality.torusAction F K S (Quotient.out τ) lam = (i.order : ℤ) • nu := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed F
  set n : ℕ := (i.order : ℕ) with hn
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_units_pnat (K := K) i.order
  have hζn : ζ ^ n = 1 := hζ.pow_eq_one
  obtain ⟨lam, hlam⟩ := exists_cocharacterEval_eq_of_pow_eq_one hS hζ
    (ψ (levelDelta i ζ hζn)) (by rw [← map_pow, levelU_pow_order, map_one])
  have hδ : ∀ (x : Kˣ) (hx : x ^ n = 1), ψ (levelDelta i x hx) = cocharacterEval lam x := by
    intro x hx
    obtain ⟨k, rfl⟩ := exists_pow_eq_of_isPrimitiveRoot hζ hx
    rw [levelDelta_pow i ζ hζn k hx, map_pow, ← hlam, cocharacterEval_pow]
  have hfac : ∀ (x : Kˣ) (hx : x ^ n = 1) (τ : i.Quot),
      cocharacterEval (LocalDuality.torusAction F K S (Quotient.out τ) lam) x =
        ψ (QuotientGroup.mk (levelRDelta i τ x hx)) := by
    intro x hx τ
    set σ : K ≃ₐ[F] K := Quotient.out τ with hσ
    set y : Kˣ := Units.map ((σ⁻¹ : K ≃ₐ[F] K) : K →* K) x with hydef
    have hy : y ^ n = 1 := by rw [hydef, ← map_pow, hx, map_one]
    have hστ : σ • (1 : i.Quot) = τ := by
      rw [← QuotientGroup.mk_one, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, hσ]
      exact Quotient.out_eq' τ
    have hd : levelRDelta i τ x hx = levelRAction i σ (levelRDelta i 1 y hy) := by
      rw [levelRAction_levelRDelta i σ 1 y hy (by rw [hydef, units_map_inv_apply]; exact hx)]
      congr 1
      · exact hστ.symm
      · exact (units_map_inv_apply σ x).symm
    obtain ⟨u, hu⟩ := levelDelta_lift i y hy
    rw [hd, ← levelUAction_mk, ← levelDelta_eq_mk i y hy, ← hu]
    change _ = ψ (levelProj i (σ • u))
    rw [hψ, hu, hδ, smul_cocharacterEval, hydef, units_map_inv_apply]
  have hsum : ∀ x : Kˣ, x ^ n = 1 →
      cocharacterEval (∑ τ : i.Quot, LocalDuality.torusAction F K S (Quotient.out τ) lam) x =
        1 := by
    intro x hx
    rw [cocharacterEval_sum, Finset.prod_congr rfl fun τ _ => hfac x hx τ, ← map_prod]
    let cst : levelR i := ⟨(fun _ => x : i.Quot → Kˣ), fun _ => hx⟩
    have hc : (QuotientGroup.mk cst : LevelU i) = 1 := by
      rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      exact ⟨x, hx, fun _ => rfl⟩
    have hp : ∏ τ : i.Quot, levelRDelta i τ x hx = cst := prod_levelRDelta i cst
    have hm : ∏ τ : i.Quot, (QuotientGroup.mk (levelRDelta i τ x hx) : LevelU i) =
        QuotientGroup.mk cst := by
      rw [← hp, ← QuotientGroup.mk'_apply, map_prod]
      rfl
    rw [hm, hc, map_one]
  obtain ⟨nu, hnu⟩ := exists_eq_zsmul_of_cocharacterEval_eq_one hS i.order _ hsum
  exact ⟨lam, nu, hδ, hnu⟩

end LevelHoms

end Langlands.Endoscopy.Rigid
