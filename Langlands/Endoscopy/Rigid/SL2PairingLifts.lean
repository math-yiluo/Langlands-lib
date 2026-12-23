import Langlands.Endoscopy.Rigid.SL2PairingLattice

/-! # Restriction to `u` of rigid classes of the norm-one torus -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj
open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

section Lifts

variable {F K : Type u} [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
  [IsGalois F K] {E : Type u} [Field E] [Algebra F E] [FiniteDimensional F E]

open Classical in
/-- On the cocharacter lattice of `S̄`, for `S ≅ E¹` and `ȳ ∈ X_*(S̄)` with a nonzero multiple in
`q_* X_*(S)`, the element `σ` acts trivially if it fixes `τ(E)` and by `-1` otherwise. -/
theorem normOne_torusAction_bar (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K)
    {X : TorusObject F} (hX : X.IsValid K) (e : X.S.toGrp ≅ WeilGm.normOne (CommRingCat.of F) E)
    {n : ℤ} (hn : n ≠ 0) {ybar : Ylat F K X.Sbar}
    (hmem : n • ybar ∈ LinearMap.range (latticeMap (K := K) X.q)) (σ : K ≃ₐ[F] K) :
    LocalDuality.torusAction F K X.Sbar σ ybar =
      if σ ∈ ((quadraticSubgroup h₂ τ : OpenNormalSubgroup (K ≃ₐ[F] K)) :
        Subgroup (K ≃ₐ[F] K)) then ybar else -ybar := by
  have h := torusAction_eq_of_zsmul_mem_range hX.isTorus_bar
    (fun σ => if σ.symm.toAlgHom.comp τ = τ then 1 else -1)
    (fun σ y => by
      rw [normOne_torusAction h₂ τ e σ y]
      split <;> simp) hn hmem σ
  rw [h, mem_quadraticSubgroup]
  split <;> simp

/-- **Restriction to `u` at the quadratic level.** For an object `[Z → S]` of `𝒯` with `S ≅ E¹`, a
rigid cocycle `z` and a representative `ȳ ∈ X_*(S̄)` of `ι⁻¹[z]`, there are `n ≥ 1`,
`ψ : u_{E/F,n} → S(K)` and `λ ∈ X_*(S)` with `res_u z = ψ ∘ (u → u_{E/F,n})`, `q_* λ = n ȳ` and
`ψ(δ_e(x)) = λ(x)` for `x ∈ μ_n`: the `lifts` property of Kaletha's isomorphism `ι` at the level
`(E/F, n)`. -/
theorem exists_restrictCocycle_quadratic
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    {W : UExtension F K} {iotaT : TorusFamily W} (hι : IsKalethaTorusFamily inv W iotaT)
    (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K) {X : TorusObject F} (hX : X.IsValid K)
    (e : X.S.toGrp ≅ WeilGm.normOne (CommRingCat.of F) E)
    (zc : RigidCocycle W (affinePoints X.S.toGrp (CommAlgCat.of F K)) (pointSubgroup K X.z))
    (ybar : Ylat F K X.Sbar)
    (hy : YbarPlus.mk X.q ybar = ((iotaT X hX).symm (RigidH1.mk W zc)).val) :
    ∃ (n : ℕ+) (ψ : LevelU (⟨quadraticSubgroup h₂ τ, n⟩ : Level F K) →*
        affinePoints X.S.toGrp (CommAlgCat.of F K)) (lam : Ylat F K X.S),
      restrictCocycle W zc = ψ.comp (levelProj _) ∧ latticeMap X.q lam = ((n : ℕ) : ℤ) • ybar ∧
      ∀ (x : Kˣ) (hx : x ^ (n : ℕ) = 1), ψ (levelDelta _ x hx) = cocharacterEval lam x := by
  obtain ⟨n, hn⟩ := exists_pnat_smul_mem_range hy
  have hn0 : ((n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
  have hact := normOne_torusAction_bar h₂ τ hX e hn0 hn
  let i : Level F K := ⟨quadraticSubgroup h₂ τ, n⟩
  have hfix : ∀ σ : K ≃ₐ[F] K, σ ∈ ((i.subgroup : OpenNormalSubgroup (K ≃ₐ[F] K)) :
      Subgroup (K ≃ₐ[F] K)) → LocalDuality.torusAction F K X.Sbar σ ybar = ybar := by
    intro σ hσ
    rw [hact σ]
    split_ifs with h
    · rfl
    · exact absurd hσ h
  have hsum := sum_quot_torusAction_eq_zero i (quadraticSubgroup_index h₂ τ) hact
  have hc := hι.lifts X hX ((iotaT X hX).symm (RigidH1.mk W zc)) ybar i hy hfix hsum hn zc
    (Equiv.apply_symm_apply _ _).symm
  obtain ⟨-, -, ψ, lam, h1, h2, h3⟩ := hc
  exact ⟨n, ψ, lam, h1, h2, h3⟩

/-- **Trivial restriction to `u` means integral.** In the setting of
`exists_restrictCocycle_quadratic`, if the restriction of `z` to `u` is trivial, then
`ȳ ∈ q_* X_*(S)`. -/
theorem exists_latticeMap_eq_of_restrictCocycle_eq_one
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    {W : UExtension F K} {iotaT : TorusFamily W} (hι : IsKalethaTorusFamily inv W iotaT)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K) {X : TorusObject F} (hX : X.IsValid K)
    (e : X.S.toGrp ≅ WeilGm.normOne (CommRingCat.of F) E)
    (zc : RigidCocycle W (affinePoints X.S.toGrp (CommAlgCat.of F K)) (pointSubgroup K X.z))
    (ybar : Ylat F K X.Sbar)
    (hy : YbarPlus.mk X.q ybar = ((iotaT X hX).symm (RigidH1.mk W zc)).val)
    (h1 : restrictCocycle W zc = 1) :
    ∃ d : Ylat F K X.S, ybar = latticeMap X.q d := by
  obtain ⟨n, ψ, lam, hψ, hlam, hδ⟩ := exists_restrictCocycle_quadratic hι h₂ τ hX e zc ybar hy
  have hψ1 : ψ = 1 := by
    refine MonoidHom.ext fun w => ?_
    obtain ⟨x, rfl⟩ := hsurj _ w
    rw [← MonoidHom.comp_apply, ← hψ, h1, MonoidHom.one_apply, MonoidHom.one_apply]
  obtain ⟨d, rfl⟩ := exists_zsmul_eq_of_cocharacterEval_eq_one hX.isTorus n.pos
    (fun x hx => by rw [← hδ x hx, hψ1, MonoidHom.one_apply])
  refine ⟨d, zsmul_cancel_of_isTorus hX.isTorus_bar (n := ((n : ℕ) : ℤ))
    (by exact_mod_cast n.ne_zero) ?_⟩
  rw [← hlam, map_zsmul]

omit [CharZero F] [IsSepClosure F K] [IsGalois F K] in
/-- At a level of order `1`, `u_{E/F,1}(K)` is trivial. -/
theorem levelU_eq_one_of_order_eq_one {i : Level F K} (hi : i.order = 1) (w : LevelU i) :
    w = 1 := by
  induction w using QuotientGroup.induction_on with
  | H f =>
    have hf : f = 1 := Subtype.ext (show (f.1 : i.Quot → Kˣ) = (1 : LevelMaps i) from
      funext fun x => by
        have := f.2 x
        rw [hi, PNat.one_coe, pow_one] at this
        exact this)
    rw [hf]
    rfl

/-- **Integral classes have trivial restriction to `u`.** In the setting of
`exists_restrictCocycle_quadratic`, if `ȳ ∈ q_* X_*(S)`, then the restriction of `z` to `u` is
trivial: the `lifts` property at the level `(E/F, 1)`, where `u_{E/F,1}` is trivial. -/
theorem restrictCocycle_eq_one_of_latticeMap_eq
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    {W : UExtension F K} {iotaT : TorusFamily W} (hι : IsKalethaTorusFamily inv W iotaT)
    (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K) {X : TorusObject F} (hX : X.IsValid K)
    (e : X.S.toGrp ≅ WeilGm.normOne (CommRingCat.of F) E)
    (zc : RigidCocycle W (affinePoints X.S.toGrp (CommAlgCat.of F K)) (pointSubgroup K X.z))
    (ybar : Ylat F K X.Sbar)
    (hy : YbarPlus.mk X.q ybar = ((iotaT X hX).symm (RigidH1.mk W zc)).val)
    (d : Ylat F K X.S) (hd : ybar = latticeMap X.q d) :
    restrictCocycle W zc = 1 := by
  have hact := normOne_torusAction_bar h₂ τ hX e (n := 1) one_ne_zero
    (show (1 : ℤ) • ybar ∈ LinearMap.range (latticeMap (K := K) X.q) from
      ⟨d, by rw [one_smul, hd]⟩)
  let i : Level F K := ⟨quadraticSubgroup h₂ τ, 1⟩
  have hfix : ∀ σ : K ≃ₐ[F] K, σ ∈ ((i.subgroup : OpenNormalSubgroup (K ≃ₐ[F] K)) :
      Subgroup (K ≃ₐ[F] K)) → LocalDuality.torusAction F K X.Sbar σ ybar = ybar := by
    intro σ hσ
    rw [hact σ]
    split_ifs with h
    · rfl
    · exact absurd hσ h
  have hsum := sum_quot_torusAction_eq_zero i (quadraticSubgroup_index h₂ τ) hact
  have hn1 : ((i.order : ℕ) : ℤ) • ybar ∈ LinearMap.range (latticeMap (K := K) X.q) :=
    ⟨d, by simp [i, hd]⟩
  have hc := hι.lifts X hX ((iotaT X hX).symm (RigidH1.mk W zc)) ybar i hy hfix hsum hn1 zc
    (Equiv.apply_symm_apply _ _).symm
  obtain ⟨-, -, ψ, lam, h1, -, -⟩ := hc
  rw [h1]
  refine MonoidHom.ext fun x => ?_
  rw [MonoidHom.comp_apply, levelU_eq_one_of_order_eq_one (i := i) rfl (levelProj i x), map_one,
    MonoidHom.one_apply]

end Lifts

end Langlands.Endoscopy.Rigid
