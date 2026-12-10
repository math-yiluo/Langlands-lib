import Langlands.Representation.RealReductive.RhoCoverWeylTranslate
import Langlands.Representation.RealReductive.CartanRootCharacterDuality
import Langlands.Representation.RealReductive.RegularFixedCartan
import Langlands.Representation.RealReductive.CartanDimension
import Langlands.Representation.Exponents.DualEigenfunctionalExistence

/-!
# Regular elements of a Cartan subgroup

Let `G` have connected real points (`IsConnectedRealPoints`), `𝔥` a θ-stable Cartan subalgebra
whose root spaces are one-dimensional, `P` a positive system of its roots and `h` an element of
the Cartan subgroup `B = R.cartanSubgroup 𝔥` with `ξ_α(h) ≠ 1` for every `α ∈ P`. Then `h` is
regular (`isRegular_of_cartanRootCharacter_ne_one`); in particular every point of the regular set
of the ρ-cover lies over a regular element (`isRegular_of_mem_rhoCoverRegularSet`). Regularity is
the nonvanishing of the Weyl discriminant, the coefficient `d_ℓ(h)` of `t^ℓ`, `ℓ = rank 𝔤_ℂ`, in
`det(t − (Ad h − 1))` (Wallach 1988, §2.4.4, printed p. 63). The criterion is deduced here from
that definition.

The proof shows that the generalized `1`-eigenspace of `Ad(h)` on `𝔤` is `𝔥`. On `𝔤_ℂ`, the
operators `ad(1 ⊗ Y)`, `Y ∈ 𝔥`, commute with each other (`𝔥` is abelian) and with `Ad(h)`, so
they preserve the generalized `1`-eigenspace `N` of the complexified `Ad(h)` and decompose it into
simultaneous generalized eigenspaces. A nonzero summand for a nonzero weight `χ` would contain a
common kernel vector of the commuting nilpotent operators `Ad(h) − 1` and `ad(1 ⊗ Y) − χ(Y)`: a
nonzero vector of the root space of the root `χ` fixed by `Ad(h)`. As root spaces are
one-dimensional, `ξ_χ(h) = 1`, and then `ξ_{±χ}(h) = 1` for the member `±χ` of `P`, which is
excluded. So `N` has only the zero generalized weight: every `ad(1 ⊗ Y)` is nilpotent on `N`. For
`X` in the real generalized `1`-eigenspace of `Ad(h)`, the vector `1 ⊗ X` lies in `N`, and
`ad(1 ⊗ Y)^k (1 ⊗ X) = 1 ⊗ ad(Y)^k X`; since `X ↦ 1 ⊗ X` is injective, every `ad(Y)` is
nilpotent on `X`. Hence the real generalized `1`-eigenspace lies in the generalized zero weight
space of `𝔥` in `𝔤`, which is `𝔥` itself, and it contains `𝔥`, which `h ∈ B` centralizes. Its
dimension is the trailing degree of the characteristic polynomial of `Ad(h) − 1`, so this degree
is `dim 𝔥 = rank 𝔤` and the Weyl discriminant `d_ℓ(h)` is the nonzero trailing coefficient.
-/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace RealReductiveGroup

variable {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-! ### Operators on the complexified Lie algebra -/

/-- Powers of a restriction to an invariant submodule are computed in the ambient module. -/
theorem coe_pow_restrict_apply {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    {f : Module.End K M} {p : Submodule K M} (hf : ∀ x ∈ p, f x ∈ p) (k : ℕ) (x : p) :
    (((f.restrict hf) ^ k) x : M) = (f ^ k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.coe_restrict_apply, ih, pow_succ',
      Module.End.mul_apply]

/-- For `h ∈ B` and `Y ∈ 𝔥`, the complexified `Ad(h)` commutes with `ad(1 ⊗ Y)`. -/
theorem commute_complexAdjoint_ad_tmul (h : R.cartanSubgroup 𝔥) (Y : 𝔥) :
    Commute (R.complexAdjoint ((h : R.zeroGroup) : G)).toLinearEquiv.toLinearMap
      (LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra))) := by
  rw [commute_iff_eq]
  refine LinearMap.ext fun X => ?_
  simp only [Module.End.mul_apply, LieAlgebra.ad_apply, LinearEquiv.coe_toLinearMap,
    LieEquiv.coe_toLinearEquiv]
  rw [LieEquiv.map_lie, complexAdjoint_tmul_of_mem_cartanSubgroup h Y]

/-- For an abelian `𝔥`, the operators `ad(1 ⊗ Y)`, `Y ∈ 𝔥`, on `𝔤_ℂ` commute. -/
theorem commute_ad_tmul (hab : IsLieAbelian 𝔥) (Y Y' : 𝔥) :
    Commute (LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)))
      (LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (Y' : R.lieAlgebra))) := by
  have h0 : ⁅(1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra), (1 : ℂ) ⊗ₜ[ℝ] (Y' : R.lieAlgebra)⁆ = 0 := by
    rw [LieAlgebra.ExtendScalars.bracket_tmul, ← LieSubalgebra.coe_bracket, trivial_lie_zero,
      ZeroMemClass.coe_zero, TensorProduct.tmul_zero]
  rw [commute_iff_eq]
  refine LinearMap.ext fun X => ?_
  simp only [Module.End.mul_apply, LieAlgebra.ad_apply]
  rw [leibniz_lie, h0, zero_lie, zero_add]

/-- `ad(1 ⊗ Y)^k (1 ⊗ X) = 1 ⊗ ad(Y)^k X`. -/
theorem ad_tmul_pow_apply_tmul (Y X : R.lieAlgebra) (k : ℕ) :
    (LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] Y) ^ k) ((1 : ℂ) ⊗ₜ[ℝ] X) =
      (1 : ℂ) ⊗ₜ[ℝ] ((LieAlgebra.ad ℝ R.lieAlgebra Y ^ k) X) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply,
      LieAlgebra.ad_apply, LieAlgebra.ad_apply, LieAlgebra.ExtendScalars.bracket_tmul, one_mul]

/-- The map `X ↦ 1 ⊗ X` from `𝔤` to `𝔤_ℂ` is injective. -/
theorem eq_zero_of_one_tmul_eq_zero {X : R.lieAlgebra} (hX : (1 : ℂ) ⊗ₜ[ℝ] X = 0) : X = 0 := by
  let φ : R.complexLieAlgebra →ₗ[ℝ] R.lieAlgebra :=
    (TensorProduct.lid ℝ R.lieAlgebra).toLinearMap ∘ₗ TensorProduct.map Complex.reLm LinearMap.id
  have hφ : φ ((1 : ℂ) ⊗ₜ[ℝ] X) = X := by
    simp [φ]
  rw [← hφ, hX, map_zero]

/-- If `X ∈ 𝔤` lies in the generalized `1`-eigenspace of `Ad(g)`, then `1 ⊗ X` lies in the
generalized `1`-eigenspace of the complexified `Ad(g)`. -/
theorem one_tmul_mem_maxGenEigenspace_complexAdjoint (g : G) {X : R.lieAlgebra}
    (hX : X ∈ Module.End.maxGenEigenspace (R.adjoint g).toLinearMap 1) :
    (1 : ℂ) ⊗ₜ[ℝ] X ∈
      Module.End.maxGenEigenspace (R.complexAdjoint g).toLinearEquiv.toLinearMap 1 := by
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hX
  refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k, ?_⟩
  have hstep (Z : R.lieAlgebra) :
      ((R.complexAdjoint g).toLinearEquiv.toLinearMap - (1 : ℂ) • 1) ((1 : ℂ) ⊗ₜ[ℝ] Z) =
        (1 : ℂ) ⊗ₜ[ℝ] (((R.adjoint g).toLinearMap - (1 : ℝ) • 1) Z) := by
    simp [TensorProduct.tmul_sub]
  have hpow (j : ℕ) (Z : R.lieAlgebra) :
      (((R.complexAdjoint g).toLinearEquiv.toLinearMap - (1 : ℂ) • 1) ^ j) ((1 : ℂ) ⊗ₜ[ℝ] Z) =
        (1 : ℂ) ⊗ₜ[ℝ] ((((R.adjoint g).toLinearMap - (1 : ℝ) • 1) ^ j) Z) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, hstep, pow_succ', Module.End.mul_apply]
  rw [hpow, hk, TensorProduct.tmul_zero]

/-! ### Fixed vectors in root spaces -/

/-- If the root space of `α` is one-dimensional and `Ad(h)` fixes a nonzero vector of it, then
`ξ_α(h) = 1`. -/
theorem cartanRootCharacter_eq_one_of_fixed {α : 𝔥 →ₗ[ℝ] ℂ}
    (hd : Module.finrank ℂ (R.cartanRootSpace 𝔥 α) = 1) (h : R.cartanSubgroup 𝔥)
    {X : R.complexLieAlgebra} (hX : X ∈ R.cartanRootSpace 𝔥 α) (hX0 : X ≠ 0)
    (hfix : R.complexAdjoint ((h : R.zeroGroup) : G) X = X) :
    ((R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ) = 1 := by
  have hX0' : (⟨X, hX⟩ : R.cartanRootSpace 𝔥 α) ≠ 0 := fun h0 => hX0 (congrArg Subtype.val h0)
  have hid : R.cartanRootAction 𝔥 α h = LinearMap.id := by
    refine LinearMap.ext fun Z => ?_
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ hX0').mp hd Z
    rw [map_smul, LinearMap.id_apply]
    congr 1
    exact Subtype.ext hfix
  rw [cartanRootCharacter, MonoidHom.coe_toHomUnits, MonoidHom.comp_apply, hid, LinearMap.det_id]

/-- If the root spaces are one-dimensional, `𝔥` is `†`-stable and `ξ_α(h) ≠ 1` for every `α` in
a positive system `P`, then `Ad(h)` fixes no nonzero vector of any root space. -/
theorem complexAdjoint_ne_self_of_mem_cartanRootSpace (h𝔥 : ∀ Y ∈ 𝔥, R.daggerLie Y ∈ 𝔥)
    {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    (hdim : ∀ α, R.IsCartanRoot 𝔥 α → Module.finrank ℂ (R.cartanRootSpace 𝔥 α) = 1)
    (h : R.cartanSubgroup 𝔥) (hreg : ∀ α ∈ P, ((R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ) ≠ 1)
    {α : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot 𝔥 α) {X : R.complexLieAlgebra}
    (hX : X ∈ R.cartanRootSpace 𝔥 α) (hX0 : X ≠ 0) :
    R.complexAdjoint ((h : R.zeroGroup) : G) X ≠ X := by
  intro hfix
  have h1 := cartanRootCharacter_eq_one_of_fixed (hdim α hα) h hX hX0 hfix
  rcases (hP.1 α).mp hα with hαP | hαP
  · exact hreg α hαP h1
  · refine hreg (-α) hαP ?_
    rw [cartanRootCharacter_neg h𝔥, Units.val_inv_eq_inv_val, h1, inv_one]

/-! ### The generalized `1`-eigenspace of `Ad(h)` -/

/-- If `Ad(h)` fixes no nonzero vector of any root space, then on the generalized
`1`-eigenspace of the complexified `Ad(h)` every `ad(1 ⊗ Y)`, `Y ∈ 𝔥`, is nilpotent. -/
theorem exists_pow_ad_tmul_eq_zero_of_mem_maxGenEigenspace (hab : IsLieAbelian 𝔥)
    (h : R.cartanSubgroup 𝔥)
    (hroot : ∀ α : 𝔥 →ₗ[ℝ] ℂ, R.IsCartanRoot 𝔥 α → ∀ X ∈ R.cartanRootSpace 𝔥 α, X ≠ 0 →
      R.complexAdjoint ((h : R.zeroGroup) : G) X ≠ X)
    {X : R.complexLieAlgebra}
    (hX : X ∈ Module.End.maxGenEigenspace
      (R.complexAdjoint ((h : R.zeroGroup) : G)).toLinearEquiv.toLinearMap 1)
    (Y : 𝔥) :
    ∃ k : ℕ,
      (LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)) ^ k) X = 0 := by
  classical
  set T : Module.End ℂ R.complexLieAlgebra :=
    (R.complexAdjoint ((h : R.zeroGroup) : G)).toLinearEquiv.toLinearMap with hT
  set ad1 : 𝔥 → Module.End ℂ R.complexLieAlgebra :=
    fun Y => LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)) with had1
  have hTad (Y : 𝔥) : Commute T (ad1 Y) := commute_complexAdjoint_ad_tmul h Y
  have hadad (Y Y' : 𝔥) : Commute (ad1 Y) (ad1 Y') := commute_ad_tmul hab Y Y'
  set N := T.maxGenEigenspace 1 with hNdef
  have hN (Y : 𝔥) : Set.MapsTo (ad1 Y) N N :=
    Module.End.mapsTo_maxGenEigenspace_of_comm (hTad Y) 1
  let F : 𝔥 → Module.End ℂ N := fun Y => (ad1 Y).restrict (hN Y)
  have hFF (Y Y' : 𝔥) : Commute (F Y) (F Y') := LinearMap.restrict_commute (hadad Y Y') _ _
  have htop : ⨆ χ : 𝔥 → ℂ, ⨅ Y, (F Y).maxGenEigenspace (χ Y) = ⊤ :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute F
      (fun Y Y' _ => hFF Y Y') (fun Y => Module.End.iSup_maxGenEigenspace_eq_top (F Y))
  have hbot (χ : 𝔥 → ℂ) (hχ : χ ≠ 0) : ⨅ Y, (F Y).maxGenEigenspace (χ Y) = ⊥ := by
    by_contra hne
    set W := ⨅ Y, (F Y).maxGenEigenspace (χ Y) with hW
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hne
    have hTN : Set.MapsTo (T - algebraMap ℂ (Module.End ℂ R.complexLieAlgebra) 1) N N :=
      Module.End.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes T 1) 1
    let S : Module.End ℂ N := (T - algebraMap ℂ (Module.End ℂ R.complexLieAlgebra) 1).restrict hTN
    have hS : IsNilpotent S := Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap T 1
    have hSF (Y : 𝔥) : Commute S (F Y) :=
      LinearMap.restrict_commute
        ((hTad Y).sub_left (Algebra.commute_algebraMap_left _ _)) _ _
    have hFc (Y Y' : 𝔥) : Commute (F Y') (F Y - algebraMap ℂ (Module.End ℂ N) (χ Y)) :=
      Commute.sub_right (R := Module.End ℂ N) (hFF Y' Y)
        (Algebra.commute_algebraMap_right (χ Y) (F Y'))
    have hWS : Set.MapsTo S W W := by
      intro w hw
      simp only [hW, SetLike.mem_coe, Submodule.mem_iInf] at hw ⊢
      exact fun Y => Module.End.mapsTo_maxGenEigenspace_of_comm (hSF Y).symm (χ Y) (hw Y)
    have hWF (Y : 𝔥) : Set.MapsTo (F Y - algebraMap ℂ (Module.End ℂ N) (χ Y)) W W := by
      intro w hw
      simp only [hW, SetLike.mem_coe, Submodule.mem_iInf] at hw ⊢
      exact fun Y' => Module.End.mapsTo_maxGenEigenspace_of_comm (hFc Y Y') (χ Y') (hw Y')
    let fam : Option 𝔥 → Module.End ℂ W := fun i =>
      Option.elim i (S.restrict hWS)
        (fun Y => (F Y - algebraMap ℂ (Module.End ℂ N) (χ Y)).restrict (hWF Y))
    have hcomm : ∀ i j, Commute (fam i) (fam j) := by
      have hSc (Y : 𝔥) : Commute S (F Y - algebraMap ℂ (Module.End ℂ N) (χ Y)) :=
        Commute.sub_right (R := Module.End ℂ N) (hSF Y)
          (Algebra.commute_algebraMap_right (χ Y) S)
      have hcc (Y Y' : 𝔥) : Commute (F Y - algebraMap ℂ (Module.End ℂ N) (χ Y))
          (F Y' - algebraMap ℂ (Module.End ℂ N) (χ Y')) :=
        Commute.sub_left (R := Module.End ℂ N) (hFc Y' Y)
          (Algebra.commute_algebraMap_left (χ Y) (F Y' - algebraMap ℂ (Module.End ℂ N) (χ Y')))
      rintro (_ | Y) (_ | Y')
      · exact Commute.refl _
      · exact LinearMap.restrict_commute (hSc Y') hWS (hWF Y')
      · exact LinearMap.restrict_commute (hSc Y).symm (hWF Y) hWS
      · exact LinearMap.restrict_commute (hcc Y Y') (hWF Y) (hWF Y')
    have hnil : ∀ i, IsNilpotent (fam i) := by
      rintro (_ | Y)
      · exact Module.End.isNilpotent.restrict hWS hS
      · exact Module.End.isNilpotent_restrict_of_le (hp := hWF Y) (iInf_le _ Y)
          (Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (F Y) (χ Y))
    obtain ⟨w, hw0, hw⟩ := DualEigenfunctional.exists_ne_zero_forall_apply_eq_zero (K := ℂ) (M := W)
      (ι := Option 𝔥) fam hcomm hnil
    set v : R.complexLieAlgebra := ((w : N) : R.complexLieAlgebra) with hv
    have hv0 : v ≠ 0 := fun h0 => hw0 (Subtype.ext (Subtype.ext h0))
    have hTv : T v = v := by
      have := congrArg (fun x : W => ((x : N) : R.complexLieAlgebra)) (hw none)
      simp only [fam, Option.elim, S, LinearMap.restrict_apply, LinearMap.sub_apply,
        map_one, Module.End.one_apply, ZeroMemClass.coe_zero] at this
      exact sub_eq_zero.mp this
    have hadv (Y : 𝔥) : ⁅(1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra), v⁆ = χ Y • v := by
      have := congrArg (fun x : W => ((x : N) : R.complexLieAlgebra)) (hw (some Y))
      simp only [fam, Option.elim, F, ZeroMemClass.coe_zero] at this
      exact sub_eq_zero.mp this
    let α : 𝔥 →ₗ[ℝ] ℂ :=
      { toFun := χ
        map_add' := fun Y Y' => by
          apply smul_left_injective ℂ hv0
          simp only
          rw [add_smul, ← hadv, ← hadv, ← hadv,
            show ((Y + Y' : 𝔥) : R.lieAlgebra) = (Y : R.lieAlgebra) + Y' from rfl,
            TensorProduct.tmul_add, add_lie]
        map_smul' := fun c Y => by
          apply smul_left_injective ℂ hv0
          simp only [RingHom.id_apply, Complex.real_smul]
          rw [mul_smul, ← hadv, ← hadv,
            show ((c • Y : 𝔥) : R.lieAlgebra) = c • (Y : R.lieAlgebra) from rfl,
            TensorProduct.tmul_smul, ← algebraMap_smul ℂ c ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)),
            smul_lie]
          rfl }
    have hvα : v ∈ R.cartanRootSpace 𝔥 α := (mem_cartanRootSpace R 𝔥).mpr hadv
    have hα : R.IsCartanRoot 𝔥 α := by
      refine ⟨fun h0 => hχ (funext fun Y => ?_), fun hb => hv0 ?_⟩
      · exact LinearMap.congr_fun h0 Y
      · rw [hb] at hvα
        exact (Submodule.mem_bot ℂ).mp hvα
    exact hroot α hα v hvα hv0 hTv
  have hle : (⊤ : Submodule ℂ N) ≤ ⨅ Y, (F Y).maxGenEigenspace 0 := by
    rw [← htop]
    refine iSup_le fun χ => ?_
    by_cases hχ : χ = 0
    · subst hχ
      exact le_rfl
    · rw [hbot χ hχ]
      exact bot_le
  have hmem := hle (Submodule.mem_top (x := (⟨X, hX⟩ : N)))
  rw [Submodule.mem_iInf] at hmem
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp (hmem Y)
  refine ⟨k, ?_⟩
  have hF0 : F Y - (0 : ℂ) • (1 : Module.End ℂ N) = F Y := by
    rw [zero_smul]
    exact sub_zero (F Y)
  rw [hF0] at hk
  have hk' : (((F Y) ^ k) ⟨X, hX⟩ : R.complexLieAlgebra) = 0 := by
    rw [hk]
    rfl
  exact (coe_pow_restrict_apply (hN Y) k ⟨X, hX⟩).symm.trans hk'

/-- If `𝔥` is a Cartan subalgebra and `Ad(h)` fixes no nonzero vector of any root space, the
generalized `1`-eigenspace of `Ad(h)` on `𝔤` is `𝔥`. -/
theorem maxGenEigenspace_adjoint_eq_of_forall_ne (hh : R.IsCartanSubalgebra 𝔥)
    (h : R.cartanSubgroup 𝔥)
    (hroot : ∀ α : 𝔥 →ₗ[ℝ] ℂ, R.IsCartanRoot 𝔥 α → ∀ X ∈ R.cartanRootSpace 𝔥 α, X ≠ 0 →
      R.complexAdjoint ((h : R.zeroGroup) : G) X ≠ X) :
    Module.End.maxGenEigenspace (R.adjoint ((h : R.zeroGroup) : G)).toLinearMap 1 =
      𝔥.toSubmodule := by
  have : 𝔥.IsCartanSubalgebra := hh
  have hab : IsLieAbelian 𝔥 := R.isLieAbelian_of_isCartanSubalgebra hh
  apply le_antisymm
  · intro X hX
    have hX' := one_tmul_mem_maxGenEigenspace_complexAdjoint _ hX
    have hw : X ∈ LieModule.genWeightSpace R.lieAlgebra (0 : 𝔥 → ℝ) := by
      rw [LieModule.mem_genWeightSpace]
      intro Y
      obtain ⟨k, hk⟩ := exists_pow_ad_tmul_eq_zero_of_mem_maxGenEigenspace hab h hroot hX' Y
      rw [ad_tmul_pow_apply_tmul] at hk
      refine ⟨k, ?_⟩
      rw [Pi.zero_apply, zero_smul, sub_zero]
      have hE : LieModule.toEnd ℝ 𝔥 R.lieAlgebra Y =
          LieAlgebra.ad ℝ R.lieAlgebra (Y : R.lieAlgebra) := by
        ext Z
        simp [LieModule.toEnd_apply_apply, LieAlgebra.ad_apply, LieSubalgebra.coe_bracket_of_module]
      rw [hE]
      exact eq_zero_of_one_tmul_eq_zero hk
    have h0 : LieModule.genWeightSpace R.lieAlgebra (0 : 𝔥 → ℝ) = 𝔥.toLieSubmodule :=
      LieAlgebra.rootSpace_zero_eq ℝ R.lieAlgebra 𝔥
    rw [h0] at hw
    exact hw
  · intro Y hY
    refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, ?_⟩
    simp [R.mem_cartanSubgroup.mp h.2 Y hY]

/-! ### Regularity -/

/-- **Elements of a Cartan subgroup off the root hyperplanes are regular.** For a θ-stable Cartan
subalgebra `𝔥` with one-dimensional root spaces, a positive system `P`, and `h ∈ B` with
`ξ_α(h) ≠ 1` for every `α ∈ P`, `h` is regular. -/
theorem isRegular_of_cartanRootCharacter_ne_one (hconn : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    (hdim : ∀ α, R.IsCartanRoot 𝔥 α → Module.finrank ℂ (R.cartanRootSpace 𝔥 α) = 1)
    (h : R.cartanSubgroup 𝔥) (hreg : ∀ α ∈ P, ((R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ) ≠ 1) :
    R.IsRegular ((h : R.zeroGroup) : G) := by
  have hroot : ∀ α : 𝔥 →ₗ[ℝ] ℂ, R.IsCartanRoot 𝔥 α → ∀ X ∈ R.cartanRootSpace 𝔥 α, X ≠ 0 →
      R.complexAdjoint ((h : R.zeroGroup) : G) X ≠ X := fun α hα X hX hX0 =>
    complexAdjoint_ne_self_of_mem_cartanRootSpace (R.daggerLie_mem_of_isThetaStableCartan h𝔥)
      hP hdim h hreg hα hX hX0
  have heq := maxGenEigenspace_adjoint_eq_of_forall_ne h𝔥.1 h hroot
  have hdiff : Module.End.maxGenEigenspace (R.adjointDifference ((h : R.zeroGroup) : G)) 0 =
      Module.End.maxGenEigenspace (R.adjoint ((h : R.zeroGroup) : G)).toLinearMap 1 := by
    ext X
    simp only [Module.End.mem_maxGenEigenspace, adjointDifference, zero_smul, sub_zero, one_smul]
  have htd : (R.adjointDifference ((h : R.zeroGroup) : G)).charpoly.natTrailingDegree =
      LieAlgebra.rank ℝ R.lieAlgebra := by
    rw [← LinearMap.finrank_maxGenEigenspace_zero_eq, hdiff, heq, ← R.finrank_cartan_eq_rank h𝔥.1]
    rfl
  unfold IsRegular
  rw [R.weylDiscriminant_eq_coeff_charpoly_adjointDifference_rank hconn, ← htd]
  exact mt Polynomial.trailingCoeff_eq_zero.mp (LinearMap.charpoly_monic _).ne_zero

/-- **The regular set of the ρ-cover lies over regular elements.** For a θ-stable Cartan
subalgebra `𝔥` with one-dimensional root spaces and a positive system `P`, every point
`x = (h, z)` of `R.rhoCoverRegularSet 𝔥 P` has `h` regular. -/
theorem isRegular_of_mem_rhoCoverRegularSet (hconn : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    (hdim : ∀ α, R.IsCartanRoot 𝔥 α → Module.finrank ℂ (R.cartanRootSpace 𝔥 α) = 1)
    {x : R.rhoCover 𝔥 P} (hx : x ∈ R.rhoCoverRegularSet 𝔥 P) :
    R.IsRegular ((((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.cartanSubgroup 𝔥) : R.zeroGroup) : G) :=
  isRegular_of_cartanRootCharacter_ne_one hconn h𝔥 hP hdim _ hx

end RealReductiveGroup

end Langlands.RealReductive
