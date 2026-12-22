import Langlands.Endoscopy.Rigid.Gerbe

/-! # Transition maps, norms and invariant maps on the finite levels of `u`

Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §3.1.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

namespace Level

theorem le_refl (i : Level F K) : i ≤ i := ⟨_root_.le_rfl, dvd_rfl⟩

theorem refinement_trans {i j k : Level F K} (hij : i ≤ j) (hjk : j ≤ k) : i ≤ k :=
  ⟨hjk.1.trans hij.1, hij.2.trans hjk.2⟩

/-- The common refinement `(EE'/F, lcm(n, n'))` of two levels. -/
def commonRefinement (i j : Level F K) : Level F K :=
  ⟨i.subgroup ⊓ j.subgroup, PNat.lcm i.order j.order⟩

theorem le_commonRefinement_left (i j : Level F K) : i ≤ i.commonRefinement j :=
  ⟨fun _ hx => hx.1, PNat.dvd_iff.mp (PNat.dvd_lcm_left i.order j.order)⟩

theorem le_commonRefinement_right (i j : Level F K) : j ≤ i.commonRefinement j :=
  ⟨fun _ hx => hx.2, PNat.dvd_iff.mp (PNat.dvd_lcm_right i.order j.order)⟩

/-- The level `(E/F, n·D)` above `(E/F, n)`. -/
def scale (j : Level F K) (D : ℕ+) : Level F K :=
  ⟨j.subgroup, j.order * D⟩

theorem le_scale (j : Level F K) (D : ℕ+) : j ≤ j.scale D :=
  ⟨_root_.le_rfl, by simp [scale]⟩

end Level

theorem quotMap_comp {i j k : Level F K} (hij : i ≤ j) (hjk : j ≤ k) (c : k.Quot) :
    quotMap hij (quotMap hjk c) = quotMap (Level.refinement_trans hij hjk) c := by
  induction c using QuotientGroup.induction_on with
  | H τ => rfl

section Transition

variable [IsGalois F K]

private theorem div_mul_div_of_dvd {a b c : ℕ} (hb : 0 < b) (hc : 0 < c) (h1 : b ∣ a)
    (h2 : c ∣ b) : a / b * (b / c) = a / c := by
  obtain ⟨x, rfl⟩ := h1
  obtain ⟨y, rfl⟩ := h2
  rw [Nat.mul_div_cancel_left _ hb, Nat.mul_div_cancel_left _ hc, mul_assoc,
    Nat.mul_div_cancel_left _ hc, mul_comm]

theorem transitionMaps_comp {i j k : Level F K} (hij : i ≤ j) (hjk : j ≤ k) (f : LevelMaps k) :
    transitionMaps hij (transitionMaps hjk f) = transitionMaps (Level.refinement_trans hij hjk) f := by
  classical
  funext a
  simp_rw [transitionMaps_apply, ← Finset.prod_pow, ← pow_mul]
  rw [div_mul_div_of_dvd j.order.pos i.order.pos hjk.2 hij.2]
  rw [← Finset.prod_fiberwise_of_maps_to (s := fibre (Level.refinement_trans hij hjk) a)
    (t := fibre hij a) (g := quotMap hjk) (fun c hc => by
      rw [mem_fibre] at hc ⊢
      rw [quotMap_comp, hc])]
  refine Finset.prod_congr rfl fun b hb => Finset.prod_congr ?_ fun _ _ => rfl
  ext c
  rw [mem_fibre] at hb
  rw [Finset.mem_filter, mem_fibre, mem_fibre, ← quotMap_comp hij hjk]
  constructor
  · intro hc
    exact ⟨by rw [hc, hb], hc⟩
  · exact fun hc => hc.2

theorem transitionU_comp {i j k : Level F K} (hij : i ≤ j) (hjk : j ≤ k) (x : LevelU k) :
    transitionU hij (transitionU hjk x) = transitionU (Level.refinement_trans hij hjk) x := by
  induction x using QuotientGroup.induction_on with
  | H f => exact congrArg QuotientGroup.mk (Subtype.ext (transitionMaps_comp hij hjk f.val))

theorem transitionU_self (i : Level F K) (x : LevelU i) :
    transitionU (Level.le_refl i) x = x := by
  classical
  induction x using QuotientGroup.induction_on with
  | H f =>
    refine congrArg QuotientGroup.mk (Subtype.ext ?_)
    funext a
    change ∏ b ∈ fibre (Level.le_refl i) a, f.val b ^ ((i.order : ℕ) / (i.order : ℕ)) = f.val a
    have hfib : fibre (Level.le_refl i) a = {a} := by
      ext b
      rw [mem_fibre, Finset.mem_singleton]
      induction b using QuotientGroup.induction_on with
      | H τ => rfl
    rw [hfib, Finset.prod_singleton, Nat.div_self i.order.pos, pow_one]

/-! ### Finiteness of the levels -/

instance (i : Level F K) : Finite (levelR i) := by
  refine Finite.of_injective
    (fun f : levelR i => fun x => (⟨f.val x, f.property x⟩ : rootsOfUnity (i.order : ℕ) K)) ?_
  intro f g hfg
  exact Subtype.ext (funext fun x => congrArg Subtype.val (congrFun hfg x))

instance (i : Level F K) : Finite (LevelU i) := inferInstance

instance (i : Level F K) : CompactSpace (LevelU i) := Finite.compactSpace

/-! ### Scaling the order -/

/-- The transition map from `(E/F, n·D)` to `(E/F, n)` is the `D`-th power. -/
theorem transitionMaps_scale (j : Level F K) (D : ℕ+) (f : LevelMaps (j.scale D)) :
    transitionMaps (j.le_scale D) f = f ^ (D : ℕ) := by
  classical
  funext a
  rw [transitionMaps_apply]
  have hfib : fibre (j.le_scale D) a = {(show (j.scale D).Quot from a)} := by
    ext b
    rw [mem_fibre, Finset.mem_singleton]
    induction b using QuotientGroup.induction_on with
    | H τ => rfl
  rw [hfib, Finset.prod_singleton]
  change f a ^ (((j.order * D : ℕ+) : ℕ) / (j.order : ℕ)) = f a ^ (D : ℕ)
  rw [PNat.mul_coe, Nat.mul_div_cancel_left _ j.order.pos]

end Transition

/-! ### Galois action on units, constant and invariant maps -/

theorem units_map_mul (σ τ : K ≃ₐ[F] K) (e : Kˣ) :
    Units.map ((σ * τ : K ≃ₐ[F] K) : K →* K) e =
      Units.map (σ : K →* K) (Units.map (τ : K →* K) e) :=
  Units.ext rfl

theorem units_map_one (e : Kˣ) : Units.map ((1 : K ≃ₐ[F] K) : K →* K) e = e :=
  Units.ext rfl

theorem units_map_inv_map (σ : K ≃ₐ[F] K) (e : Kˣ) :
    Units.map ((σ⁻¹ : K ≃ₐ[F] K) : K →* K) (Units.map (σ : K →* K) e) = e := by
  rw [← units_map_mul, inv_mul_cancel, units_map_one]

theorem units_map_map_inv (σ : K ≃ₐ[F] K) (e : Kˣ) :
    Units.map (σ : K →* K) (Units.map ((σ⁻¹ : K ≃ₐ[F] K) : K →* K) e) = e := by
  rw [← units_map_mul, mul_inv_cancel, units_map_one]

variable {i : Level F K}

theorem smul_quot_mk (σ τ : K ≃ₐ[F] K) :
    σ • (QuotientGroup.mk τ : i.Quot) = QuotientGroup.mk (σ * τ) := rfl

theorem smul_one_quot_of_mem {ν : K ≃ₐ[F] K} (hν : ν ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K))) :
    ν • (1 : i.Quot) = 1 := by
  change (QuotientGroup.mk (ν * 1) : i.Quot) = QuotientGroup.mk 1
  rw [mul_one, QuotientGroup.eq, mul_one]
  exact Subgroup.inv_mem _ hν

variable (i) in
/-- The constant maps `Kˣ → Maps(Γ_{E/F}, Kˣ)`. -/
def levelConst : Kˣ →* LevelMaps i where
  toFun c := fun _ => c
  map_one' := rfl
  map_mul' _ _ := rfl

theorem levelConst_apply (c : Kˣ) (x : i.Quot) : levelConst i c x = c := rfl

theorem smul_levelConst (σ : K ≃ₐ[F] K) (c : Kˣ) :
    σ • levelConst i c = levelConst i (Units.map (σ : K →* K) c) := rfl

theorem levelConst_mem_levelDiagonal {c : Kˣ} (hc : c ^ (i.order : ℕ) = 1) :
    levelConst i c ∈ levelDiagonal i :=
  ⟨c, hc, fun _ => rfl⟩

variable (i) in
/-- The map `τN ↦ τ(e)` on `Γ_{E/F}`, through the chosen coset representatives; it is
well defined, and `Γ`-invariant, when `e` is fixed by `N` (`levelInv_apply_mk`). -/
def levelInv (e : Kˣ) : LevelMaps i := fun x => Units.map ((x.out : K ≃ₐ[F] K) : K →* K) e

theorem levelInv_apply_mk {e : Kˣ}
    (he : ∀ ν ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)), Units.map (ν : K →* K) e = e)
    (σ : K ≃ₐ[F] K) : levelInv i e (QuotientGroup.mk σ) = Units.map (σ : K →* K) e := by
  obtain ⟨ν, hν⟩ := QuotientGroup.mk_out_eq_mul (i.subgroup : Subgroup (K ≃ₐ[F] K)) σ
  change Units.map (((QuotientGroup.mk σ : i.Quot).out : K ≃ₐ[F] K) : K →* K) e = _
  rw [hν, units_map_mul, he ν ν.2]

theorem smul_levelInv {e : Kˣ}
    (he : ∀ ν ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)), Units.map (ν : K →* K) e = e)
    (σ : K ≃ₐ[F] K) : σ • levelInv i e = levelInv i e := by
  funext x
  induction x using QuotientGroup.induction_on with
  | H τ =>
    rw [LevelMaps.smul_apply, smul_quot_mk, levelInv_apply_mk he, levelInv_apply_mk he,
      ← units_map_mul, mul_inv_cancel_left]

/-- A `Γ`-invariant map is `τN ↦ τ(f(N))`. -/
theorem apply_mk_eq_of_smul_eq {f : LevelMaps i} (hf : ∀ σ : K ≃ₐ[F] K, σ • f = f)
    (σ : K ≃ₐ[F] K) : f (QuotientGroup.mk σ) = Units.map (σ : K →* K) (f 1) := by
  conv_lhs => rw [← hf σ]
  rw [LevelMaps.smul_apply, smul_quot_mk, inv_mul_cancel]
  rfl

theorem apply_one_fixed_of_smul_eq {f : LevelMaps i} (hf : ∀ σ : K ≃ₐ[F] K, σ • f = f)
    {ν : K ≃ₐ[F] K} (hν : ν ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K))) :
    Units.map (ν : K →* K) (f 1) = f 1 := by
  rw [← apply_mk_eq_of_smul_eq hf ν]
  congr 1
  exact (QuotientGroup.eq_one_iff ν).2 hν

theorem eq_levelInv_of_smul_eq {f : LevelMaps i} (hf : ∀ σ : K ≃ₐ[F] K, σ • f = f) :
    f = levelInv i (f 1) := by
  funext x
  induction x using QuotientGroup.induction_on with
  | H τ =>
    rw [apply_mk_eq_of_smul_eq hf, levelInv_apply_mk fun ν hν => apply_one_fixed_of_smul_eq hf hν]

/-! ### The norm map -/

section Norm

variable [IsGalois F K]

variable (i) in
/-- The norm `f ↦ ∏_{τ ∈ Γ_{E/F}} f(τ)` from `Maps(Γ_{E/F}, Kˣ)` to `Kˣ`. -/
def levelNorm : LevelMaps i →* Kˣ where
  toFun f := ∏ x, f x
  map_one' := Finset.prod_const_one
  map_mul' _ _ := Finset.prod_mul_distrib

theorem levelNorm_apply (f : LevelMaps i) : levelNorm i f = ∏ x, f x := rfl

theorem levelNorm_smul (σ : K ≃ₐ[F] K) (f : LevelMaps i) :
    levelNorm i (σ • f) = Units.map (σ : K →* K) (levelNorm i f) := by
  rw [levelNorm_apply, levelNorm_apply]
  refine (Fintype.prod_equiv (MulAction.toPerm σ⁻¹) _
    (fun x => Units.map (σ : K →* K) (f x)) fun x => rfl).trans ?_
  exact (map_prod (Units.map (σ : K →* K)) (fun x => f x) Finset.univ).symm

theorem levelNorm_levelConst (c : Kˣ) : levelNorm i (levelConst i c) = c ^ Nat.card i.Quot := by
  change ∏ _x : i.Quot, c = _
  rw [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]

end Norm

end Langlands.Endoscopy.Rigid
