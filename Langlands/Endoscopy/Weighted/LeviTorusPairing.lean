import Langlands.Endoscopy.Weighted.CentralizerRealization
import Langlands.GroupScheme.Absolute.RegularPerturbation
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.TensorProduct.Free

/-! # The pairing of fixed characters with the space of a Levi torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily

universe u w'

variable {F : Type u} [Field F]
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}
  {Rr : RootRealization i R} {M : GroupScheme (Spec (CommRingCat.of F))} {m : M ⟶ G}
  {δ : G ⟶ G} {θ : rationalPoints M ≃* rationalPoints M}

namespace LeviTorus

variable (V : LeviTorus Rr m δ θ)

/-- Composition with `f : A → A₀` on cocharacters. -/
def cocharacterMap : cocharacterLattice V.torus →ₗ[ℤ] cocharacterLattice A₀ :=
  (AddMonoidHom.mk' (fun ν : cocharacterLattice V.torus => ν ≫ V.f)
    (fun _ _ => Preadditive.add_comp _ _ _ _ _ _)).toIntLinearMap

@[simp] theorem cocharacterMap_apply (ν : cocharacterLattice V.torus) :
    V.cocharacterMap ν = ν ≫ V.f := rfl

/-- The real cocharacter space of `A` mapped into `E` through `f` and the realization. -/
def realMap : ℝ ⊗[ℤ] cocharacterLattice V.torus →ₗ[ℝ] E :=
  Rr.space.subtype ∘ₗ Rr.equiv.toLinearMap ∘ₗ V.cocharacterMap.baseChange ℝ

theorem realMap_tmul (r : ℝ) (ν : cocharacterLattice V.torus) :
    V.realMap (r ⊗ₜ ν) = r • Rr.vector (ν ≫ V.f) := by
  have h : (r ⊗ₜ[ℤ] (ν ≫ V.f) : ℝ ⊗[ℤ] cocharacterLattice A₀) = r • (1 ⊗ₜ (ν ≫ V.f)) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  simp only [realMap, LinearMap.coe_comp, Function.comp_apply, LinearMap.baseChange_tmul,
    cocharacterMap_apply, LinearEquiv.coe_coe, Submodule.subtype_apply, h, map_smul,
    RootRealization.vector]

theorem realMap_one_tmul (ν : cocharacterLattice V.torus) :
    V.realMap (1 ⊗ₜ ν) = Rr.vector (ν ≫ V.f) := by
  rw [realMap_tmul, one_smul]

theorem range_realMap : LinearMap.range V.realMap = Rr.subtorusSpace V.f := by
  apply le_antisymm
  · rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul r ν =>
      rw [realMap_tmul]
      exact Submodule.smul_mem _ _ (Rr.vector_mem_subtorusSpace _ ν)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨ν, rfl⟩
    exact ⟨1 ⊗ₜ ν, V.realMap_one_tmul ν⟩

/-- The pairing of the restriction of a character with a cocharacter depends only on the
composite with `f`, because `m` is a monomorphism and `fM ≫ m = f ≫ i`. -/
theorem latticePairing_restrict_congr (χ : rationalCharacters M)
    {ν ν' : cocharacterLattice V.torus} (h : ν ≫ V.f = ν' ≫ V.f) :
    latticePairing V.torus (restrictCharacter V.fM χ) ν =
      latticePairing V.torus (restrictCharacter V.fM χ) ν' := by
  have hm : Mono m.hom.hom := V.centralizer.1
  have h₁ : CommGroupScheme.groupHom ν ≫ V.fM = CommGroupScheme.groupHom ν' ≫ V.fM := by
    have h₂ : (CommGroupScheme.groupHom ν ≫ V.fM ≫ m) =
        (CommGroupScheme.groupHom ν' ≫ V.fM ≫ m) := by
      rw [V.inLevi]
      exact congrArg (fun x => CommGroupScheme.groupHom x ≫ i) h
    have h₃ := congrArg (fun x => x.hom.hom) h₂
    simp only [Grp.comp_hom_hom] at h₃
    rw [← Category.assoc, ← Category.assoc (CommGroupScheme.groupHom ν').hom.hom] at h₃
    have h₄ := (cancel_mono m.hom.hom).mp h₃
    apply Grp.hom_ext
    simpa only [Grp.comp_hom_hom] using h₄
  rw [latticePairing_apply, latticePairing_apply]
  congr 1
  change Additive.ofMul (CommGroupScheme.groupHom ν ≫ V.fM ≫ Additive.toMul χ) =
    Additive.ofMul (CommGroupScheme.groupHom ν' ≫ V.fM ≫ Additive.toMul χ)
  rw [← Category.assoc, h₁, Category.assoc]

theorem cocharacterMap_injective : Function.Injective V.cocharacterMap := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ν hν
  have h0 : ν ≫ V.f = (0 : cocharacterLattice V.torus) ≫ V.f := by
    rw [Limits.zero_comp]; exact hν
  have hall : ∀ ψ : characterLattice V.torus, latticePairing V.torus ψ ν = 0 := by
    intro ψ
    obtain ⟨n, hn, χ, hχ⟩ := V.finiteIndex ψ
    have h := V.latticePairing_restrict_congr χ.val h0
    rw [map_zero, hχ, map_nsmul, LinearMap.smul_apply] at h
    exact (smul_eq_zero.mp h).resolve_left hn.ne'
  apply V.split.isPerfPair_latticePairing.bijective_right.injective
  ext ψ
  simpa using hall ψ

theorem realMap_injective : Function.Injective V.realMap := by
  have h₁ : Function.Injective (V.cocharacterMap.baseChange ℝ) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ V.cocharacterMap_injective
  intro x y h
  apply h₁
  apply Rr.equiv.injective
  exact Subtype.ext h


/-- The real cocharacter space of `A` identified with the subtorus space. -/
def realEquiv : ℝ ⊗[ℤ] cocharacterLattice V.torus ≃ₗ[ℝ] Rr.subtorusSpace V.f :=
  (LinearEquiv.ofInjective V.realMap V.realMap_injective).trans
    (LinearEquiv.ofEq _ _ V.range_realMap)

@[simp] theorem realEquiv_apply_coe (t : ℝ ⊗[ℤ] cocharacterLattice V.torus) :
    (V.realEquiv t : E) = V.realMap t := rfl

theorem realEquiv_one_tmul (ν : cocharacterLattice V.torus) :
    V.realEquiv (1 ⊗ₜ ν) = ⟨Rr.vector (ν ≫ V.f), Rr.vector_mem_subtorusSpace V.f ν⟩ :=
  Subtype.ext (V.realMap_one_tmul ν)

end LeviTorus

/-- The real-linear extension `ℝ ⊗ X_*(A) → ℝ` of the pairing with a character `ψ` of `A`. -/
def charFunctional (A : CommGroupScheme (Spec (CommRingCat.of F))) (ψ : characterLattice A) :
    ℝ ⊗[ℤ] cocharacterLattice A →ₗ[ℝ] ℝ :=
  ((Int.castAddHom ℝ).toIntLinearMap ∘ₗ latticePairing A ψ).liftBaseChange ℝ

section charFunctional

variable {A : CommGroupScheme (Spec (CommRingCat.of F))}

theorem charFunctional_tmul (ψ : characterLattice A) (r : ℝ) (ν : cocharacterLattice A) :
    charFunctional A ψ (r ⊗ₜ ν) = r * (latticePairing A ψ ν : ℝ) := by
  simp [charFunctional, LinearMap.liftBaseChange_tmul]

theorem charFunctional_add (ψ ψ' : characterLattice A) (t : ℝ ⊗[ℤ] cocharacterLattice A) :
    charFunctional A (ψ + ψ') t = charFunctional A ψ t + charFunctional A ψ' t := by
  induction t using TensorProduct.inductionOn with
  | tmul r ν =>
    simp only [charFunctional_tmul, map_add, LinearMap.add_apply, Int.cast_add, mul_add]
  | add x y hx hy => simp only [map_add, hx, hy]; ring

theorem charFunctional_zsmul (n : ℤ) (ψ : characterLattice A)
    (t : ℝ ⊗[ℤ] cocharacterLattice A) :
    charFunctional A (n • ψ) t = n * charFunctional A ψ t := by
  induction t using TensorProduct.inductionOn with
  | tmul r ν =>
    simp only [charFunctional_tmul, map_zsmul, LinearMap.smul_apply, smul_eq_mul, Int.cast_mul]
    ring
  | add x y hx hy => simp only [map_add, hx, hy]; ring

theorem charFunctional_nsmul (n : ℕ) (ψ : characterLattice A)
    (t : ℝ ⊗[ℤ] cocharacterLattice A) :
    charFunctional A (n • ψ) t = n * charFunctional A ψ t := by
  rw [← natCast_zsmul, charFunctional_zsmul, Int.cast_natCast]

/-- Dual bases for a split torus: a basis of the characters and a basis of the cocharacters
dual to it under the lattice pairing. -/
theorem exists_dualBases (hA : IsSplitTorus A.toGrp) :
    ∃ (J : Type u) (_ : Fintype J) (_ : DecidableEq J)
      (bX : Module.Basis J ℤ (characterLattice A))
      (bΛ : Module.Basis J ℤ (cocharacterLattice A)),
      (∀ j k, latticePairing A (bX j) (bΛ k) = if j = k then 1 else 0) ∧
      ∀ ψ, ψ = ∑ j, latticePairing A ψ (bΛ j) • bX j := by
  classical
  obtain ⟨hfree, hfin⟩ := TorusSurjectionIsogenySection.characterLattice_free_finite hA
  let bX := Module.Free.chooseBasis ℤ (characterLattice A)
  have hperf := hA.isPerfPair_latticePairing
  let e : cocharacterLattice A ≃ₗ[ℤ] Module.Dual ℤ (characterLattice A) :=
    LinearEquiv.ofBijective (latticePairing A).flip hperf.bijective_right
  have hd : ∀ j k, latticePairing A (bX j) ((bX.dualBasis.map e.symm) k) =
      if j = k then 1 else 0 := by
    intro j k
    have h : latticePairing A (bX j) ((bX.dualBasis.map e.symm) k) =
        e ((bX.dualBasis.map e.symm) k) (bX j) := rfl
    rw [h, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
      Module.Basis.dualBasis_apply_self]
  refine ⟨_, inferInstance, inferInstance, bX, bX.dualBasis.map e.symm, hd, fun ψ => ?_⟩
  have key : ∀ k, latticePairing A ψ ((bX.dualBasis.map e.symm) k) = bX.repr ψ k := by
    intro k
    conv_lhs => rw [← bX.sum_repr ψ]
    simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
      hd, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  simp only [key]
  exact (bX.sum_repr ψ).symm

/-- The extended pairing with the characters of a split torus separates the points of
`ℝ ⊗ X_*(A)`. -/
theorem eq_zero_of_charFunctional (hA : IsSplitTorus A.toGrp)
    (t : ℝ ⊗[ℤ] cocharacterLattice A) (ht : ∀ ψ, charFunctional A ψ t = 0) : t = 0 := by
  classical
  obtain ⟨J, _, _, bX, bΛ, hdual, -⟩ := exists_dualBases hA
  let b' := Algebra.TensorProduct.basis ℝ bΛ
  have hcoord : ∀ j, b'.coord j = charFunctional A (bX j) := by
    intro j
    refine b'.ext fun k => ?_
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Algebra.TensorProduct.basis_apply,
      charFunctional_tmul, hdual, one_mul, Finsupp.single_apply]
    by_cases hjk : j = k
    · simp [hjk]
    · simp [hjk, Ne.symm hjk]
  refine b'.ext_elem fun j => ?_
  rw [map_zero, Finsupp.zero_apply, ← Module.Basis.coord_apply, hcoord, ht]

end charFunctional

/-- The characters of `M` fixed by `θ`, as an additive subgroup. -/
def fixedCharacterSubgroup (M : GroupScheme (Spec (CommRingCat.of F)))
    (θ : rationalPoints M ≃* rationalPoints M) : AddSubgroup (rationalCharacters M) where
  carrier := {χ | ∀ x, rationalCharacterEval χ (θ x) = rationalCharacterEval χ x}
  add_mem' {χ ψ} hχ hψ x := by
    simp only [Set.mem_ofPred_eq] at hχ hψ ⊢
    rw [rationalCharacterEval_add, rationalCharacterEval_add, hχ, hψ]
  zero_mem' x := by
    have h0 : ∀ y, rationalCharacterEval (0 : rationalCharacters M) y = 1 := fun y => by
      have h := rationalCharacterEval_add (0 : rationalCharacters M) 0 y
      rw [add_zero] at h
      exact (mul_eq_left.mp h.symm)
    simp only [h0]
  neg_mem' {χ} hχ x := by
    have hn : ∀ y, rationalCharacterEval (-χ) y = (rationalCharacterEval χ y)⁻¹ := fun y => by
      have h := rationalCharacterEval_add (-χ) χ y
      have h0 : rationalCharacterEval (0 : rationalCharacters M) y = 1 := by
        have h' := rationalCharacterEval_add (0 : rationalCharacters M) 0 y
        rw [add_zero] at h'
        exact (mul_eq_left.mp h'.symm)
      rw [neg_add_cancel, h0] at h
      exact eq_inv_of_mul_eq_one_left h.symm
    simp only [Set.mem_ofPred_eq] at hχ ⊢
    rw [hn, hn, hχ]

theorem mem_fixedCharacterSubgroup {θ : rationalPoints M ≃* rationalPoints M}
    (χ : fixedCharacters M θ) : χ.val ∈ fixedCharacterSubgroup M θ := χ.property

/-- Restriction of characters along `f : A → M` as an additive map. -/
def restrictCharacterHom {A : CommGroupScheme (Spec (CommRingCat.of F))} (f : A.toGrp ⟶ M) :
    rationalCharacters M →+ characterLattice A :=
  (rationalCharacters.equivCharacterLattice A).toAddMonoidHom.comp (characterRestrict f)

@[simp] theorem restrictCharacterHom_apply {A : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : A.toGrp ⟶ M) (χ : rationalCharacters M) :
    restrictCharacterHom f χ = restrictCharacter f χ := rfl

namespace LeviTorus

variable (V : LeviTorus Rr m δ θ) [FiniteDimensional ℝ E]

/-- The pairing of a `θ`-fixed character of `M` with the subtorus space: restrict it to `A`
and pair it with real cocharacters. -/
def pair (χ : fixedCharacters M θ) : StrongDual ℝ (Rr.subtorusSpace V.f) :=
  LinearMap.toContinuousLinearMap
    (charFunctional V.torus (restrictCharacter V.fM χ.val) ∘ₗ V.realEquiv.symm.toLinearMap)

theorem pair_apply (χ : fixedCharacters M θ) (x : Rr.subtorusSpace V.f) :
    V.pair χ x = charFunctional V.torus (restrictCharacter V.fM χ.val) (V.realEquiv.symm x) :=
  rfl

theorem realizesPairing : Rr.RealizesPairing V.f V.fM V.pair := by
  intro χ ν
  rw [pair_apply, ← V.realEquiv_one_tmul, LinearEquiv.symm_apply_apply, charFunctional_tmul,
    one_mul]

theorem pair_separates (x y : Rr.subtorusSpace V.f) (h : ∀ χ, V.pair χ x = V.pair χ y) :
    x = y := by
  have h0 : V.realEquiv.symm (x - y) = 0 := by
    apply eq_zero_of_charFunctional V.split
    intro ψ
    obtain ⟨n, hn, χ, hχ⟩ := V.finiteIndex ψ
    have h1 : charFunctional V.torus (restrictCharacter V.fM χ.val)
        (V.realEquiv.symm (x - y)) = 0 := by
      rw [map_sub, map_sub]
      exact sub_eq_zero.mpr (h χ)
    rw [hχ, charFunctional_nsmul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hn.ne')
  have : x - y = 0 := by simpa using congrArg V.realEquiv h0
  exact sub_eq_zero.mp this

/-- A real-linear section of the pairing: every additive function `h` on the characters of `M`
is realized on the `θ`-fixed ones by a point of the subtorus space. -/
theorem exists_project :
    ∃ project : (rationalCharacters M →+ ℝ) →ₗ[ℝ] Rr.subtorusSpace V.f,
      ∀ (χ : fixedCharacters M θ) (h : rationalCharacters M →+ ℝ),
        V.pair χ (project h) = h χ.val := by
  classical
  obtain ⟨J, _, _, bX, bΛ, hdual, hexp⟩ := exists_dualBases V.split
  have hfi := fun j => V.finiteIndex (bX j)
  choose n hn χs hχs using hfi
  let b' := Algebra.TensorProduct.basis ℝ bΛ
  let L : (rationalCharacters M →+ ℝ) →ₗ[ℝ] ℝ ⊗[ℤ] cocharacterLattice V.torus :=
    { toFun := fun h => ∑ j, (h (χs j).val / n j) • b' j
      map_add' := fun h h' => by
        simp only [AddMonoidHom.add_apply, add_div, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c h => by
        simp only [AddMonoidHom.smul_apply, smul_eq_mul, mul_div_assoc, mul_smul,
          RingHom.id_apply, Finset.smul_sum] }
  refine ⟨V.realEquiv.toLinearMap ∘ₗ L, fun χ h => ?_⟩
  rw [pair_apply]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.symm_apply_apply]
  change charFunctional _ _ (∑ j, (h (χs j).val / n j) • b' j) = _
  simp only [map_sum, map_smul, b', Algebra.TensorProduct.basis_apply, charFunctional_tmul,
    one_mul, smul_eq_mul]
  set ψ := restrictCharacter V.fM χ.val with hψ
  set a : J → ℤ := fun j => latticePairing V.torus ψ (bΛ j) with ha
  let N : ℕ := ∏ j, n j
  let Nj : J → ℕ := fun j => ∏ k ∈ Finset.univ.erase j, n k
  have hNj : ∀ j, Nj j * n j = N := fun j =>
    Finset.prod_erase_mul _ _ (Finset.mem_univ j)
  have hN : 0 < N := Finset.prod_pos fun j _ => hn j
  let χ' : rationalCharacters M := ∑ j, (a j * Nj j) • (χs j).val
  have hχ' : χ' ∈ fixedCharacterSubgroup M θ :=
    AddSubgroup.sum_mem _ fun j _ =>
      AddSubgroup.zsmul_mem _ (mem_fixedCharacterSubgroup (χs j)) _
  have hNχ : (N : ℤ) • χ.val ∈ fixedCharacterSubgroup M θ :=
    AddSubgroup.zsmul_mem _ (mem_fixedCharacterSubgroup χ) _
  have hres : restrictCharacter V.fM χ' = restrictCharacter V.fM ((N : ℤ) • χ.val) := by
    rw [← restrictCharacterHom_apply, ← restrictCharacterHom_apply, map_sum, map_zsmul]
    simp only [map_zsmul, restrictCharacterHom_apply, hχs]
    rw [← hψ, hexp ψ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_smul, ← natCast_zsmul]
    congr 1
    rw [← hNj j]
    simp only [a]
    push_cast
    ring
  have heq : χ' = (N : ℤ) • χ.val :=
    congrArg Subtype.val (V.injective ⟨χ', hχ'⟩ ⟨_, hNχ⟩ hres)
  have hh : ∑ j, ((a j * Nj j : ℤ) : ℝ) * h (χs j).val = (N : ℝ) * h χ.val := by
    have h1 := congrArg h heq
    simp only [χ', map_sum, map_zsmul, zsmul_eq_mul] at h1
    rw [h1]
    push_cast
    ring
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  apply mul_left_cancel₀ hNr
  rw [Finset.mul_sum, ← hh]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hnj : (n j : ℝ) ≠ 0 := by exact_mod_cast (hn j).ne'
  rw [← hNj j]
  push_cast
  field_simp
  rfl

/-- The chosen real-linear section of the pairing. -/
def project : (rationalCharacters M →+ ℝ) →ₗ[ℝ] Rr.subtorusSpace V.f :=
  V.exists_project.choose

theorem pair_project (χ : fixedCharacters M θ) (h : rationalCharacters M →+ ℝ) :
    V.pair χ (V.project h) = h χ.val :=
  V.exists_project.choose_spec χ h

end LeviTorus

end Langlands.Endoscopy.Weighted
