import Langlands.Stabilization.Elliptic.SL2.Dual
import Langlands.Endoscopy.LocalDuality.QuadraticKappa

/-! # The Kottwitz group of the quadratic norm-one torus in simply connected rank one -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.EllipticSL2
open Endoscopy.LocalDuality Multiplicative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ### An isomorphic preimage torus -/

section Isomorphic

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G)
  [IsIso a.scToTorus]

/-- When `T₁ → T` is an isomorphism, the cocharacter map over the algebraic closure is an
additive equivalence. -/
def isoCorootEquiv : a.scLattice (AlgebraicClosure F) ≃+ a.lattice (AlgebraicClosure F) :=
  cocharacterLattice.congr
    ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).mapIso
      (asIso a.scToTorus))

theorem isoCorootEquiv_apply (ν : a.scLattice (AlgebraicClosure F)) :
    isoCorootEquiv a ν = a.corootMap (AlgebraicClosure F) ν := rfl

theorem corootMap_surjective_of_isIso :
    Function.Surjective (a.corootMap (AlgebraicClosure F)) := fun ν =>
  ⟨(isoCorootEquiv a).symm ν,
    (isoCorootEquiv_apply a _).symm.trans ((isoCorootEquiv a).apply_symm_apply ν)⟩

/-- The character module of the dual centre vanishes, so its fixed points are trivial. -/
theorem subsingleton_fixedDual_centre_of_isIso :
    Subsingleton (fixedDual (centreAction a)) := by
  have : Subsingleton (a.atChoice (AlgebraicClosure F)) :=
    Submodule.Quotient.subsingleton_iff.mpr
      (LinearMap.range_eq_top.mpr (corootMap_surjective_of_isIso a))
  refine ⟨fun z z' => Subtype.ext (MonoidHom.ext fun x => ?_)⟩
  have hx : x = 1 := congrArg ofAdd (Subsingleton.elim x.toAdd 0)
  rw [hx, map_one, map_one]

theorem fixedToSc_injective_of_isIso : Function.Injective (fixedToSc a) := by
  intro z z' h
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  obtain ⟨ν, hν⟩ := corootMap_surjective_of_isIso a x.toAdd
  have hz := DFunLike.congr_fun (congrArg Subtype.val h) (ofAdd ν)
  change z.val (ofAdd x.toAdd) = z'.val (ofAdd x.toAdd)
  rw [← hν]
  exact hz

/-- A fixed character of `X_*(T₁)` extended to `X_*(T)` along the inverse cocharacter map. -/
def fixedOfSc (s : fixedDual (scAction a)) : fixedDual (torusAction a) :=
  ⟨s.val.comp (isoCorootEquiv a).symm.toAddMonoidHom.toMultiplicative, fun σ x => by
    change s.val (ofAdd ((isoCorootEquiv a).symm (torusAction a σ x))) =
      s.val (ofAdd ((isoCorootEquiv a).symm x))
    obtain ⟨ν, rfl⟩ := (isoCorootEquiv a).surjective x
    rw [AddEquiv.symm_apply_apply, isoCorootEquiv_apply, a.corootMap_galois,
      ← isoCorootEquiv_apply, AddEquiv.symm_apply_apply]
    exact s.property σ ν⟩

theorem fixedToSc_fixedOfSc (s : fixedDual (scAction a)) : fixedToSc a (fixedOfSc a s) = s :=
  Subtype.ext (MonoidHom.ext fun x => by
    change s.val (ofAdd ((isoCorootEquiv a).symm
      (a.corootMap (AlgebraicClosure F) x.toAdd))) = s.val x
    rw [← isoCorootEquiv_apply, AddEquiv.symm_apply_apply]
    rfl)

variable [NumberField F]

/-- Every fixed point of the dual of `T₁` is the restriction of a global fixed point. -/
theorem kottwitzGroup_eq_top_of_isIso : kottwitzGroup a = ⊤ := by
  refine eq_top_iff.mpr fun s _ => ?_
  rw [← fixedToSc_fixedOfSc a s]
  exact (torusToKottwitz a (fixedOfSc a s)).property

theorem torusToKottwitz_bijective_of_isIso : Function.Bijective (torusToKottwitz a) :=
  ⟨fun _ _ h => fixedToSc_injective_of_isIso a (congrArg Subtype.val h),
    fun κ => ⟨fixedOfSc a κ.val, Subtype.ext (fixedToSc_fixedOfSc a κ.val)⟩⟩

end Isomorphic

/-! ### The quadratic norm-one torus -/

section NormOne

variable {F : Type} [Field F] [NumberField F] (d : F) [Fact (¬ IsSquare d)]
  {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G)
  (e : a.torus ≅ WeilGm.normOneCommGroupScheme (CommRingCat.of F) (Extension d))
  [IsIso a.scToTorus]

local notation "Ω" => AlgebraicClosure F
local notation "N" => WeilGm.normOneCommGroupScheme (CommRingCat.of F) (Extension d)
local notation "bc" => CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))

omit [NumberField F] [Fact (¬ IsSquare d)] in
theorem finrank_extension : Module.finrank F (Extension d) = 2 :=
  QuadraticAlgebra.finrank_eq_two d 0

private theorem extension_splits (x : Extension d) :
    ((minpoly F x).map (algebraMap F Ω)).Splits :=
  WeilGm.separable_minpoly_splits F (Extension d) Ω x

theorem card_extension_embeddings : Fintype.card (Extension d →ₐ[F] Ω) = 2 :=
  (WeilGm.separableEmbedding_card F (Extension d) Ω (extension_splits d)).trans
    (finrank_extension d)

theorem nonempty_extension_embeddings : Nonempty (Extension d →ₐ[F] Ω) :=
  Fintype.card_pos_iff.mp (by rw [card_extension_embeddings d]; decide)

/-- The two embedding coordinates of a cocharacter of the norm-one torus are opposite. -/
theorem quadraticCoordinate_of_ne {i j : Extension d →ₐ[F] Ω} (h : j ≠ i)
    (x : cocharacterLattice ((bc).obj N)) :
    quadraticCoordinate F (Extension d) Ω (finrank_extension d) j x =
      -quadraticCoordinate F (Extension d) Ω (finrank_extension d) i x := by
  classical
  have hp : ({j, i} : Finset (Extension d →ₐ[F] Ω)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [h, card_extension_embeddings d])
  let b := WeilGm.normOneSeparableEmbeddingCocharacterEquiv F (Extension d) Ω
    (extension_splits d) x
  have hz : (∑ k, b.val k) = 0 := b.property
  rw [← hp, Finset.sum_pair h] at hz
  rw [quadraticCoordinate_apply, quadraticCoordinate_apply]
  exact eq_neg_of_add_eq_zero_left hz

/-- Some element of the absolute Galois group moves a given embedding of the quadratic
field. -/
theorem exists_galois_moves (i : Extension d →ₐ[F] Ω) :
    ∃ σ : Ω ≃ₐ[F] Ω, σ.toAlgHom.comp i ≠ i := by
  have : Nontrivial (Extension d →ₐ[F] Ω) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [card_extension_embeddings d]; decide)
  obtain ⟨υ, hυ⟩ := exists_ne i
  let : Algebra (Extension d) Ω := i.toRingHom.toAlgebra
  have : IsScalarTower F (Extension d) Ω :=
    IsScalarTower.of_algebraMap_eq' i.comp_algebraMap.symm
  let s := AlgEquiv.ofBijective (υ.liftNormal Ω) (AlgHom.normal_bijective F Ω Ω _)
  have hs : s.toAlgHom.comp i = υ := AlgHom.ext fun x => υ.liftNormal_commutes Ω x
  exact ⟨s, hs ▸ hυ⟩

omit [NumberField F] [Fact (¬ IsSquare d)] in
theorem symm_comp_eq_of_comp_eq {i : Extension d →ₐ[F] Ω} {σ : Ω ≃ₐ[F] Ω}
    (h : σ.toAlgHom.comp i = i) : σ.symm.toAlgHom.comp i = i :=
  AlgHom.ext fun x =>
    (congrArg σ.symm (DFunLike.congr_fun h x)).symm.trans (σ.symm_apply_apply (i x))

omit [NumberField F] [Fact (¬ IsSquare d)] in
theorem symm_comp_ne_of_comp_ne {i : Extension d →ₐ[F] Ω} {σ : Ω ≃ₐ[F] Ω}
    (h : σ.toAlgHom.comp i ≠ i) : σ.symm.toAlgHom.comp i ≠ i := fun h' =>
  h (by simpa only [AlgEquiv.symm_symm] using symm_comp_eq_of_comp_eq d (σ := σ.symm) h')

/-- Transport of cocharacters of `T₁` to the norm-one torus along the actual isomorphisms. -/
def toNormOne : a.scLattice Ω ≃+ cocharacterLattice ((bc).obj N) :=
  (isoCorootEquiv a).trans (cocharacterLattice.congr ((bc).mapIso e))

omit [NumberField F] [Fact (¬ IsSquare d)] in
theorem toNormOne_galois (σ : Ω ≃ₐ[F] Ω) (x : a.scLattice Ω) :
    toNormOne d a e (scAction a σ x) =
      cocharacterLattice.galoisRepresentation F Ω N σ (toNormOne d a e x) := by
  change a.corootMap Ω (scAction a σ x) ≫ (bc).map e.hom =
    cocharacterLattice.galoisRepresentation F Ω N σ (a.corootMap Ω x ≫ (bc).map e.hom)
  rw [← a.corootMap_galois, cocharacterLattice.galoisRepresentation_postcompose]

/-- The coordinate on `X_*(T₁)` attached to an embedding of the quadratic field. -/
def normOneCoordinate (i : Extension d →ₐ[F] Ω) : a.scLattice Ω ≃+ ℤ :=
  (toNormOne d a e).trans (quadraticCoordinate F (Extension d) Ω (finrank_extension d) i)

theorem normOneCoordinate_galois (i : Extension d →ₐ[F] Ω) (σ : Ω ≃ₐ[F] Ω)
    (x : a.scLattice Ω) :
    normOneCoordinate d a e i (scAction a σ x) =
      quadraticCoordinate F (Extension d) Ω (finrank_extension d) (σ.symm.toAlgHom.comp i)
        (toNormOne d a e x) := by
  change quadraticCoordinate F (Extension d) Ω (finrank_extension d) i
    (toNormOne d a e (scAction a σ x)) = _
  rw [toNormOne_galois]
  exact quadraticCoordinate_action F (Extension d) Ω (finrank_extension d) i σ _

theorem normOneCoordinate_fixed (i : Extension d →ₐ[F] Ω) (σ : Ω ≃ₐ[F] Ω)
    (h : σ.toAlgHom.comp i = i) (x : a.scLattice Ω) :
    normOneCoordinate d a e i (scAction a σ x) = normOneCoordinate d a e i x := by
  rw [normOneCoordinate_galois, symm_comp_eq_of_comp_eq d h]
  rfl

theorem normOneCoordinate_moved (i : Extension d →ₐ[F] Ω) (σ : Ω ≃ₐ[F] Ω)
    (h : σ.toAlgHom.comp i ≠ i) (x : a.scLattice Ω) :
    normOneCoordinate d a e i (scAction a σ x) = -normOneCoordinate d a e i x := by
  rw [normOneCoordinate_galois, quadraticCoordinate_of_ne d (symm_comp_ne_of_comp_ne d h)]
  rfl

include e in
theorem scAction_moved (i : Extension d →ₐ[F] Ω) (σ : Ω ≃ₐ[F] Ω)
    (h : σ.toAlgHom.comp i ≠ i) (x : a.scLattice Ω) : scAction a σ x = -x :=
  (normOneCoordinate d a e i).injective
    (by rw [normOneCoordinate_moved d a e i σ h, AddEquiv.map_neg])

include e in
theorem isEllipticTorus_normOne : IsEllipticTorus a := by
  intro f hf
  obtain ⟨i⟩ := nonempty_extension_embeddings d
  obtain ⟨σ, hσ⟩ := exists_galois_moves d i
  apply LinearMap.ext
  intro x
  have h1 := hf σ x
  rw [scAction_moved d a e i σ hσ, map_neg] at h1
  change f x = 0
  omega

/-- The signs as complex units. -/
def unitsSign : ℤˣ →* ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom

theorem unitsSign_injective : Function.Injective unitsSign := fun _ _ h =>
  Units.ext (Int.cast_injective (congrArg Units.val h))

theorem unitsSign_inv (u : ℤˣ) : (unitsSign u)⁻¹ = unitsSign u := by
  rw [← map_inv, Int.units_inv_eq_self]

/-- The character `x ↦ u ^ w(x)` attached to a sign `u`. -/
def signCharacter (i : Extension d →ₐ[F] Ω) (u : ℤˣ) :
    Multiplicative (a.scLattice Ω) →* ℂˣ :=
  (zpowersHom ℂˣ (unitsSign u)).comp (normOneCoordinate d a e i).toAddMonoidHom.toMultiplicative

theorem signCharacter_apply (i : Extension d →ₐ[F] Ω) (u : ℤˣ) (x : a.scLattice Ω) :
    signCharacter d a e i u (ofAdd x) = unitsSign u ^ normOneCoordinate d a e i x := rfl

theorem signCharacter_mem (i : Extension d →ₐ[F] Ω) (u : ℤˣ) :
    signCharacter d a e i u ∈ fixedDual (scAction a) := by
  intro σ x
  rw [signCharacter_apply, signCharacter_apply]
  by_cases h : σ.toAlgHom.comp i = i
  · rw [normOneCoordinate_fixed d a e i σ h]
  · rw [normOneCoordinate_moved d a e i σ h, zpow_neg, ← inv_zpow, unitsSign_inv]

/-- The sign characters as a homomorphism into the Kottwitz group. -/
def signToKottwitz (i : Extension d →ₐ[F] Ω) : ℤˣ →* kottwitzGroup a where
  toFun u := ⟨⟨signCharacter d a e i u, signCharacter_mem d a e i u⟩, by
    rw [kottwitzGroup_eq_top_of_isIso a]
    trivial⟩
  map_one' := Subtype.ext (Subtype.ext (MonoidHom.ext fun x => by
    change unitsSign 1 ^ normOneCoordinate d a e i x.toAdd = 1
    rw [map_one, one_zpow]))
  map_mul' u v := Subtype.ext (Subtype.ext (MonoidHom.ext fun x => by
    change unitsSign (u * v) ^ normOneCoordinate d a e i x.toAdd =
      unitsSign u ^ normOneCoordinate d a e i x.toAdd *
        unitsSign v ^ normOneCoordinate d a e i x.toAdd
    rw [map_mul, mul_zpow]))

theorem signToKottwitz_apply (i : Extension d →ₐ[F] Ω) (u : ℤˣ) (x : a.scLattice Ω) :
    (signToKottwitz d a e i u).val.val (ofAdd x) =
      unitsSign u ^ normOneCoordinate d a e i x := rfl

/-- A character is determined by its value at the generator of coordinate one. -/
theorem eq_generator_zpow (i : Extension d →ₐ[F] Ω) (κ : Multiplicative (a.scLattice Ω) →* ℂˣ)
    (x : a.scLattice Ω) :
    κ (ofAdd x) =
      κ (ofAdd ((normOneCoordinate d a e i).symm 1)) ^ normOneCoordinate d a e i x := by
  rw [← map_zpow, ← ofAdd_zsmul]
  have hx : normOneCoordinate d a e i x • (normOneCoordinate d a e i).symm 1 = x := by
    have h := map_zsmul (normOneCoordinate d a e i).symm.toAddMonoidHom
      (normOneCoordinate d a e i x) (1 : ℤ)
    rw [smul_eq_mul, mul_one] at h
    exact h.symm.trans ((normOneCoordinate d a e i).symm_apply_apply x)
  rw [hx]

/-- The value of a fixed character at the generator is a sign. -/
theorem exists_unitsSign_eq (i : Extension d →ₐ[F] Ω) (κ : fixedDual (scAction a)) :
    ∃ u : ℤˣ, unitsSign u = κ.val (ofAdd ((normOneCoordinate d a e i).symm 1)) := by
  obtain ⟨σ, hσ⟩ := exists_galois_moves d i
  have hi := κ.property σ ((normOneCoordinate d a e i).symm 1)
  rw [scAction_moved d a e i σ hσ, ofAdd_neg, map_inv] at hi
  have hsq : κ.val (ofAdd ((normOneCoordinate d a e i).symm 1)) *
      κ.val (ofAdd ((normOneCoordinate d a e i).symm 1)) = 1 :=
    mul_eq_one_iff_eq_inv.mpr hi.symm
  have hc : (κ.val (ofAdd ((normOneCoordinate d a e i).symm 1)) : ℂ) *
      κ.val (ofAdd ((normOneCoordinate d a e i).symm 1)) = 1 := by
    rw [← Units.val_mul, hsq, Units.val_one]
  rcases mul_self_eq_one_iff.mp hc with h | h
  · exact ⟨1, Units.ext (by rw [h]; simp [unitsSign])⟩
  · exact ⟨-1, Units.ext (by rw [h]; simp [unitsSign])⟩

theorem signToKottwitz_bijective (i : Extension d →ₐ[F] Ω) :
    Function.Bijective (signToKottwitz d a e i) := by
  constructor
  · intro u v h
    apply unitsSign_injective
    have hu := congrArg (fun κ : kottwitzGroup a =>
      κ.val.val (ofAdd ((normOneCoordinate d a e i).symm 1))) h
    simpa only [signToKottwitz_apply, AddEquiv.apply_symm_apply, zpow_one] using hu
  · intro κ
    obtain ⟨u, hu⟩ := exists_unitsSign_eq d a e i κ.val
    refine ⟨u, Subtype.ext (Subtype.ext (MonoidHom.ext fun x => ?_))⟩
    change (signToKottwitz d a e i u).val.val (ofAdd x.toAdd) = κ.val.val (ofAdd x.toAdd)
    rw [signToKottwitz_apply, hu, ← eq_generator_zpow]

/-- The Kottwitz group identified with the two signs. -/
def kottwitzSign (i : Extension d →ₐ[F] Ω) : kottwitzGroup a ≃* ℤˣ :=
  (MulEquiv.ofBijective (signToKottwitz d a e i) (signToKottwitz_bijective d a e i)).symm

theorem kottwitzSign_signToKottwitz (i : Extension d →ₐ[F] Ω) (u : ℤˣ) :
    kottwitzSign d a e i (signToKottwitz d a e i u) = u :=
  (MulEquiv.ofBijective (signToKottwitz d a e i)
    (signToKottwitz_bijective d a e i)).symm_apply_apply u

theorem kottwitzSign_eval (i : Extension d →ₐ[F] Ω) (κ : kottwitzGroup a) (x : a.scLattice Ω) :
    ((κ.val.val (ofAdd x) : ℂˣ) : ℂ) =
      (((kottwitzSign d a e i κ : ℤˣ) : ℤ) : ℂ) ^ normOneCoordinate d a e i x := by
  obtain ⟨u, rfl⟩ := (signToKottwitz_bijective d a e i).2 κ
  rw [kottwitzSign_signToKottwitz, signToKottwitz_apply, Units.val_zpow_eq_zpow_val]
  rfl

theorem kottwitzSign_parity (i : Extension d →ₐ[F] Ω) (κ : kottwitzGroup a) (hκ : κ ≠ 1)
    (x : a.scLattice Ω) : κ.val.val (ofAdd x) = 1 ↔ Even (normOneCoordinate d a e i x) := by
  have hu : kottwitzSign d a e i κ = -1 :=
    (Int.units_eq_one_or _).resolve_left fun h =>
      hκ ((kottwitzSign d a e i).injective (h.trans (map_one _).symm))
  rw [← Units.val_eq_one, kottwitzSign_eval d a e i κ x, hu]
  rcases Int.even_or_odd (normOneCoordinate d a e i x) with h | h
  · simp [h.neg_one_zpow, h]
  · have h' : ¬ Even (normOneCoordinate d a e i x) := Int.not_even_iff_odd.mpr h
    simp [h.neg_one_zpow, h']
    norm_num

end NormOne

theorem normOne_kottwitzGroup : DualStatement := by
  intro F _ _ d _ G a e h
  obtain ⟨i₀⟩ := nonempty_extension_embeddings d
  refine ⟨isEllipticTorus_normOne d a e, subsingleton_fixedDual_centre_of_isIso a,
    kottwitzGroup_eq_top_of_isIso a, torusToKottwitz_bijective_of_isIso a, ?_, fun i => ?_⟩
  · rw [Nat.card_congr (kottwitzSign d a e i₀).toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_units_int]
  · exact ⟨normOneCoordinate d a e i, kottwitzSign d a e i, exists_galois_moves d i,
      fun σ x => ⟨fun h' => normOneCoordinate_fixed d a e i σ h' x,
        fun h' => normOneCoordinate_moved d a e i σ h' x⟩,
      fun κ x => kottwitzSign_eval d a e i κ x,
      fun κ hκ x => kottwitzSign_parity d a e i κ hκ x⟩

end Langlands.Stabilization.Elliptic.SL2
