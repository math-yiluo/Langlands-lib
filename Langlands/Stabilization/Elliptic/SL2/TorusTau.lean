import Langlands.Stabilization.Elliptic.SL2.ComparisonProof
import Langlands.Endoscopy.EllipticSL2.Scheme

/-! # The relative Tamagawa factor of a torus isomorphic to the quadratic norm-one torus -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Coefficient GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.LocalDuality
open Endoscopy.EllipticSL2 Multiplicative ComparisonProof

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TorusTau

/-! ### Fixed characters of a sign action on a rank-one lattice -/

section Sign

variable {Γ M : Type*} [Group Γ] [AddCommGroup M]

/-- The character `x ↦ u ^ w(x)` attached to a sign `u` and a coordinate `w`. -/
def zpowCharacter (w : M ≃+ ℤ) (u : ℤˣ) : Multiplicative M →* ℂˣ :=
  (zpowersHom ℂˣ (unitsSign u)).comp w.toAddMonoidHom.toMultiplicative

theorem zpowCharacter_apply (w : M ≃+ ℤ) (u : ℤˣ) (x : M) :
    zpowCharacter w u (ofAdd x) = unitsSign u ^ w x := rfl

/-- For a sign action, the character attached to a sign is fixed. -/
theorem zpowCharacter_mem {H : Subgroup Γ} {ρ : Representation ℤ Γ M} (hρ : IsSign H ρ)
    (w : M ≃+ ℤ) (u : ℤˣ) : zpowCharacter w u ∈ fixedDual ρ := by
  intro σ x
  rw [zpowCharacter_apply, zpowCharacter_apply]
  by_cases hσ : σ ∈ H
  · rw [hρ.1 σ hσ x]
  · rw [hρ.2 σ hσ x, map_neg, zpow_neg, ← inv_zpow, unitsSign_inv]

/-- A character of a lattice with a coordinate is determined by its value at the element
of coordinate one. -/
theorem apply_eq_generator_zpow (w : M ≃+ ℤ) (κ : Multiplicative M →* ℂˣ) (x : M) :
    κ (ofAdd x) = κ (ofAdd (w.symm 1)) ^ w x := by
  rw [← map_zpow, ← ofAdd_zsmul]
  have hx : w x • w.symm 1 = x := by
    have h := map_zsmul w.symm.toAddMonoidHom (w x) (1 : ℤ)
    rw [smul_eq_mul, mul_one] at h
    exact h.symm.trans (w.symm_apply_apply x)
  rw [hx]

/-- If some element acts by `-1`, a fixed character takes a sign value at the element of
coordinate one. -/
theorem exists_unitsSign_eq_generator {ρ : Representation ℤ Γ M} (w : M ≃+ ℤ) {σ : Γ}
    (hσ : ∀ x, ρ σ x = -x) (κ : fixedDual ρ) :
    ∃ u : ℤˣ, unitsSign u = κ.val (ofAdd (w.symm 1)) := by
  have hi := κ.property σ (w.symm 1)
  rw [hσ, ofAdd_neg, map_inv] at hi
  have hsq : κ.val (ofAdd (w.symm 1)) * κ.val (ofAdd (w.symm 1)) = 1 :=
    mul_eq_one_iff_eq_inv.mpr hi.symm
  have hc : (κ.val (ofAdd (w.symm 1)) : ℂ) * κ.val (ofAdd (w.symm 1)) = 1 := by
    rw [← Units.val_mul, hsq, Units.val_one]
  rcases mul_self_eq_one_iff.mp hc with h | h
  · exact ⟨1, Units.ext (by rw [h]; simp [unitsSign])⟩
  · exact ⟨-1, Units.ext (by rw [h]; simp [unitsSign])⟩

/-- The sign characters as fixed characters of a sign action. -/
def signFixed {H : Subgroup Γ} {ρ : Representation ℤ Γ M} (hρ : IsSign H ρ) (w : M ≃+ ℤ)
    (u : ℤˣ) : fixedDual ρ :=
  ⟨zpowCharacter w u, zpowCharacter_mem hρ w u⟩

/-- For a sign action with respect to a proper subgroup, the sign characters are all the
fixed characters, each exactly once. -/
theorem signFixed_bijective {H : Subgroup Γ} {ρ : Representation ℤ Γ M} (hρ : IsSign H ρ)
    (w : M ≃+ ℤ) (hH : H ≠ ⊤) : Function.Bijective (signFixed hρ w) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ ∉ H := by
    by_contra h
    exact hH (eq_top_iff.mpr fun σ _ => by_contra fun hn => h ⟨σ, hn⟩)
  constructor
  · intro u v h
    apply unitsSign_injective
    have hu := congrArg (fun κ : fixedDual ρ => κ.val (ofAdd (w.symm 1))) h
    simpa only [signFixed, zpowCharacter_apply, AddEquiv.apply_symm_apply, zpow_one] using hu
  · intro κ
    obtain ⟨u, hu⟩ := exists_unitsSign_eq_generator w (hρ.2 σ hσ) κ
    refine ⟨u, Subtype.ext (MonoidHom.ext fun x => ?_)⟩
    change zpowCharacter w u (ofAdd (toAdd x)) = κ.val (ofAdd (toAdd x))
    rw [zpowCharacter_apply, hu, ← apply_eq_generator_zpow]

/-- A sign action on a rank-one lattice with respect to a proper subgroup has exactly two
fixed characters. -/
theorem card_fixedDual_of_isSign {H : Subgroup Γ} {ρ : Representation ℤ Γ M}
    (hρ : IsSign H ρ) (w : M ≃+ ℤ) (hH : H ≠ ⊤) : Nat.card (fixedDual ρ) = 2 := by
  rw [← Nat.card_eq_of_bijective _ (signFixed_bijective hρ w hH), Nat.card_eq_fintype_card,
    Fintype.card_units_int]

end Sign

/-! ### The relative Tamagawa factor of a quadratic sign action -/

section Tau

variable {F : Type} [Field F] [NumberField F] {M : Type} [AddCommGroup M]

/-- A rank-one lattice on which the absolute Galois group acts by the sign of a quadratic
extension has relative Tamagawa factor `2`. -/
theorem tauOne_eq_two_of_isSign (ρ : Representation ℤ Gal(AlgebraicClosure F/F) M)
    (hρ : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F)))
    (E : IntermediateField F (AlgebraicClosure F)) (hE : Module.finrank F E = 2)
    (w : M ≃+ ℤ) (hs : IsSign E.fixingSubgroup ρ) : tauOne ρ hρ = 2 := by
  have : Module.Finite ℤ M := Module.Finite.equiv w.symm.toIntLinearEquiv
  have hker : ρ.ker = E.fixingSubgroup := IsSign.ker_eq _ hs (symm_one_ne_neg w)
  have hne : E.fixingSubgroup ≠ ⊤ := by
    intro h
    have hi := SL2CoefficientProof.index_fixingSubgroup E hE
    rw [h, Subgroup.index_top] at hi
    norm_num at hi
  have hc2 := card_fixedDual_of_isSign hs w hne
  have : Finite (fixedDual ρ) := Nat.finite_of_card_ne_zero (by rw [hc2]; norm_num)
  unfold tauOne
  rw [card_components_of_finite, hc2, SL2CoefficientProof.kerOne_card_eq_one ρ hρ
    (SL2CoefficientProof.isCyclic_of_ker E hE ρ hker)]
  norm_num

end Tau

/-! ### Tori isomorphic to the quadratic norm-one torus -/

section NormOne

variable {F : Type} [Field F] [NumberField F] (d : F) [Fact (¬ IsSquare d)]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (e : T ≅ WeilGm.normOneCommGroupScheme (CommRingCat.of F) (Extension d))

local notation "Ω" => AlgebraicClosure F
local notation "bc" => CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))

omit [NumberField F] in
/-- A Galois element fixes an embedding of the quadratic algebra exactly when it fixes
the image field pointwise. -/
theorem comp_eq_iff_mem_fixingSubgroup (i : Extension d →ₐ[F] Ω) (σ : Ω ≃ₐ[F] Ω) :
    σ.toAlgHom.comp i = i ↔ σ ∈ i.fieldRange.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.mp hx
    exact AlgHom.congr_fun h y
  · intro h
    exact AlgHom.ext fun y => h _ (AlgHom.mem_fieldRange.mpr ⟨y, rfl⟩)

omit [NumberField F] in
/-- The image of an embedding of the quadratic field has degree two. -/
theorem finrank_fieldRange (i : Extension d →ₐ[F] Ω) : Module.finrank F i.fieldRange = 2 :=
  (AlgEquiv.ofInjectiveField i).toLinearEquiv.finrank_eq.symm.trans (finrank_extension d)

/-- The coordinate on the geometric cocharacters of `T` attached to an embedding of the
quadratic field, through the isomorphism with the norm-one torus. -/
def coordinate (i : Extension d →ₐ[F] Ω) : cocharacterLattice ((bc).obj T) ≃+ ℤ :=
  (cocharacterLattice.congr ((bc).mapIso e)).trans
    (quadraticCoordinate F (Extension d) Ω (finrank_extension d) i)

/-- The coordinate of a Galois translate is the coordinate for the translated embedding. -/
theorem coordinate_galois (i : Extension d →ₐ[F] Ω) (σ : Ω ≃ₐ[F] Ω)
    (x : cocharacterLattice ((bc).obj T)) :
    coordinate d T e i (cocharacterLattice.galoisRepresentation F Ω T σ x) =
      quadraticCoordinate F (Extension d) Ω (finrank_extension d) (σ.symm.toAlgHom.comp i)
        (cocharacterLattice.congr ((bc).mapIso e) x) := by
  change quadraticCoordinate F (Extension d) Ω (finrank_extension d) i
    (cocharacterLattice.galoisRepresentation F Ω T σ x ≫ (bc).map e.hom) = _
  rw [← cocharacterLattice.galoisRepresentation_postcompose]
  exact quadraticCoordinate_action F (Extension d) Ω (finrank_extension d) i σ _

include e in
/-- The Galois action on the geometric cocharacters of `T` is the sign of the image field
of any embedding of the quadratic field. -/
theorem isSign_galoisRepresentation (i : Extension d →ₐ[F] Ω) :
    IsSign i.fieldRange.fixingSubgroup (cocharacterLattice.galoisRepresentation F Ω T) :=
  isSign_of_coordinate _ (coordinate d T e i) fun σ x =>
    ⟨fun hσ => by
      rw [coordinate_galois, symm_comp_eq_of_comp_eq d ((comp_eq_iff_mem_fixingSubgroup d i σ).2 hσ)]
      rfl,
     fun hσ => by
      rw [coordinate_galois, quadraticCoordinate_of_ne d (symm_comp_ne_of_comp_ne d
        (fun h => hσ ((comp_eq_iff_mem_fixingSubgroup d i σ).1 h)))]
      rfl⟩

include e in
/-- A torus isomorphic to the quadratic norm-one torus has relative Tamagawa factor `2`. -/
theorem tauOne_eq_two_of_iso
    (hT : IsOpen ((cocharacterLattice.galoisRepresentation F Ω T).ker :
      Set Gal(AlgebraicClosure F/F))) :
    tauOne (cocharacterLattice.galoisRepresentation F Ω T) hT = 2 := by
  obtain ⟨i⟩ := nonempty_extension_embeddings d
  exact tauOne_eq_two_of_isSign _ hT i.fieldRange (finrank_fieldRange d i) (coordinate d T e i)
    (isSign_galoisRepresentation d T e i)

end NormOne

end TorusTau

/-- If the torus inclusion of a choice for `H` is an isomorphism and `H` is isomorphic to
the quadratic norm-one torus, the relative Tamagawa factor of the dual torus is `2`. -/
theorem tauOne_eq_two {F : Type} [Field F] [NumberField F] {d : F} (hd : ¬ IsSquare d)
    {H : GroupScheme (Spec (CommRingCat.of F))} (κ : (schemeTorus d).toGrp ≅ H)
    (a : Choice F H) (ha : IsIso a.inclusion) :
    Coefficient.tauOne (Elliptic.torusAction a) (Elliptic.torusAction_open a) = 2 := by
  have : Fact (¬ IsSquare d) := ⟨hd⟩
  exact TorusTau.tauOne_eq_two_of_iso d a.torus
    (CommGroupScheme.isoOfGroupIso (asIso a.inclusion ≪≫ κ.symm)) _

end Langlands.Stabilization.Elliptic.SL2
