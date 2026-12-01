import Langlands.Correspondence.Laumon.SlopeSummandTwist
import Langlands.Correspondence.Laumon.SlopesProof

/-!
# Slope summands along equivalences, tensor products with lines and families of twists

Linear algebra of Laumon's slope summands `V_μ` (Laumon 1987, (2.1.2.4)–(2.1.2.5)) used in the
proof of the conductor formulas (2.3.1.1):

* an equivalence of representations carries the slope summands onto the slope summands, so it
  keeps their dimensions and the Swan conductor;
* the tensor product of `V` with a representation equivalent to the character line of `χ` is
  equivalent to the twist of `V` by `χ`, and the equivalence carries `S ⊗ L` onto `S` for every
  subspace `S` of `V`;
* an independent family of nonzero subspaces of a subspace `P` has at most `dim P` members;
* the dimension of a space with an internal direct sum decomposition indexed by `ℝ` is the sum
  of the dimensions of the summands.
-/

noncomputable section

universe uK uΩ uH uV uW

open ValuativeRel
open Langlands.Ramification.Local (localAbsoluteUpperRamificationGroup localWildInertia)
open Langlands.Henniart.LocalNumerical (IsLadicContinuous IsLadicDefinedOverFiniteExtension)
open Langlands.LocalGalois.SepClosed (absoluteInertia)

namespace Langlands.Henniart.Laumon

section Equiv

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {H : Type uH} [Group H] (f : H →* (Ω ≃ₐ[K] Ω)) {ℓ : ℕ} [Fact ℓ.Prime]

local notation "E" => PadicAlgCl ℓ

/-- An equivalence of representations carries each slope summand onto the slope summand of the
same slope. -/
theorem map_slopeSummand_equiv {A B : FiniteRepresentation.{0, uH, uV} E H}
    (e : FiniteRepresentation.Equiv A B) (μ : ℝ) :
    (slopeSummand f A μ).map e.toLinearEquiv.toLinearMap = slopeSummand f B μ := by
  refine le_antisymm (slopeSummand_map_le f e.toIntertwiningMap μ) ?_
  rw [Submodule.map_equiv_eq_comap_symm, ← Submodule.map_le_iff_le_comap]
  exact slopeSummand_map_le f e.symm.toIntertwiningMap μ

/-- Equivalent representations have slope summands of the same dimensions. -/
theorem finrank_slopeSummand_of_equiv {A B : FiniteRepresentation.{0, uH, uV} E H}
    (e : FiniteRepresentation.Equiv A B) (μ : ℝ) :
    Module.finrank E (slopeSummand f A μ) = Module.finrank E (slopeSummand f B μ) := by
  rw [← map_slopeSummand_equiv f e μ]
  exact (LinearEquiv.finrank_map_eq e.toLinearEquiv _).symm

/-- Equivalent representations have the same Swan conductor. -/
theorem ladicSwan_of_equiv {A B : FiniteRepresentation.{0, uH, uV} E H}
    (e : FiniteRepresentation.Equiv A B) : ladicSwan f A = ladicSwan f B := by
  unfold ladicSwan
  simp_rw [finrank_slopeSummand_of_equiv f e]

/-- An equivalence carries the intersection of a slope summand with a subspace `S` onto the
intersection of the slope summand with the image of `S`. -/
theorem finrank_slopeSummand_inf_of_equiv {A B : FiniteRepresentation.{0, uH, uV} E H}
    (e : FiniteRepresentation.Equiv A B) (μ : ℝ) (S : Submodule E A) :
    Module.finrank E ↥(slopeSummand f A μ ⊓ S) =
      Module.finrank E ↥(slopeSummand f B μ ⊓ S.map e.toLinearEquiv.toLinearMap) := by
  rw [← map_slopeSummand_equiv f e μ, ← Submodule.map_inf _ e.toLinearEquiv.injective]
  exact (LinearEquiv.finrank_map_eq e.toLinearEquiv _).symm

end Equiv

section Line

variable {H : Type uH} [Group H] {ℓ : ℕ} [Fact ℓ.Prime]

local notation "E" => PadicAlgCl ℓ

/-- The coordinate `L ≃ E` of a representation `L` equivalent to the character line of `χ`. -/
def characterLineCoordinate {L : FiniteRepresentation.{0, uH, uW} E H} {χ : H →* Eˣ}
    (φ : FiniteRepresentation.Equiv L (ladicCharacterLine χ)) : L ≃ₗ[E] E :=
  φ.toLinearEquiv

/-- The coordinate of a representation equivalent to the character line of `χ` is
`χ`-equivariant. -/
theorem characterLineCoordinate_apply_rep {L : FiniteRepresentation.{0, uH, uW} E H} {χ : H →* Eˣ}
    (φ : FiniteRepresentation.Equiv L (ladicCharacterLine χ)) (h : H) (w : L) :
    characterLineCoordinate φ (L.representation h w) = (χ h : E) * characterLineCoordinate φ w := by
  have hφ := LinearMap.congr_fun (φ.isIntertwining' h) w
  exact hφ

/-- The linear equivalence `V ⊗ L ≃ V ⊗ E ≃ V` underlying `tprodLineEquiv`. -/
def tprodLineLinearEquiv (A : FiniteRepresentation.{0, uH, uV} E H)
    {L : FiniteRepresentation.{0, uH, uW} E H} {χ : H →* Eˣ}
    (φ : FiniteRepresentation.Equiv L (ladicCharacterLine χ)) :
    TensorProduct E A L ≃ₗ[E] A :=
  (TensorProduct.congr (LinearEquiv.refl E A) (characterLineCoordinate φ)).trans
    (TensorProduct.rid E A)

theorem tprodLineLinearEquiv_tmul (A : FiniteRepresentation.{0, uH, uV} E H)
    {L : FiniteRepresentation.{0, uH, uW} E H} {χ : H →* Eˣ}
    (φ : FiniteRepresentation.Equiv L (ladicCharacterLine χ)) (v : A) (w : L) :
    tprodLineLinearEquiv A φ (v ⊗ₜ w) = characterLineCoordinate φ w • v := by
  simp [tprodLineLinearEquiv]

/-- The tensor product of `V` with a representation `L` equivalent to the character line of `χ`
is equivalent to the twist of `V` by `χ`: `v ⊗ w ↦ φ(w) • v`. -/
def tprodLineEquiv (A : FiniteRepresentation.{0, uH, uV} E H)
    {L : FiniteRepresentation.{0, uH, uW} E H} {χ : H →* Eˣ}
    (φ : FiniteRepresentation.Equiv L (ladicCharacterLine χ)) :
    (A.representation.tprod L.representation).Equiv (Langlands.twist χ A.representation) :=
  Representation.Equiv.mk (tprodLineLinearEquiv A φ) fun h => by
    apply TensorProduct.ext'
    intro v w
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      Representation.tprod_apply, TensorProduct.map_tmul, tprodLineLinearEquiv_tmul,
      characterLineCoordinate_apply_rep]
    change ((χ h : E) * characterLineCoordinate φ w) • A.representation h v =
      (χ h : E) • A.representation h (characterLineCoordinate φ w • v)
    rw [map_smul, smul_smul]

/-- The equivalence `tprodLineEquiv` carries `S ⊗ L` onto `S`. -/
theorem map_tprodLineEquiv_range (A : FiniteRepresentation.{0, uH, uV} E H)
    {L : FiniteRepresentation.{0, uH, uW} E H} {χ : H →* Eˣ}
    (φ : FiniteRepresentation.Equiv L (ladicCharacterLine χ)) (S : Submodule E A) :
    (LinearMap.range (TensorProduct.map S.subtype (LinearMap.id : L →ₗ[E] L))).map
      (tprodLineEquiv A φ).toLinearEquiv.toLinearMap = S := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul s w =>
      change tprodLineLinearEquiv A φ ((s : A) ⊗ₜ w) ∈ S
      rw [tprodLineLinearEquiv_tmul]
      exact S.smul_mem _ s.2
    | add x y hx hy =>
      rw [map_add, map_add]
      exact S.add_mem hx hy
  · intro v hv
    refine ⟨TensorProduct.map S.subtype (LinearMap.id : L →ₗ[E] L)
      ((⟨v, hv⟩ : S) ⊗ₜ (characterLineCoordinate φ).symm (1 : E)), ⟨_, rfl⟩, ?_⟩
    change tprodLineLinearEquiv A φ (v ⊗ₜ (characterLineCoordinate φ).symm (1 : E)) = v
    rw [tprodLineLinearEquiv_tmul, LinearEquiv.apply_symm_apply]
    exact one_smul E v

end Line

section Counting

variable {k : Type*} [Field k]

/-- An independent family of subspaces of a finite-dimensional space, all contained in a
subspace `P`, has at most `dim P` nonzero members. -/
theorem card_ne_bot_le_finrank_of_le {ι : Type*} [Fintype ι] {M : Type*} [AddCommGroup M]
    [Module k M] [Module.Finite k M] (P : Submodule k M) (U : ι → Submodule k M)
    (hUP : ∀ a, U a ≤ P) (hU : iSupIndep U) [Fintype {a // U a ≠ ⊥}] :
    Fintype.card {a // U a ≠ ⊥} ≤ Module.finrank k P := by
  classical
  let U' : ι → Submodule k P := fun a => (U a).comap P.subtype
  have hmap : ∀ a, (U' a).map P.subtype = U a := fun a => by
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_eq_right.2 (hUP a)
  have hU' : iSupIndep U' := by
    rw [iSupIndep_def]
    intro a
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have h2 : (x : M) ∈ ⨆ (b) (_ : b ≠ a), U b := by
      have := Submodule.mem_map_of_mem (f := P.subtype) hx'
      simp only [Submodule.map_iSup, hmap] at this
      exact this
    have h0 : (x : M) = 0 :=
      (Submodule.disjoint_def.1 ((iSupIndep_def.1 hU) a)) (x : M) hx h2
    exact Subtype.ext h0
  have hiff : ∀ a, U' a ≠ ⊥ ↔ U a ≠ ⊥ := fun a => by
    refine not_congr ⟨fun h => ?_, fun h => ?_⟩
    · rw [← hmap a, h, Submodule.map_bot]
    · change (U a).comap P.subtype = ⊥
      rw [h, Submodule.comap_bot, Submodule.ker_subtype]
  calc Fintype.card {a // U a ≠ ⊥} = Fintype.card {a // U' a ≠ ⊥} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun a => (hiff a).symm)
    _ ≤ Module.finrank k P := hU'.subtype_ne_bot_le_finrank

/-- The dimension of a finite-dimensional space with an internal direct sum decomposition
`M = ⊕_μ W_μ` indexed by `ℝ` is `Σ_μ dim W_μ`. -/
theorem finrank_eq_finsum_of_isInternal {M : Type*} [AddCommGroup M] [Module k M]
    [Module.Finite k M] (W : ℝ → Submodule k M) (hW : DirectSum.IsInternal W) :
    Module.finrank k M = ∑ᶠ μ, Module.finrank k (W μ) := by
  classical
  have hind := hW.submodule_iSupIndep
  let _ : Fintype {μ // W μ ≠ ⊥} := hind.fintypeNeBotOfFiniteDimensional
  let W' : {μ // W μ ≠ ⊥} → Submodule k M := fun μ => W μ
  have hW' : DirectSum.IsInternal W' := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨hind.comp Subtype.val_injective, ?_⟩
    rw [eq_top_iff, ← hW.submodule_iSup_eq_top]
    refine iSup_le fun μ => ?_
    by_cases h : W μ = ⊥
    · rw [h]
      exact bot_le
    · exact le_iSup W' ⟨μ, h⟩
  have hfin : Module.finrank k M = ∑ μ : {μ // W μ ≠ ⊥}, Module.finrank k (W μ) := by
    rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap W') hW').finrank_eq,
      Module.finrank_directSum]
  rw [hfin, finsum_eq_sum_of_support_subset (s := Finset.univ.map
    (Function.Embedding.subtype fun μ => W μ ≠ ⊥))]
  · rw [Finset.sum_map]
    rfl
  · intro μ hμ
    simp only [Finset.coe_map, Function.Embedding.coe_subtype, Finset.coe_univ, Set.image_univ,
      Subtype.range_coe_subtype, Set.mem_ofPred_eq]
    intro h
    apply hμ
    simp [h]

end Counting

section SwanOneCount

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {H : Type uH} [Group H] (f : H →* (Ω ≃ₐ[K] Ω)) {ℓ : ℕ} [Fact ℓ.Prime]

local notation "E" => PadicAlgCl ℓ

/-- The Swan conductor `s(V_1 ⊗ L) = Σ_μ μ · dim (B_μ ∩ V_1)` of the slope-one part of `V`
twisted by the character `χ`, computed from the slope decomposition of `B = V ⊗ L`, the twist of
`V` by `χ`: the quantity `s₁` of `SwanOneTensorStatement`. -/
def slopeOneSwan (χ : H →* Eˣ) (A : FiniteRepresentation.{0, uH, uV} E H) : ℝ :=
  ∑ᶠ μ : ℝ, μ * (Module.finrank E
    ↥(slopeSummand f (FiniteRepresentation.twist χ A) μ ⊓ slopeSummand f A 1) : ℝ)

/-- If the twist `B` of `V` has no slopes `< 1` and `V_1 ⊆ ⊕_{μ ≤ 1} B_μ`, then `V_1 ⊆ B_1` and
`s(V_1 ⊗ L) = dim V_1`. -/
theorem slopeOneSwan_eq_finrank_of_forall_lt_eq_bot (χ : H →* Eˣ)
    (A : FiniteRepresentation.{0, uH, uV} E H)
    (hB : DirectSum.IsInternal (slopeSummand f (FiniteRepresentation.twist χ A)))
    (hle : slopeSummand f A 1 ≤
      ⨆ (μ : ℝ) (_ : μ ≤ 1), slopeSummand f (FiniteRepresentation.twist χ A) μ)
    (hlow : ∀ μ : ℝ, μ < 1 → slopeSummand f (FiniteRepresentation.twist χ A) μ = ⊥) :
    slopeOneSwan f χ A = Module.finrank E (slopeSummand f A 1) := by
  set B := FiniteRepresentation.twist χ A
  have h1 : slopeSummand f A 1 ≤ slopeSummand f B 1 := by
    refine hle.trans (iSup₂_le fun μ hμ => ?_)
    rcases hμ.lt_or_eq with h | h
    · rw [hlow μ h]
      exact bot_le
    · rw [h]
      exact le_rfl
  have hdisj : ∀ μ : ℝ, μ ≠ 1 → slopeSummand f B μ ⊓ slopeSummand f A 1 = ⊥ := fun μ hμ =>
    eq_bot_iff.2 ((inf_le_inf_left _ h1).trans
      (hB.submodule_iSupIndep.pairwiseDisjoint hμ).eq_bot.le)
  unfold slopeOneSwan
  rw [finsum_eq_single _ 1 fun μ hμ => by rw [hdisj μ hμ, finrank_bot, Nat.cast_zero, mul_zero],
    one_mul]
  have key : ∀ (p q : Submodule E B), q ≤ p → Module.finrank E ↥(p ⊓ q) = Module.finrank E q :=
    fun p q h => by rw [inf_eq_right.2 h]
  exact congrArg (fun n : ℕ => (n : ℝ)) (key (slopeSummand f B 1) (slopeSummand f A 1) h1)

/-- **Few parameters with cancellation on the slope-one part** (the parameter count behind
Laumon's "pour presque tout `s'`" in the proof of (2.3.1.1)). Let `χ` be an additive family of
characters indexed by a finite additive group, continuous with finite models and with Swan
conductor `1` at every nonzero parameter, and `V` a continuous representation with a finite
model. Assuming `SwanOneTensorStatement`, all nonzero parameters `a` outside a set of at most
`dim V_1` elements satisfy `s(V_1 ⊗ L_a) = dim V_1`.

The subspaces `U_a = ⊕_{μ < 1} (V ⊗ L_a)_μ` (`a ≠ 0`) lie in `V_1`, and for `b ≠ a` the space `U_b`
lies in `(V ⊗ L_a)_1`, since `V ⊗ L_a` is the twist of `V ⊗ L_b` by `χ_{a-b}` of Swan conductor `1`.
So the `U_a` are independent and at most `dim V_1` of them are nonzero, while `U_a = 0` gives
`s(V_1 ⊗ L_a) = dim V_1`. -/
theorem exists_finset_slopeOneSwan_eq [TopologicalSpace H]
    (hSwan : SwanOneTensorStatement.{uK, uΩ, uH, uV})
    (hℓ : ((ℓ : ℕ) : 𝓀[K]) ≠ 0) (hf : Topology.IsEmbedding f)
    (hI : absoluteInertia K Ω ≤ f.range)
    {ι : Type*} [AddGroup ι] [Fintype ι] (χ : ι → (H →* Eˣ))
    (hχadd : ∀ a b, χ (a + b) = χ a * χ b)
    (hχcont : ∀ a, IsLadicContinuous ℓ (ladicCharacterLine (χ a)))
    (hχfin : ∀ a, IsLadicDefinedOverFiniteExtension ℓ (ladicCharacterLine (χ a)))
    (hχswan : ∀ a, a ≠ 0 → ladicSwan f (ladicCharacterLine (χ a)) = 1)
    (A : FiniteRepresentation.{0, uH, uV} E H) (hAcont : IsLadicContinuous ℓ A)
    (hAfin : IsLadicDefinedOverFiniteExtension ℓ A) :
    ∃ S : Finset ι, S.card ≤ Module.finrank E (slopeSummand f A 1) ∧
      ∀ a, a ≠ 0 → a ∉ S → slopeOneSwan f (χ a) A = Module.finrank E (slopeSummand f A 1) := by
  classical
  have hP : localWildInertia K Ω ≤ f.range :=
    (localWildInertia_le_absoluteInertia K Ω).trans hI
  let B : ι → FiniteRepresentation.{0, uH, uV} E H := fun a => FiniteRepresentation.twist (χ a) A
  have hBcont : ∀ a, IsLadicContinuous ℓ (B a) := fun a =>
    isLadicContinuous_twist (continuous_of_isLadicContinuous_ladicCharacterLine (hχcont a)) hAcont
  have hBfin : ∀ a, IsLadicDefinedOverFiniteExtension ℓ (B a) := fun a =>
    isLadicDefinedOverFiniteExtension_twist
      (exists_finite_of_isLadicDefinedOverFiniteExtension_ladicCharacterLine (hχfin a)) hAfin
  have hBint : ∀ a, DirectSum.IsInternal (slopeSummand f (B a)) := fun a =>
    ((slopesExact K Ω ℓ hℓ H f hf hP).1 (B a) (hBcont a) (hBfin a)).2.1
  -- the twist of `B b` by `χ (a - b)` is `B a`
  have hρ : ∀ a b, Langlands.twist (χ (a - b)) (Langlands.twist (χ b) A.representation) =
      Langlands.twist (χ a) A.representation := fun a b => by
    rw [Langlands.twist_twist, ← hχadd, sub_add_cancel]
  let ι' := {a : ι // a ≠ 0}
  let U : ι' → Submodule E A := fun a => ⨆ (μ : ℝ) (_ : μ ∈ Set.Iio 1), slopeSummand f (B a) μ
  have hUA : ∀ a : ι', U a ≤ slopeSummand f A 1 := fun a =>
    iSup₂_le fun μ hμ => (hSwan K Ω ℓ hℓ H f hf hI (χ a) (hχcont a) (hχfin a)
      (hχswan a a.2) A hAcont hAfin).2.2.1 μ hμ
  have hUB : ∀ a b : ι', a ≠ b → U b ≤ slopeSummand f (B a) 1 := fun a b hab => by
    have hab' : (a : ι) - b ≠ 0 := sub_ne_zero.2 fun h => hab (Subtype.ext h)
    have h := (hSwan K Ω ℓ hℓ H f hf hI (χ ((a : ι) - b)) (hχcont _) (hχfin _)
      (hχswan _ hab') (B b) (hBcont b) (hBfin b)).1
    change ∀ μ : ℝ, μ < 1 → slopeSummand f (B b) μ ≤ slopeSummand f (FiniteRepresentation.of
      (Langlands.twist (χ ((a : ι) - b)) (Langlands.twist (χ b) A.representation))) 1 at h
    rw [hρ] at h
    exact iSup₂_le fun μ hμ => h μ hμ
  have hind : iSupIndep U := by
    rw [iSupIndep_def]
    intro a
    refine Disjoint.mono_right (iSup₂_le fun b hb => hUB a b (Ne.symm hb)) ?_
    exact ((hBint a).submodule_iSupIndep.disjoint_biSup
      (x := 1) (y := Set.Iio 1) (by simp)).symm
  let S : Finset ι := (Finset.univ.filter fun a : ι' => U a ≠ ⊥).map
    (Function.Embedding.subtype _)
  refine ⟨S, ?_, fun a ha haS => ?_⟩
  · rw [Finset.card_map]
    have := card_ne_bot_le_finrank_of_le (slopeSummand f A 1) U hUA hind
    rwa [Fintype.card_subtype] at this
  · have hU : U ⟨a, ha⟩ = ⊥ := by
      by_contra h
      exact haS (Finset.mem_map.2 ⟨⟨a, ha⟩, by simp [h], rfl⟩)
    have hS := hSwan K Ω ℓ hℓ H f hf hI (χ a) (hχcont a) (hχfin a) (hχswan a ha) A hAcont hAfin
    refine slopeOneSwan_eq_finrank_of_forall_lt_eq_bot f (χ a) A (hBint a) hS.2.2.2.1
      fun μ hμ => ?_
    exact eq_bot_iff.2 ((le_iSup₂ (f := fun (μ : ℝ) (_ : μ ∈ Set.Iio 1) =>
      slopeSummand f (B a) μ) μ hμ).trans hU.le)

end SwanOneCount

end Langlands.Henniart.Laumon
