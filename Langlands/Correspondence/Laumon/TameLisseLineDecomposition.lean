import Langlands.Correspondence.Laumon.EndKummerMonodromy
import Langlands.Correspondence.Laumon.FieldMonodromyTwist
import Langlands.Correspondence.Laumon.FieldMonodromyLadic
import Langlands.Correspondence.Laumon.TameCharacterLevel
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.WeilFundamentalRepresentationSections

/-!
# A tame lisse line is a Kummer line times a line from the constants

The Kummer multiplier describes the ramified factor of a tame line. Restricting to the
constants realizes its complementary arithmetic character as a lisse line on the base.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProEtale
open Langlands.Henniart.LocalNumerical

namespace Langlands.Henniart.Laumon

attribute [local instance] endConstantsAlgebra isSepClosure_endConstants

section Scalar

variable (ℓ : ℕ) [Fact ℓ.Prime]

set_option hygiene false in
local notation "E" => PadicAlgCl ℓ

/-- Extract the scalar character of a continuous `ℓ`-adic representation of rank one. -/
theorem exists_continuous_scalarCharacter {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (A : FiniteRepresentation.{0, u, v} E G)
    (hA : IsLadicContinuous ℓ A) (hr : Module.finrank E A = 1) :
    ∃ χ : G →* Eˣ, Continuous χ ∧ ∀ g v, A.representation g v = (χ g : E) • v := by
  let e : A ≃ₗ[E] E :=
    LinearEquiv.ofFinrankEq A E (hr.trans (Module.finrank_self E).symm)
  let v₀ := e.symm 1
  have hv : v₀ ≠ 0 := by
    intro h
    have := congrArg e h
    rw [e.apply_symm_apply, map_zero] at this
    exact one_ne_zero this
  let s (g : G) := e (A.representation g v₀)
  have hs (g : G) (v : A) : A.representation g v = s g • v := by
    obtain ⟨a, ha, -⟩ :=
      LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hr (A.representation g)
    have he : s g = a := by
      simp [s, ha, v₀, smul_eq_mul]
    rw [ha, he]
    rfl
  have hs₀ (g : G) : s g ≠ 0 := by
    intro he
    apply hv
    apply (A.representation.apply_bijective g).injective
    rw [map_zero, hs g, he, zero_smul]
  let χ : G →* Eˣ :=
    { toFun := fun g => Units.mk0 (s g) (hs₀ g)
      map_one' := Units.ext (by change e (A.representation 1 v₀) = 1; simp [v₀])
      map_mul' := fun g h => Units.ext (by
        change e (A.representation (g * h) v₀) = s g * s h
        rw [map_mul, Module.End.mul_apply, hs g, map_smul, smul_eq_mul]) }
  have hc : Continuous s := (isLadicContinuous_iff ℓ A).mp hA e.toLinearMap v₀
  refine ⟨χ, Units.continuous_iff.mpr ⟨hc, ?_⟩, hs⟩
  have he : (fun g => ((χ g)⁻¹ : Eˣ).val) = fun g => s g⁻¹ := funext fun g => by
    rw [← map_inv]
    rfl
  change Continuous fun g => ((χ g)⁻¹ : Eˣ).val
  rw [he]
  exact hc.comp continuous_inv

/-- On a line, an operator that is both the identity and a scalar `c` forces `c = 1`. -/
theorem eq_one_of_representation_eq_smul_of_eq_self {G : Type u} [Group G]
    (A : FiniteRepresentation.{0, u, v} E G) (hr : Module.finrank E A = 1) {c : E} {g : G}
    (hc : ∀ v, A.representation g v = c • v) (hg : ∀ v, A.representation g v = v) : c = 1 := by
  let e : A ≃ₗ[E] E :=
    LinearEquiv.ofFinrankEq A E (hr.trans (Module.finrank_self E).symm)
  have hv : e.symm 1 ≠ 0 := by
    intro h
    have := congrArg e h
    rw [e.apply_symm_apply, map_zero] at this
    exact one_ne_zero this
  exact smul_left_injective E hv (((hc _).symm.trans (hg _)).trans (one_smul E _).symm)

/-- The line of a continuous character is continuous. -/
theorem isLadicContinuous_ladicCharacterLine_of_continuous {H : Type u} [Group H] [TopologicalSpace H]
    (ξ : H →* Eˣ) (hξ : Continuous ξ) : IsLadicContinuous ℓ (ladicCharacterLine ξ) := by
  rw [isLadicContinuous_iff]
  intro φ v
  simp only [ladicCharacterLine_representation_apply, map_smul, smul_eq_mul]
  exact (Units.continuous_val.comp hξ).mul continuous_const

end Scalar

section Roots

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- A generator `z` of the constant units, and a character `χ` of `ZMod n` for `n = |kˣ|`
with `χ (-a) = χ₀ (z ^ a)`. Every unit is a power of `z`. -/
theorem exists_kummerParameter {n : ℕ} [NeZero n] (hn : Nat.card kˣ = n)
    (χ₀ : kˣ →* (PadicAlgCl ℓ)ˣ) :
    ∃ (z : kˣ) (χ : AddChar (ZMod n) (PadicAlgCl ℓ)), IsPrimitiveRoot (z : k) n ∧
      (∀ a : ZMod n, χ (-a) = (χ₀ (z ^ a.val) : PadicAlgCl ℓ)) ∧
      ∀ u : kˣ, ∃ a : ZMod n, u = z ^ a.val := by
  obtain ⟨z, hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := kˣ)
  have hz' : IsPrimitiveRoot z n := IsPrimitiveRoot.iff_orderOf.mpr (hz.trans hn)
  have hζ : IsPrimitiveRoot (z : k) n :=
    hz'.map_of_injective (f := Units.coeHom k) Units.val_injective
  let ε : AddChar (ZMod n) kˣ :=
    { toFun := fun b => z ^ b.val
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b => by
        change z ^ (a + b).val = z ^ a.val * z ^ b.val
        rw [ZMod.val_add, ← pow_eq_pow_mod _ hz'.pow_eq_one, pow_add] }
  refine ⟨z, ((Units.coeHom _).comp χ₀).compAddChar
    (ε.compAddMonoidHom (-(AddMonoidHom.id (ZMod n)))), hζ, fun a => ?_, fun u => ?_⟩
  · change (χ₀ (z ^ (-(-a)).val) : PadicAlgCl ℓ) = _
    rw [neg_neg]
  · have hu : (u : k) ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← hn, pow_card_eq_one', Units.val_one]
    obtain ⟨i, hi, h⟩ := hζ.eq_pow_of_pow_eq_one hu
    refine ⟨(i : ZMod n), Units.ext ?_⟩
    rw [ZMod.val_natCast_of_lt hi, Units.val_pow_eq_pow_val]
    exact h.symm

omit [Fintype k] in
/-- If the Kummer character is trivial, so is the character of the constant units. -/
theorem eq_one_of_kummerParameter {n : ℕ} (χ₀ : kˣ →* (PadicAlgCl ℓ)ˣ) {z : kˣ}
    {χ : AddChar (ZMod n) (PadicAlgCl ℓ)} (hχ : ∀ a : ZMod n, χ (-a) = (χ₀ (z ^ a.val) : PadicAlgCl ℓ))
    (hz : ∀ u : kˣ, ∃ a : ZMod n, u = z ^ a.val) (hc : χ = 1) (u : kˣ) : χ₀ u = 1 := by
  obtain ⟨a, rfl⟩ := hz u
  apply Units.ext
  rw [← hχ a, hc, AddChar.one_apply, Units.val_one]

end Roots

section Field

variable (ℓ : ℕ) [Fact ℓ.Prime] {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
  [IsSepClosure K Ω]

set_option hygiene false in
local notation "E" => PadicAlgCl ℓ

variable (K Ω) in
/-- The unit lisse sheaf is a line with trivial field monodromy. -/
theorem fieldMonodromy_unit :
    Module.finrank E (fieldMonodromyRepresentation ℓ K Ω (LisseSheaf.unit ℓ)) = 1 ∧
      ∀ σ v, fieldMonodromy ℓ K Ω (LisseSheaf.unit ℓ) σ v = v :=
  ⟨finrank_globalSections_upperStar_adicConstantSheaf (fieldGeometricPoint K Ω),
    fun _ _ => LisseMonodromy.rep_unit _ _ _ _⟩

/-- The scalar character of a lisse line on `Spec K` is continuous. -/
theorem exists_fieldMonodromy_scalarCharacter (hf : Continuous (fieldGaloisToAut K Ω))
    (V : LisseSheaf ℓ (Spec (.of K)))
    (hr : Module.finrank E (fieldMonodromyRepresentation ℓ K Ω V) = 1) :
    ∃ lam : Gal(Ω/K) →* Eˣ, Continuous lam ∧
      ∀ g v, fieldMonodromy ℓ K Ω V g v = (lam g : E) • v :=
  exists_continuous_scalarCharacter ℓ (fieldMonodromyRepresentation ℓ K Ω V)
    (isLadicContinuous_fieldMonodromyRepresentation ℓ hf V) hr

/-- The scalar character of a lisse line is one at elements acting trivially. -/
theorem fieldMonodromy_scalarCharacter_eq_one {V : LisseSheaf ℓ (Spec (.of K))}
    (hr : Module.finrank E (fieldMonodromyRepresentation ℓ K Ω V) = 1) {lam : Gal(Ω/K) →* Eˣ}
    (hlam : ∀ g v, fieldMonodromy ℓ K Ω V g v = (lam g : E) • v) {g : Gal(Ω/K)}
    (hg : ∀ v, fieldMonodromy ℓ K Ω V g v = v) : lam g = 1 :=
  Units.val_eq_one.mp (eq_one_of_representation_eq_smul_of_eq_self ℓ
    (fieldMonodromyRepresentation ℓ K Ω V) hr (hlam g) hg)

/-- Two lisse sheaves on `Spec K` of the same rank on which the Galois group acts by the same
scalars are isomorphic: full faithfulness of field monodromy. -/
theorem exists_lisseIso_of_rank_scalar (hf : Function.Surjective (fieldGaloisToAut K Ω))
    {A B : LisseSheaf ℓ (Spec (.of K))}
    (hr : Module.finrank E (fieldMonodromyRepresentation ℓ K Ω A) =
      Module.finrank E (fieldMonodromyRepresentation ℓ K Ω B)) (χ : Gal(Ω/K) → E)
    (hA : ∀ g v, fieldMonodromy ℓ K Ω A g v = χ g • v)
    (hB : ∀ g v, fieldMonodromy ℓ K Ω B g v = χ g • v) :
    Nonempty (A ≅ B) := by
  let e : fieldMonodromyRepresentation ℓ K Ω A ≃ₗ[E] fieldMonodromyRepresentation ℓ K Ω B :=
    LinearEquiv.ofFinrankEq _ _ hr
  let r : FiniteRepresentation.Equiv (fieldMonodromyRepresentation ℓ K Ω A)
      (fieldMonodromyRepresentation ℓ K Ω B) :=
    Representation.Equiv.mk e fun σ => LinearMap.ext fun v => by
      change e (fieldMonodromy ℓ K Ω A σ v) = fieldMonodromy ℓ K Ω B σ (e v)
      exact (congrArg e (hA σ v)).trans ((map_smul e _ _).trans (hB σ (e v)).symm)
  have : (fieldMonodromyFunctor ℓ K Ω).Faithful := fieldMonodromyFunctor_faithful ℓ K Ω
  have : (fieldMonodromyFunctor ℓ K Ω).Full := fieldMonodromyFunctor_full ℓ hf
  exact ⟨(Functor.FullyFaithful.ofFullyFaithful (fieldMonodromyFunctor ℓ K Ω)).preimageIso
    (FiniteRepresentation.isoOfEquiv r)⟩

/-- Tensoring with a line of scalar `ν` multiplies scalars, so a line of scalar `μ ν` is the
tensor product of a line of scalar `μ` with a line of scalar `ν`. -/
theorem nonempty_iso_fieldLisseTensor (hf : Function.Surjective (fieldGaloisToAut K Ω))
    (V W H : LisseSheaf ℓ (Spec (.of K))) (lam μ ν : Gal(Ω/K) →* Eˣ)
    (hprod : ∀ σ, lam σ = μ σ * ν σ)
    (hr : Module.finrank E (fieldMonodromyRepresentation ℓ K Ω V) = 1)
    (hV : ∀ σ v, fieldMonodromy ℓ K Ω V σ v = (lam σ : E) • v)
    (hrW : Module.finrank E (fieldMonodromyRepresentation ℓ K Ω W) = 1)
    (hW : ∀ σ v, fieldMonodromy ℓ K Ω W σ v = (μ σ : E) • v)
    (hrH : Module.finrank E (fieldMonodromyRepresentation ℓ K Ω H) = 1)
    (hH : ∀ σ v, fieldMonodromy ℓ K Ω H σ v = (ν σ : E) • v) :
    Nonempty (V ≅ fieldLisseTensor ℓ W H) := by
  let b := fieldMonodromyTensorLineEquiv (Ω := Ω) ℓ W H ν hrH hH
  have hTr : Module.finrank E (fieldMonodromyRepresentation ℓ K Ω (fieldLisseTensor ℓ W H)) = 1 :=
    b.toLinearEquiv.finrank_eq.trans hrW
  refine exists_lisseIso_of_rank_scalar ℓ hf (hr.trans hTr.symm) (fun σ => (lam σ : E)) hV
    fun σ v => ?_
  apply b.toLinearEquiv.injective
  have he := LinearMap.congr_fun (b.isIntertwining' σ) v
  change b.toLinearEquiv (fieldMonodromy ℓ K Ω (fieldLisseTensor ℓ W H) σ v) =
    (ν σ : E) • fieldMonodromy ℓ K Ω W σ (b.toLinearEquiv v) at he
  refine he.trans ((congrArg (fun x => (ν σ : E) • x) (hW σ _)).trans ?_)
  refine (smul_smul _ _ _).trans ((congrArg (fun c : E => c • b.toLinearEquiv v) ?_).trans
    (map_smul b.toLinearEquiv _ v).symm)
  rw [hprod, Units.val_mul, mul_comm]

variable {L ΩL : Type u} [Field L] [Field ΩL] [Algebra L ΩL] [IsSepClosure L ΩL]

/-- The pullback along a map of fields of a lisse line realizing a character `ξ` is a line on
which the Galois group acts through `ξ` composed with the restriction. -/
theorem fieldMonodromy_upperStar_characterLine (j : K →+* L) (ι : Ω →+* ΩL)
    (hι : ∀ a, ι (algebraMap K Ω a) = algebraMap L ΩL (j a)) (res : Gal(ΩL/L) →* Gal(Ω/K))
    (hres : ∀ τ a, ι (res τ a) = τ (ι a)) (ξ : Gal(Ω/K) →* Eˣ)
    (U : LisseSheaf ℓ (Spec (.of K)))
    (a : FiniteRepresentation.Equiv (fieldMonodromyRepresentation ℓ K Ω U)
      (ladicCharacterLine ξ)) :
    Module.finrank E (fieldMonodromyRepresentation ℓ K Ω U) = 1 ∧
      Module.finrank E (fieldMonodromyRepresentation ℓ L ΩL
        (U.upperStar ℓ (Spec.map (CommRingCat.ofHom j)))) = 1 ∧
      ∀ σ v, fieldMonodromy ℓ L ΩL (U.upperStar ℓ (Spec.map (CommRingCat.ofHom j))) σ v =
        (ξ (res σ) : E) • v := by
  let b := (fieldMonodromyEquivRestrict ℓ j ι hι res hres U).symm.trans (a.restrict res)
  refine ⟨a.toLinearEquiv.finrank_eq.trans (finrank_ladicCharacterLine ξ),
    b.toLinearEquiv.finrank_eq.trans (finrank_ladicCharacterLine ξ), fun σ v => ?_⟩
  apply b.toLinearEquiv.injective
  exact (LinearMap.congr_fun (b.isIntertwining' σ) v).trans
    ((ladicCharacterLine_representation_apply ξ _ _).trans (map_smul b.toLinearEquiv _ v).symm)

end Field

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]

set_option hygiene false in
local notation "K" => endField k
set_option hygiene false in
local notation "Ω" => endGenericClosure k
set_option hygiene false in
local notation "G" => Gal(Ω/K)
set_option hygiene false in
local notation "E" => PadicAlgCl ℓ
set_option hygiene false in
local notation "Lisse" => LisseSheaf ℓ (puncturedEnd k FourierEnd.zero)
set_option hygiene false in
local notation "N" => (tameCharacterIndex k).val

omit [Fintype k] in
private theorem endConstants_subtype_algebraMap [Finite k] (a : k) :
    (endConstants k).subtype (algebraMap k (endConstants k) a) =
      algebraMap K Ω (((endRing k).subtype.comp (endConstantHom k)) a) :=
  rfl

omit [Fintype k] in
private theorem endConstants_subtype_constantsGalois (τ : G) (a : endConstants k) :
    (endConstants k).subtype (constantsGalois k τ a) = τ ((endConstants k).subtype a) :=
  rfl

/-- A continuous character of the Galois group of the constants is realized by a lisse line on
`Spec k`. -/
private theorem exists_constants_line (ξ : Gal(endConstants k/k) →* Eˣ) (hξ : Continuous ξ) :
    ∃ U : LisseSheaf ℓ (Spec (.of k)), Nonempty (FiniteRepresentation.Equiv
      (fieldMonodromyRepresentation ℓ k (endConstants k) U) (ladicCharacterLine ξ)) :=
  exists_fieldMonodromyRepresentation_equiv ℓ (fieldGaloisToAut_isHomeomorph k (endConstants k))
    (ladicCharacterLine ξ) (isLadicContinuous_ladicCharacterLine_of_continuous ℓ ξ hξ)

/-- The pullback to the punctured end of a lisse line on `Spec k` realizing `ξ` is a line on
which the Galois group acts through `ξ` on the constants. -/
private theorem constants_line_pullback (e : FourierEnd) (ξ : Gal(endConstants k/k) →* Eˣ)
    (U : LisseSheaf ℓ (Spec (.of k)))
    (a : FiniteRepresentation.Equiv (fieldMonodromyRepresentation ℓ k (endConstants k) U)
      (ladicCharacterLine ξ)) :
    Module.finrank E (fieldMonodromyRepresentation ℓ k (endConstants k) U) = 1 ∧
      Module.finrank E (fieldMonodromyRepresentation ℓ K Ω
        (U.upperStar ℓ (puncturedEndToBase k e))) = 1 ∧
      ∀ σ v, fieldMonodromy ℓ K Ω (U.upperStar ℓ (puncturedEndToBase k e)) σ v =
        (ξ (constantsGalois k σ) : E) • v :=
  fieldMonodromy_upperStar_characterLine ℓ ((endRing k).subtype.comp (endConstantHom k))
    (endConstants k).subtype (endConstants_subtype_algebraMap k) (constantsGalois k)
    (endConstants_subtype_constantsGalois k) ξ U a

omit [Fintype k] in
/-- The scalar character of a tame lisse line: continuous and trivial on wild inertia. -/
private theorem exists_tame_scalarCharacter (V : Lisse) (hV : IsTameEndLisse k ℓ V)
    (hr : Module.finrank E (fieldMonodromyRepresentation ℓ K Ω V) = 1) :
    ∃ lam : G →* Eˣ, Continuous lam ∧ (∀ g v, fieldMonodromy ℓ K Ω V g v = (lam g : E) • v) ∧
      ∀ g ∈ endWildInertia k, lam g = 1 := by
  obtain ⟨lam, hlamc, hlam⟩ := exists_fieldMonodromy_scalarCharacter ℓ
    (fieldGaloisToAut_isHomeomorph K Ω).continuous V hr
  exact ⟨lam, hlamc, hlam, fun g hg => fieldMonodromy_scalarCharacter_eq_one ℓ hr hlam (hV g hg)⟩

theorem tameCharacterIndex_neZero : NeZero N := ⟨(tameCharacterIndex k).2.1.ne'⟩

attribute [local instance] tameCharacterIndex_neZero

/-- The Kummer line of `χ` is a line on which `σ` acts by `χ₀` of the root multiplier. -/
private theorem endKummerSheaf_scalar (e : FourierEnd) (ϖ : Ω)
    (hϖ : ϖ ^ N = algebraMap K Ω ((endUniformizer k FourierEnd.zero : endRing k) : K))
    (χ₀ : kˣ →* Eˣ) {z : kˣ} (hζ : IsPrimitiveRoot (z : k) N) (χ : AddChar (ZMod N) E)
    (hχ : ∀ a : ZMod N, χ (-a) = (χ₀ (z ^ a.val) : E))
    (hz : ∀ u : kˣ, ∃ a : ZMod N, u = z ^ a.val) :
    Module.finrank E (fieldMonodromyRepresentation ℓ K Ω (endKummerSheaf k ℓ N hζ e χ)) = 1 ∧
      ∀ σ v, fieldMonodromy ℓ K Ω (endKummerSheaf k ℓ N hζ e χ) σ v =
        (χ₀ (endRootMultiplier k ϖ hϖ σ) : E) • v := by
  have hϖe : ϖ ^ N = algebraMap K Ω ((endUniformizer k e : endRing k) : K) := hϖ
  obtain ⟨hrK, hK⟩ := fieldMonodromy_endKummerSheaf_of_root k ℓ N hζ e χ ϖ hϖe
  refine ⟨hrK, fun σ v => ?_⟩
  obtain ⟨a, ha⟩ := hz (endRootMultiplier k ϖ hϖ σ)
  have hσ : σ ϖ = algebraMap K Ω (((endRing k).subtype.comp (endConstantHom k))
      ((z : k) ^ a.val)) * ϖ := by
    have h : σ ϖ = algebraMap K Ω (((endRing k).subtype.comp (endConstantHom k))
        (endRootMultiplier k ϖ hϖ σ : k)) * ϖ := endRootMultiplier_apply k ϖ hϖ σ
    rw [h, ha, Units.val_pow_eq_pow_val]
  rw [ha, ← hχ a]
  exact LinearMap.congr_fun (hK σ a hσ) v

/-- If the Kummer character is trivial, the unit line has the scalar character of the root
multiplier. -/
private theorem unit_scalar_of_kummer_trivial (ϖ : Ω)
    (hϖ : ϖ ^ N = algebraMap K Ω ((endUniformizer k FourierEnd.zero : endRing k) : K))
    (χ₀ : kˣ →* Eˣ) {z : kˣ} {χ : AddChar (ZMod N) E}
    (hχ : ∀ a : ZMod N, χ (-a) = (χ₀ (z ^ a.val) : E))
    (hz : ∀ u : kˣ, ∃ a : ZMod N, u = z ^ a.val) (hc : χ = 1) :
    ∀ σ v, fieldMonodromy ℓ K Ω (LisseSheaf.unit ℓ) σ v =
      ((χ₀.comp (endRootMultiplier k ϖ hϖ)) σ : E) • v := fun σ v =>
  ((fieldMonodromy_unit ℓ K Ω).2 σ v).trans (by
    rw [MonoidHom.comp_apply, eq_one_of_kummerParameter ℓ χ₀ hχ hz hc, Units.val_one, one_smul])

/-- After separating the arithmetic line, a tame lisse line is either constant or
given by a nontrivial Kummer character of the uniformizer. -/
def TameLisseLineDecompositionStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
    (e : FourierEnd) (V : LisseSheaf ℓ (puncturedEnd k .zero)),
    IsTameEndLisse k ℓ V →
    Module.finrank (PadicAlgCl ℓ)
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) V) = 1 →
    ∃ U : LisseSheaf ℓ (Spec (.of k)),
      Module.finrank (PadicAlgCl ℓ) (fieldMonodromyRepresentation ℓ k (endConstants k) U) = 1 ∧
      let Ue := U.upperStar ℓ (puncturedEndToBase k e)
      Nonempty (V ≅ fieldLisseTensor ℓ (LisseSheaf.unit ℓ) Ue) ∨
        ∃ (n : ℕ) (_ : NeZero n) (ζ₀ : k) (hζ₀ : IsPrimitiveRoot ζ₀ n)
          (χ : AddChar (ZMod n) (PadicAlgCl ℓ)), χ ≠ 1 ∧
          Nonempty (V ≅ fieldLisseTensor ℓ (endKummerSheaf k ℓ n hζ₀ e χ) Ue)

/-- The Kummer character decomposition on the punctured end trait. The proof is written with
`Exists.elim` so that no case analysis is performed against the large existential goal. -/
theorem tameLisseLineDecomposition : TameLisseLineDecompositionStatement.{u} :=
  fun k _ _ ℓ _ e V hV hr =>
  have hf := (fieldGaloisToAut_isHomeomorph (endField k) (endGenericClosure k)).surjective
  (exists_tame_scalarCharacter k ℓ V hV hr).elim fun lam hl =>
  (tameEndCharacterDecomposition k (PadicAlgCl ℓ)ˣ lam hl.1 hl.2.2).elim fun ϖ h₁ =>
  h₁.elim fun hϖ h₂ => h₂.elim fun χ₀ h₃ => h₃.elim fun ξ h₄ =>
  (exists_constants_line k ℓ ξ h₄.1).elim fun U hU => hU.elim fun a =>
  have hUl := constants_line_pullback k ℓ e ξ U a
  (exists_kummerParameter ℓ (n := (tameCharacterIndex k).val) ((Nat.card_units k).trans rfl)
    χ₀).elim fun z h₅ => h₅.elim fun χ h₆ =>
  ⟨U, hUl.1, (em (χ = 1)).elim
    (fun hc => Or.inl (nonempty_iso_fieldLisseTensor ℓ hf V _ _ lam
      (χ₀.comp (endRootMultiplier k ϖ hϖ)) (ξ.comp (constantsGalois k)) h₄.2 hr hl.2.1
      (fieldMonodromy_unit ℓ (endField k) (endGenericClosure k)).1
      (unit_scalar_of_kummer_trivial k ℓ ϖ hϖ χ₀ h₆.2.1 h₆.2.2 hc) hUl.2.1 hUl.2.2))
    (fun hc => Or.inr ⟨(tameCharacterIndex k).val, inferInstance, (z : k), h₆.1, χ, hc,
      nonempty_iso_fieldLisseTensor ℓ hf V _ _ lam (χ₀.comp (endRootMultiplier k ϖ hϖ))
        (ξ.comp (constantsGalois k)) h₄.2 hr hl.2.1
        (endKummerSheaf_scalar k ℓ e ϖ hϖ χ₀ h₆.1 χ h₆.2.1 h₆.2.2).1
        (endKummerSheaf_scalar k ℓ e ϖ hϖ χ₀ h₆.1 χ h₆.2.1 h₆.2.2).2 hUl.2.1 hUl.2.2⟩)⟩

end Langlands.Henniart.Laumon
