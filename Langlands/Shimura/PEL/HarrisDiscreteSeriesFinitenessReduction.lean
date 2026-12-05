import Langlands.Shimura.PEL.HarrisDiscreteSeriesPacketReduction

/-! # Finiteness of the Harris discrete series from three `(𝔤, K_∞)`-module inputs

This file states three propositions about the Harris pair `(𝔤, K_∞)` and the
representations `RealRepresentation D C`, and proves that together they imply
`HarrisDiscreteSeriesFinitenessStatement`:

* `HarrisGKFinitenessStatement`: for every scalar character `κ` of the centre of
  `U(𝔤)`, finitely many irreducible admissible `(𝔤, K_∞)`-modules represent, up to
  isomorphism, every irreducible admissible `(𝔤, K_∞)`-module on whose centre of `U(𝔤)`
  acts through `κ` (Harish-Chandra's finiteness theorem; Wallach, *Real reductive
  groups I*, 1988, Theorem 5.5.6).
* `HarrisGKSubmoduleStatement`: the `K_∞`-finite vectors of a representation unitary
  on `|ν| = 1` with a central character contain an irreducible admissible
  `(𝔤, K_∞)`-submodule.
* `HarrisGKDeterminationStatement`: two representations unitary on `|ν| = 1` with the
  same central character whose `K_∞`-finite vectors contain the same irreducible
  `(𝔤, K_∞)`-module are equivalent, or equivalent after twisting by the sign of the
  multiplier `ν` (Harish-Chandra's theorem that infinitesimally equivalent irreducible
  unitary representations are unitarily equivalent: Wallach, *Real reductive groups I*,
  Theorem 3.4.11; Knapp–Vogan 1995, Theorem 0.6(b); together with Clifford theory for
  the subgroup `ν > 0`, which has index at most two).

The sign twist is needed because `K_∞`, which preserves the positive definite form
`ψ(x, h₀(i) y)` up to the factor `ν`, lies in `ν > 0`, while `G(ℝ)` can contain
elements with `ν < 0` (for `E = ℚ`, `n = 2` and signature `(1,1)`); a representation and
its twist by `sign ν` then have the same `(𝔤, K_∞)`-module.

The reduction (`harrisDiscreteSeriesFinitenessReduction`, proving
`HarrisDiscreteSeriesFinitenessReductionStatement`) runs as follows. All packet
members share one infinitesimal character `κ`, read off from the contragredient
coefficient, whose space is nonzero by irreducibility of the coefficient. For each
packet member the submodule input gives an irreducible admissible `(𝔤, K_∞)`-module
inside its `K_∞`-finite vectors, which has infinitesimal character `κ`
(`lift_intertwines`), hence is isomorphic to one of finitely many modules `V i`.
For each index `i` two packet members containing `V i` are chosen, the second one
inequivalent to the first if possible; by the determination input and
`isEquivalent_of_twist_of_twist`, every packet member containing `V i` is equivalent
to one of the two. This file does not prove the three input propositions. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.Archimedean
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

attribute [local instance 100] LieRing.ofAssociativeRing

section Envelope

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {M V : Type*}
  [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V]

/-- A linear map intertwining two Lie algebra actions intertwines their extensions to
the universal enveloping algebra. -/
theorem lift_intertwines (πM : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ M) (πV : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V)
    (f : M →ₗ[ℂ] V) (hf : ∀ X m, f (πM X m) = πV X (f m))
    (z : UniversalEnvelopingAlgebra ℂ 𝔤) (m : M) :
    f (UniversalEnvelopingAlgebra.lift ℂ πM z m) =
      UniversalEnvelopingAlgebra.lift ℂ πV z (f m) := by
  let S : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ 𝔤) :=
    { carrier := {z | ∀ m, f (UniversalEnvelopingAlgebra.lift ℂ πM z m) =
        UniversalEnvelopingAlgebra.lift ℂ πV z (f m)}
      mul_mem' := by
        intro x y hx hy m
        simp only [Set.mem_ofPred_eq] at hx hy
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hx, hy]
      add_mem' := by
        intro x y hx hy m
        simp only [Set.mem_ofPred_eq] at hx hy
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hx, hy]
      algebraMap_mem' := by
        intro c m
        rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
          Module.algebraMap_end_apply, map_smul] }
  have hι (X : 𝔤) : UniversalEnvelopingAlgebra.ι ℂ X ∈ S := by
    intro m
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
    exact hf X m
  let ιS : 𝔤 →ₗ⁅ℂ⁆ S :=
    { toFun := fun X => ⟨UniversalEnvelopingAlgebra.ι ℂ X, hι X⟩
      map_add' := fun X Y => Subtype.ext (map_add _ X Y)
      map_smul' := fun c X => Subtype.ext (map_smul _ c X)
      map_lie' := fun {X Y} => Subtype.ext (by
        simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, Subalgebra.coe_sub,
          Subalgebra.coe_mul]) }
  have hid : S.val.comp (UniversalEnvelopingAlgebra.lift ℂ ιS) = AlgHom.id ℂ _ := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change S.val (UniversalEnvelopingAlgebra.lift ℂ ιS (UniversalEnvelopingAlgebra.ι ℂ X)) =
      UniversalEnvelopingAlgebra.ι ℂ X
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  have hz : z ∈ S := by
    have h := congrArg (fun φ => φ z) hid
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at h
    rw [← h]
    exact (UniversalEnvelopingAlgebra.lift ℂ ιS z).2
  exact hz m

end Envelope

/-- On a nonzero space the scalar endomorphisms `a • 1` determine `a`. -/
theorem eq_of_smul_one_eq_smul_one {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    {a b : ℂ} (h : (a • 1 : Module.End ℂ V) = b • 1) : a = b := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have hab : a • x = b • x := by
    simpa only [LinearMap.smul_apply, Module.End.one_apply] using LinearMap.congr_fun h x
  have h0 : (a - b) • x = 0 := by rw [sub_smul, hab, sub_self]
  rcases smul_eq_zero.mp h0 with h1 | h1
  · exact sub_eq_zero.mp h1
  · exact absurd h1 hx

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "K∞" => D.archimedeanCentralizer C
local notation "𝔤" => D.complexLieAlgebra

/-- The sign of the multiplier `ν(g)` of a real point, as a complex number. -/
def multiplierSign (g : G) : ℂ :=
  if 0 < ((multiplier σ g : ℝˣ) : ℝ) then 1 else -1

omit [IsScalarTower E F A] in
theorem multiplierSign_ne_zero (g : G) : multiplierSign D g ≠ 0 := by
  unfold multiplierSign
  split_ifs <;> norm_num

/-- **Harish-Chandra finiteness for the Harris pair.** For every scalar character `κ` of
the centre of `U(𝔤)` there are finitely many `(𝔤, K_∞)`-modules `V i` such that every
irreducible admissible `(𝔤, K_∞)`-module on which each central element `z` acts by
`κ z` is isomorphic, compatibly with `K_∞` and `𝔤`, to some `V i` (Harish-Chandra's
finiteness theorem; Wallach, *Real reductive groups I*, 1988, Theorem 5.5.6). -/
def HarrisGKFinitenessStatement : Prop :=
  ∀ κ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ 𝔤) → ℂ,
    ∃ (m : ℕ) (V : Fin m → Type h) (_ : ∀ i, AddCommGroup (V i)) (_ : ∀ i, Module ℂ (V i))
      (ρV : ∀ i, Representation ℂ K∞ (V i)) (πV : ∀ i, 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ (V i)),
      (∀ i, (D.archimedeanPair C).IsGKModule (ρV i) (πV i) ∧
        IsIrreducibleGKModule (ρV i) (πV i) ∧ IsAdmissibleGKModule (ρV i)) ∧
      ∀ (M : Type h) [AddCommGroup M] [Module ℂ M] (ρM : Representation ℂ K∞ M)
        (πM : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ M),
        (D.archimedeanPair C).IsGKModule ρM πM → IsIrreducibleGKModule ρM πM →
        IsAdmissibleGKModule ρM →
        (∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ 𝔤),
          UniversalEnvelopingAlgebra.lift ℂ πM z = κ z • 1) →
        ∃ (i : Fin m) (e : M ≃ₗ[ℂ] V i), (∀ k x, e (ρM k x) = ρV i k (e x)) ∧
          ∀ X x, e (πM X x) = πV i X (e x)

/-- **Irreducible `(𝔤, K_∞)`-submodules.** The `K_∞`-finite vectors of a representation
unitary on `|ν| = 1` with a central character contain an irreducible admissible
`(𝔤, K_∞)`-module: there is one with an injective linear map into the `K_∞`-finite
vectors intertwining `K_∞` and `𝔤`. -/
def HarrisGKSubmoduleStatement : Prop :=
  ∀ P : RealRepresentation.{u,v,w,h} D C, P.IsUnitaryOnNormOne →
    ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ P.linearAction χ →
    ∃ (M : Type h) (_ : AddCommGroup M) (_ : Module ℂ M) (ρM : Representation ℂ K∞ M)
      (πM : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ M),
      (D.archimedeanPair C).IsGKModule ρM πM ∧ IsIrreducibleGKModule ρM πM ∧
      IsAdmissibleGKModule ρM ∧
      ∃ f : M →ₗ[ℂ] P.finitePart.toSubmodule, Function.Injective f ∧
        (∀ k x, f (ρM k x) = P.compactAction k (f x)) ∧ ∀ X x, f (πM X x) = P.lie X (f x)

/-- **Determination by a `(𝔤, K_∞)`-submodule.** Two representations unitary on
`|ν| = 1` with the same central character, whose `K_∞`-finite vectors contain the same
irreducible `(𝔤, K_∞)`-module, are equivalent, or equivalent after twisting the second
by the sign of the multiplier (Harish-Chandra's theorem that infinitesimally equivalent
irreducible unitary representations are unitarily equivalent: Wallach, *Real reductive
groups I*, Theorem 3.4.11; Knapp–Vogan 1995, Theorem 0.6(b); with Clifford theory for
the subgroup `ν > 0`). -/
def HarrisGKDeterminationStatement : Prop :=
  ∀ P Q : RealRepresentation.{u,v,w,h} D C, P.IsUnitaryOnNormOne → Q.IsUnitaryOnNormOne →
    ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ P.linearAction χ →
    HasCentralCharacter σ Q.linearAction χ →
    ∀ (M : Type h) [AddCommGroup M] [Module ℂ M] (ρM : Representation ℂ K∞ M)
      (πM : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ M),
      (D.archimedeanPair C).IsGKModule ρM πM → IsIrreducibleGKModule ρM πM →
      ∀ f : M →ₗ[ℂ] P.finitePart.toSubmodule, Function.Injective f →
      (∀ k x, f (ρM k x) = P.compactAction k (f x)) → (∀ X x, f (πM X x) = P.lie X (f x)) →
      ∀ f' : M →ₗ[ℂ] Q.finitePart.toSubmodule, Function.Injective f' →
      (∀ k x, f' (ρM k x) = Q.compactAction k (f' x)) →
      (∀ X x, f' (πM X x) = Q.lie X (f' x)) →
      P.IsEquivalent Q ∨
        ∃ e : P.Space ≃L[ℂ] Q.Space, ∀ g x,
          e (P.action g x) = multiplierSign D g • Q.action g (e x)

variable {D C}

/-- Two representations equivalent to a third after the same twist by the sign of the
multiplier are equivalent. -/
theorem isEquivalent_of_twist_of_twist {P Q R : RealRepresentation.{u,v,w,h} D C}
    (hP : ∃ e : P.Space ≃L[ℂ] R.Space, ∀ g x,
      e (P.action g x) = multiplierSign D g • R.action g (e x))
    (hQ : ∃ e : Q.Space ≃L[ℂ] R.Space, ∀ g x,
      e (Q.action g x) = multiplierSign D g • R.action g (e x)) :
    P.IsEquivalent Q := by
  obtain ⟨e₁, he₁⟩ := hP
  obtain ⟨e₂, he₂⟩ := hQ
  refine ⟨e₁.trans e₂.symm, fun g x => ?_⟩
  have hs := multiplierSign_ne_zero D g
  apply e₂.injective
  simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [he₁, he₂, ContinuousLinearEquiv.apply_symm_apply]

variable (D C)
variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

omit [IsScalarTower E F A] in
/-- The space of an irreducible coefficient is nonzero. -/
theorem nontrivial_of_isIrreducibleCoefficient (hρ : IsIrreducibleCoefficient D ρ) :
    Nontrivial (ℂ ⊗[L] W) := by
  by_contra hV
  rw [not_nontrivial_iff_subsingleton] at hV
  have hsub : Subsingleton (Subrepresentation
      (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (ρ.act ℂ))) :=
    ⟨fun S T => Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)⟩
  exact (hρ.toNontrivial).exists_pair_ne.elim fun S hS => hS.elim fun T hST =>
    hST (Subsingleton.elim S T)

/-- The finiteness, submodule and determination inputs for `(𝔤, K_∞)`-modules together
imply finiteness of the discrete series at the dual infinitesimal character. -/
def HarrisDiscreteSeriesFinitenessReductionStatement [FiniteDimensional L W] : Prop :=
  HarrisGKFinitenessStatement.{u,v,w,h} D C →
  HarrisGKSubmoduleStatement.{u,v,w,h} D C →
  HarrisGKDeterminationStatement.{u,v,w,h} D C →
  HarrisDiscreteSeriesFinitenessStatement.{u,v,w,a,h} D C ρ

theorem harrisDiscreteSeriesFinitenessReduction [FiniteDimensional L W] :
    HarrisDiscreteSeriesFinitenessReductionStatement.{u,v,w,a,h} D C ρ := by
  classical
  intro hFin hSub hDet hρ χ _ μ _
  -- Without packet members the empty family works.
  by_cases hne : ∃ P₀ : RealRepresentation.{u,v,w,h} D C, IsPacketMember D C ρ μ χ P₀
  swap
  · exact ⟨0, Fin.elim0, fun P hP => absurd ⟨P, hP⟩ hne⟩
  obtain ⟨P₀, hP₀⟩ := hne
  -- The common infinitesimal character, read off from one packet member.
  have hW := nontrivial_of_isIrreducibleCoefficient D ρ hρ
  let κ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ 𝔤) → ℂ :=
    fun z => Classical.choose (hP₀.2.2 z)
  have hκ (P : RealRepresentation.{u,v,w,h} D C) (hP : IsPacketMember D C ρ μ χ P)
      (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ 𝔤)) :
      UniversalEnvelopingAlgebra.lift ℂ P.lie z = κ z • 1 := by
    obtain ⟨c, hc, hPc⟩ := hP.2.2 z
    obtain ⟨hc₀, -⟩ := Classical.choose_spec (hP₀.2.2 z)
    rw [hPc, eq_of_smul_one_eq_smul_one (hc.symm.trans hc₀)]
  obtain ⟨m, V, _, _, ρV, πV, hVirr, hV⟩ := hFin κ
  -- The packet members containing `V i`.
  let contains (i : Fin m) (P : RealRepresentation.{u,v,w,h} D C) : Prop :=
    IsPacketMember D C ρ μ χ P ∧ ∃ f : V i →ₗ[ℂ] P.finitePart.toSubmodule,
      Function.Injective f ∧ (∀ k x, f (ρV i k x) = P.compactAction k (f x)) ∧
        ∀ X x, f (πV i X x) = P.lie X (f x)
  -- Every packet member contains some `V i`.
  have hcover (P : RealRepresentation.{u,v,w,h} D C) (hP : IsPacketMember D C ρ μ χ P) :
      ∃ i, contains i P := by
    obtain ⟨M, _, _, ρM, πM, hgk, hirr, hadm, f, hf, hfk, hfX⟩ :=
      hSub P hP.1.1 χ⁻¹ hP.2.1
    have hM (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ 𝔤)) :
        UniversalEnvelopingAlgebra.lift ℂ πM z = κ z • 1 := by
      apply LinearMap.ext
      intro x
      apply hf
      rw [lift_intertwines πM P.lie f hfX, hκ P hP]
      simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul]
    obtain ⟨i, e, hek, heX⟩ := hV M ρM πM hgk hirr hadm hM
    refine ⟨i, hP, f.comp e.symm.toLinearMap, hf.comp e.symm.injective, ?_, ?_⟩
    · intro k x
      obtain ⟨y, rfl⟩ := e.surjective x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hek, LinearEquiv.symm_apply_apply,
        hfk]
    · intro X x
      obtain ⟨y, rfl⟩ := e.surjective x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← heX, LinearEquiv.symm_apply_apply,
        hfX]
  -- Two packet members containing the same `V i` are equivalent up to the sign twist.
  have hdet (i : Fin m) (P Q : RealRepresentation.{u,v,w,h} D C) (hP : contains i P)
      (hQ : contains i Q) :
      P.IsEquivalent Q ∨ ∃ e : P.Space ≃L[ℂ] Q.Space, ∀ g x,
        e (P.action g x) = multiplierSign D g • Q.action g (e x) := by
    obtain ⟨hPm, f, hf, hfk, hfX⟩ := hP
    obtain ⟨hQm, f', hf', hf'k, hf'X⟩ := hQ
    exact hDet P Q hPm.1.1 hQm.1.1 χ⁻¹ hPm.2.1 hQm.2.1 (V i) (ρV i) (πV i)
      (hVirr i).1 (hVirr i).2.1 f hf hfk hfX f' hf' hf'k hf'X
  -- For each `i`, a packet member containing `V i`, and an inequivalent one if possible.
  let Q₁ : Fin m → RealRepresentation.{u,v,w,h} D C := fun i =>
    if h : ∃ P, contains i P then Classical.choose h else P₀
  let Q₂ : Fin m → RealRepresentation.{u,v,w,h} D C := fun i =>
    if h : ∃ P, contains i P ∧ ¬ P.IsEquivalent (Q₁ i) then Classical.choose h else P₀
  refine ⟨m + m, Fin.append Q₁ Q₂, fun P hP => ?_⟩
  obtain ⟨i, hi⟩ := hcover P hP
  have h₁ : ∃ P, contains i P := ⟨P, hi⟩
  have hQ₁ : contains i (Q₁ i) := by
    rw [show Q₁ i = Classical.choose h₁ from dite_eq_left h₁]
    exact Classical.choose_spec h₁
  by_cases hPQ : P.IsEquivalent (Q₁ i)
  · exact ⟨Fin.castAdd m i, by rw [Fin.append_left]; exact hPQ⟩
  · have h₂ : ∃ P, contains i P ∧ ¬ P.IsEquivalent (Q₁ i) := ⟨P, hi, hPQ⟩
    have hQ₂ : contains i (Q₂ i) ∧ ¬ (Q₂ i).IsEquivalent (Q₁ i) := by
      rw [show Q₂ i = Classical.choose h₂ from dite_eq_left h₂]
      exact Classical.choose_spec h₂
    refine ⟨Fin.natAdd m i, ?_⟩
    rw [Fin.append_right]
    exact isEquivalent_of_twist_of_twist ((hdet i P (Q₁ i) hi hQ₁).resolve_left hPQ)
      ((hdet i (Q₂ i) (Q₁ i) hQ₂.1 hQ₁).resolve_left hQ₂.2)

end Langlands.Shimura.KottwitzReal
