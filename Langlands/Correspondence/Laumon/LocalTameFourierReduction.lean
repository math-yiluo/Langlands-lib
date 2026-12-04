import Langlands.Correspondence.Laumon.LocalTameFourierDevissage
import Langlands.Correspondence.Laumon.EndWildInertiaFinite
import Langlands.Correspondence.Laumon.CanonicalExtensionBaseChange
import Langlands.Correspondence.Laumon.FourierLocalRankReduction
import Langlands.Correspondence.Laumon.InfinityMonodromyBaseChange

/-!
# Reduction of the tame local Fourier theorem to lines

Extend the constants to find a rank-one tame subobject, use exactness to reduce the rank,
and descend the resulting rank, tameness and vanishing tests through the stalk comparisons.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

local notation "η[" k "]" => puncturedEnd k FourierEnd.zero
local notation "G[" k "]" => Gal(endGenericClosure k/endField k)
local notation "W[" k "]" => endWildInertia k
local notation "Lisse[" k "," ℓ "]" => ProEtale.LisseSheaf ℓ (puncturedEnd k FourierEnd.zero)

section Generic

/-- An equivalence from a restricted representation carries the vectors fixed by `φ h` to vectors
fixed by `h`. -/
theorem equiv_restrict_apply_eq_self {K G H : Type*} [Field K] [Monoid G] [Monoid H]
    {φ : H →* G} {A : FiniteRepresentation K G} {B : FiniteRepresentation K H}
    (e : FiniteRepresentation.Equiv (FiniteRepresentation.restrict φ A) B) (h : H)
    (hA : ∀ v, A.representation (φ h) v = v) (x : B) : B.representation h x = x := by
  obtain ⟨v, rfl⟩ := e.toLinearEquiv.surjective x
  exact (LinearMap.congr_fun (e.isIntertwining' h) v).symm.trans
    (congrArg e.toLinearEquiv (hA v))

/-- The field monodromy representation acts by `fieldMonodromy`. -/
theorem fieldMonodromyRepresentation_apply (ℓ : ℕ) [Fact ℓ.Prime] {K Ω : Type u} [Field K]
    [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] (G : ProEtale.LisseSheaf ℓ (Spec (.of K)))
    (g : Gal(Ω/K)) (v : ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint K Ω) G) :
    (fieldMonodromyRepresentation ℓ K Ω G).representation g v = fieldMonodromy ℓ K Ω G g v := by
  unfold fieldMonodromyRepresentation
  rfl

/-- A module equivariantly isomorphic to another is finite when the other is, has the same rank,
and its endomorphism `ρ g` is the identity when `ρ' g` is. -/
theorem IsEquivariantlyIsomorphic.descend {R : Type*} [Ring R] {G : Type*}
    {M N : ModuleCat.{u + 1} R} {ρ : G → (M ⟶ M)} {ρ' : G → (N ⟶ N)}
    (h : IsEquivariantlyIsomorphic ρ ρ') :
    (Module.Finite R N → Module.Finite R M) ∧ Module.finrank R M = Module.finrank R N ∧
      ∀ g, ρ' g = 𝟙 N → ρ g = 𝟙 M := by
  obtain ⟨e, he⟩ := h
  refine ⟨fun _ => Module.Finite.equiv e.toLinearEquiv.symm, e.toLinearEquiv.finrank_eq,
    fun g hg => (cancel_mono e.hom).mp ?_⟩
  rw [he g, hg, Category.comp_id, Category.id_comp]

end Generic

section Extension

variable (k k₁ : Type u) [Field k] [Field k₁] [Algebra k k₁] (ℓ : ℕ) [Fact ℓ.Prime]

/-- Pull back a lisse end sheaf through the coefficientwise map of end fields. -/
abbrev endLisseConstantExtension (V : Lisse[k, ℓ]) : Lisse[k₁, ℓ] :=
  V.upperStar ℓ (Spec.map (CommRingCat.ofHom (endFieldMap k k₁)))

/-- Restriction along the fixed embedding of separable closures for the constant extension. -/
abbrev endConstantExtensionRes : G[k₁] →* G[k] :=
  galoisRestrictAlong (endFieldMap k k₁) (endClosureMap k k₁) (sepClosureMap_algebraMap _)

/-- Restriction is compatible with the fixed embedding of separable closures. -/
theorem endClosureMap_endConstantExtensionRes (σ : G[k₁]) (x : endGenericClosure k) :
    endClosureMap k k₁ (endConstantExtensionRes k k₁ σ x) = σ (endClosureMap k k₁ x) :=
  galoisRestrictAlong_apply (endFieldMap k k₁) (endClosureMap k k₁) (sepClosureMap_algebraMap _) σ x

variable {k k₁}

/-- The monodromy of the constant extension is the restriction of the monodromy of the input. -/
def endLisseConstantExtensionEquiv (V : Lisse[k, ℓ]) :
    FiniteRepresentation.Equiv
      ((fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) V).restrict
        (endConstantExtensionRes k k₁))
      (fieldMonodromyRepresentation ℓ (endField k₁) (endGenericClosure k₁)
        (endLisseConstantExtension k k₁ ℓ V)) :=
  fieldMonodromyEquivRestrict ℓ (endFieldMap k k₁) (endClosureMap k k₁)
    (sepClosureMap_algebraMap _) (endConstantExtensionRes k k₁)
    (endClosureMap_endConstantExtensionRes k k₁) V

/-- Constant extension preserves the geometric rank. -/
theorem endLisseRank_constantExtension (V : Lisse[k, ℓ]) :
    endLisseRank ℓ (endLisseConstantExtension k k₁ ℓ V) = endLisseRank ℓ V :=
  (endLisseConstantExtensionEquiv (k₁ := k₁) ℓ V).toLinearEquiv.finrank_eq.symm

/-- The constant extension of a tame lisse sheaf is tame. -/
theorem isTameEndLisse_constantExtension (V : Lisse[k, ℓ]) (hV : IsTameEndLisse k ℓ V) :
    IsTameEndLisse k₁ ℓ (endLisseConstantExtension k k₁ ℓ V) := fun σ hσ x =>
  (fieldMonodromyRepresentation_apply ℓ _ σ x).symm.trans
    (equiv_restrict_apply_eq_self (endLisseConstantExtensionEquiv (k₁ := k₁) ℓ V) σ
      (fun w => (fieldMonodromyRepresentation_apply ℓ V (endConstantExtensionRes k k₁ σ) w).trans
        (hV _ (mem_endWildInertia_of_comp k k₁ _ _
          (endClosureMap_endConstantExtensionRes k k₁ σ) hσ) w)) x)

end Extension

/-- After a finite extension of constants, a nonzero tame lisse input has a rank-one tame
subobject with tame lisse quotient. -/
def TameLisseLineAfterConstantExtensionStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (V : Lisse[k, ℓ]), IsTameEndLisse k ℓ V → 0 < endLisseRank ℓ V →
    ∃ (k₁ : Type u) (_ : Field k₁) (_ : Fintype k₁) (_ : Algebra k k₁)
      (A C : Lisse[k₁, ℓ]),
      IsTameEndLisse k₁ ℓ A ∧ IsTameEndLisse k₁ ℓ C ∧ endLisseRank ℓ A = 1 ∧
      ∃ (f : A.obj ⟶ (endLisseConstantExtension k k₁ ℓ V).obj)
        (g : (endLisseConstantExtension k k₁ ℓ V).obj ⟶ C.obj) (hfg : f ≫ g = 0),
        (ShortComplex.mk f g hfg).ShortExact

/-- Over a finite extension of constants the local Fourier stalk is preserved, with character
pulled back by trace and arithmetic action restricted along the embedding of Galois groups.
The restriction map covers the original wild inertia. -/
def TameLocalFourierConstantExtensionStatement : Prop :=
  ∀ (k k₁ : Type u) [Field k] [Fintype k] [Field k₁] [Fintype k₁] [Algebra k k₁]
    (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] [Fact (ringChar k₁ ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 → ∀ (φ : LocalFourierPhase) (S : LocalFourierSystem k)
    (V : Lisse[k, ℓ]), IsTameEndLisse k ℓ V →
    Set.SurjOn (endConstantExtensionRes k k₁) W[k₁] W[k] ∧
      ∃ S₁ : LocalFourierSystem k₁, IsEquivariantlyIsomorphic
        (fun τ => localFourierStalkAction ℓ ψ φ S (localFourierInput ℓ V)
          (endConstantExtensionRes k k₁ τ))
        (localFourierStalkAction ℓ (traceCharacter k ψ k₁) φ S₁
          (localFourierInput ℓ (endLisseConstantExtension k k₁ ℓ V)))

/-- The three local Fourier stalks of a tame lisse line have the prescribed ranks and are tame. -/
def TameLocalFourierLineStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 → ∀ (φ : LocalFourierPhase) (S : LocalFourierSystem k)
    (V : Lisse[k, ℓ]), IsTameEndLisse k ℓ V → endLisseRank ℓ V = 1 →
    HasTameLocalFourierStalk ℓ ψ φ S V

/-- The local Fourier stalks of tame lisse inputs admit continuous finite models. -/
def TameLocalFourierContinuousStalkStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 → ∀ (φ : LocalFourierPhase) (S : LocalFourierSystem k)
    (V : Lisse[k, ℓ]), IsTameEndLisse k ℓ V →
    IsContinuousFiniteModelStalk ℓ (localFourierStalk ℓ ψ φ (localFourierInput ℓ V))
      (localFourierStalkAction ℓ ψ φ S (localFourierInput ℓ V))

section Descent

variable {k k₁ : Type u} [Field k] [Fintype k] [Field k₁] [Fintype k₁] [Algebra k k₁]
  (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] [Fact (ringChar k₁ ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase)
  (S : LocalFourierSystem k) (S₁ : LocalFourierSystem k₁) (V : Lisse[k, ℓ])

set_option maxHeartbeats 300000 in
/-- The Fourier stalk comparison descends finiteness, rank and tameness from extended
constants. The comparison on input ranks uses geometric field monodromy. -/
theorem hasTameLocalFourierStalk_of_constantExtension
    (hres : Set.SurjOn (endConstantExtensionRes k k₁) W[k₁] W[k])
    (hiso : IsEquivariantlyIsomorphic
      (fun τ => localFourierStalkAction ℓ ψ φ S (localFourierInput ℓ V)
        (endConstantExtensionRes k k₁ τ))
      (localFourierStalkAction ℓ (traceCharacter k ψ k₁) φ S₁
        (localFourierInput ℓ (endLisseConstantExtension k k₁ ℓ V))))
    (h : HasTameLocalFourierStalk ℓ (traceCharacter k ψ k₁) φ S₁
      (endLisseConstantExtension k k₁ ℓ V)) :
    HasTameLocalFourierStalk ℓ ψ φ S V := by
  obtain ⟨hF, hR, hT⟩ := IsEquivariantlyIsomorphic.descend hiso
  refine ⟨hF h.1, hR.trans (h.2.1.trans (congrArg (tameFourierRank φ)
    (endLisseRank_constantExtension (k₁ := k₁) ℓ V))), fun σ hσ => ?_⟩
  obtain ⟨τ, hτ, rfl⟩ := hres hσ
  exact hT τ (h.2.2 τ hτ)

end Descent

/-- The hypotheses used for dévissage of the three tame local Fourier functors. -/
def TameLocalFourierDevissageStatement : Prop :=
  TameLocalFourierStalkExactness.{u} → TameLocalFourierContinuousStalkStatement.{u} →
    TameLisseLineAfterConstantExtensionStatement.{u} → TameLocalFourierConstantExtensionStatement.{u} →
    TameLocalFourierLineStatement.{u} → LocalFourierTameVanishingStatement.{u}

set_option maxHeartbeats 800000 in
/-- The rank, tameness and vanishing theorem reduces to tame lines using exactness, finite
continuous models, and constant extension. -/
theorem tameLocalFourierDevissage : TameLocalFourierDevissageStatement.{u} := by
  intro hExact hCont hFiltration hBase hLine
  have hall : ∀ n : ℕ,
      ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
        (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 → ∀ (φ : LocalFourierPhase)
        (S : LocalFourierSystem k) (V : Lisse[k, ℓ]), IsTameEndLisse k ℓ V →
        endLisseRank ℓ V = n → HasTameLocalFourierStalk ℓ ψ φ S V := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro k _ _ ℓ _ hℓ ψ hψ φ S V hV hr
      by_cases hn : n = 0
      · exact hasTameLocalFourierStalk_of_rank_zero ℓ ψ φ S hExact hψ V hV (hr.trans hn)
      obtain ⟨k₁, _, _, _, A, C, hA, hC, hAr, f, g, hfg, hSE⟩ :=
        hFiltration k ℓ V hV (hr.symm ▸ Nat.pos_of_ne_zero hn)
      have : Fact (ringChar k₁ ≠ ℓ) := ⟨by rw [← Algebra.ringChar_eq k k₁]; exact hℓ.out⟩
      let ψ₁ := traceCharacter k ψ k₁
      have hψ₁ : ψ₁ ≠ 1 := traceCharacter_ne_one_of_ne_one hψ k₁
      obtain ⟨hres, S₁, hiso⟩ := hBase k k₁ ℓ ψ hψ φ S V hV
      let B := endLisseConstantExtension k k₁ ℓ V
      have hB := isTameEndLisse_constantExtension (k₁ := k₁) ℓ V hV
      have hBr : endLisseRank ℓ B = n := (endLisseRank_constantExtension (k₁ := k₁) ℓ V).trans hr
      have hsum : endLisseRank ℓ B = endLisseRank ℓ A + endLisseRank ℓ C :=
        endLisseRank_add_of_shortExact ℓ hSE
      have hlt : endLisseRank ℓ C < n := by omega
      have hFC := ih (endLisseRank ℓ C) hlt k₁ ℓ ψ₁ hψ₁ φ S₁ C hC rfl
      have hFA := hLine k₁ ℓ ψ₁ hψ₁ φ S₁ A hA hAr
      have hBcont := hCont k₁ ℓ ψ₁ hψ₁ φ S₁ B hB
      exact hasTameLocalFourierStalk_of_constantExtension ℓ ψ φ S S₁ V hres hiso
        (hasTameLocalFourierStalk_of_shortExact ℓ ψ₁ φ S₁ hExact hψ₁ hA hB hC hSE
          (fun _ hσ => isOfFinOrder_of_isContinuousFiniteModelStalk k₁ ℓ hBcont hσ) hFA hFC)
  intro k _ _ ℓ _ _ ψ hψ S
  constructor
  · intro V hV
    exact hall (endLisseRank ℓ V) k ℓ ψ hψ .zeroInfinity S V hV rfl
  · intro V hV
    obtain ⟨hfin, hrank, htame⟩ := hall (endLisseRank ℓ V) k ℓ ψ hψ .infinityZero S V hV rfl
    exact ⟨hfin, hrank, htame,
      (hall (endLisseRank ℓ V) k ℓ ψ hψ .infinityInfinity S V hV rfl).isZero⟩

end Langlands.Henniart.Laumon
