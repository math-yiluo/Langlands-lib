import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.LocalFourierLisseLiftProperties
import Langlands.Correspondence.Laumon.CompletionLisseEquivalence
import Langlands.Correspondence.Laumon.LocalFourierInverse
import Langlands.Correspondence.Laumon.LadicFourierLisseFunctor
import Langlands.Correspondence.Laumon.LocalTermsSwan

/-! # The local Fourier functor on simple lisse sheaves of the completed end

An equivalence `e` from the arithmetic lisse sheaves at the origin onto those at the dual
infinity with all slopes `< 1`, preserving and reflecting irreducibility of the monodromy,
restricts to an endofunctor of the simple lisse sheaves on `Spec (endField k)`. Conjugating it by
the completion equivalence `endCompletionSimpleEquivalence` gives an endofunctor of the simple
lisse sheaves on `Spec (LaurentSeries k)`. This module proves that this functor is fully
faithful, that it has the rank and Swan behaviour of `F^(0,∞')` when `e` lifts `F^(0,∞')`, and
that its essential image contains every simple sheaf all of whose slopes are `< 1`.
-/

noncomputable section

set_option autoImplicit false

universe u uH uV uW

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

namespace Langlands.Henniart.Laumon

open _root_.AlgebraicGeometry CategoryTheory FiniteRepresentation LocalNumerical

section Slopes

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {H : Type uH} [Group H] (f : H →* (Ω ≃ₐ[K] Ω)) {ℓ : ℕ} [Fact ℓ.Prime]

/-- Equivalent representations have the same slopes. -/
theorem slopeSupport_of_equiv {A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H}
    {B : FiniteRepresentation.{0, uH, uW} (PadicAlgCl ℓ) H} (e : FiniteRepresentation.Equiv A B) :
    slopeSupport f A = slopeSupport f B := by
  ext μ
  change slopeSummand f A μ ≠ ⊥ ↔ slopeSummand f B μ ≠ ⊥
  rw [← slopeSummand_map_equiv f e μ]
  constructor
  · intro h h0
    exact h (Submodule.map_injective_of_injective e.toLinearEquiv.injective
      (h0.trans (Submodule.map_bot _).symm))
  · intro h h0
    exact h (by rw [h0, Submodule.map_bot])

end Slopes

section Functor

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "X" => LaurentSeries k
local notation "ΩX" => SeparableClosure X
local notation "K" => endField k
local notation "ΩK" => endGenericClosure k
local notation "P" => endCompletionSimpleEquivalence k ℓ

omit [Fintype k] in
/-- Simple lisse sheaves on the end field are those with irreducible monodromy. -/
theorem simple_iff_isIrreducible_endField (V : ProEtale.LisseSheaf ℓ (Spec (.of K))) :
    Simple V ↔ (fieldMonodromy ℓ K ΩK V).IsIrreducible :=
  simple_iff_isIrreducible_fieldMonodromy ℓ (fieldGaloisToAut_isHomeomorph K ΩK).surjective V

/-- An equivalence from the lisse sheaves at the origin onto those at the dual infinity with all
slopes `< 1` preserves and reflects irreducibility of the arithmetic monodromy (the last clause
of `LocalFourierEquivalenceStatement`). -/
def PreservesIrreducibleMonodromy
    (e : LocalFourierEndLisse k ℓ .zero ≌ LocalFourierSlopeLisse k ℓ) : Prop :=
  ∀ V : LocalFourierEndLisse k ℓ .zero,
    (fieldMonodromy ℓ K ΩK V).IsIrreducible ↔
      (fieldMonodromy ℓ K ΩK (e.functor.obj V).obj).IsIrreducible

variable {k ℓ}

/-- An equivalence preserving and reflecting irreducible monodromy preserves and reflects
simplicity. -/
theorem simple_equivalence_functor_obj_iff
    (e : LocalFourierEndLisse k ℓ .zero ≌ LocalFourierSlopeLisse k ℓ)
    (hIrr : PreservesIrreducibleMonodromy k ℓ e)
    (V : LocalFourierEndLisse k ℓ .zero) :
    Simple (e.functor.obj V).obj ↔ Simple V :=
  (simple_iff_isIrreducible_endField k ℓ _).trans
    ((hIrr V).symm.trans (simple_iff_isIrreducible_endField k ℓ V).symm)

/-- The restriction of `e`, followed by the inclusion, to simple lisse sheaves on the end field. -/
def localFourierHenselianSimpleFunctor
    (e : LocalFourierEndLisse k ℓ .zero ≌ LocalFourierSlopeLisse k ℓ)
    (hIrr : PreservesIrreducibleMonodromy k ℓ e) :
    SimpleFieldLisseSheaves ℓ K ⥤ SimpleFieldLisseSheaves ℓ K :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ e.functor ⋙ ObjectProperty.ι (endLisseSlopesLessThanOne k ℓ))
    fun G => (simple_equivalence_functor_obj_iff e hIrr G.obj).mpr G.property

instance (e : LocalFourierEndLisse k ℓ .zero ≌ LocalFourierSlopeLisse k ℓ)
    (hIrr : PreservesIrreducibleMonodromy k ℓ e) :
    (localFourierHenselianSimpleFunctor e hIrr).Full := by
  unfold localFourierHenselianSimpleFunctor
  infer_instance

instance (e : LocalFourierEndLisse k ℓ .zero ≌ LocalFourierSlopeLisse k ℓ)
    (hIrr : PreservesIrreducibleMonodromy k ℓ e) :
    (localFourierHenselianSimpleFunctor e hIrr).Faithful := by
  unfold localFourierHenselianSimpleFunctor
  infer_instance

/-- The functor of `localFourierHenselianSimpleFunctor` transported to simple lisse sheaves on
`LaurentSeries k` by the completion equivalence. -/
def localFourierCompletedSimpleFunctor
    (e : LocalFourierEndLisse k ℓ .zero ≌ LocalFourierSlopeLisse k ℓ)
    (hIrr : PreservesIrreducibleMonodromy k ℓ e) :
    SimpleFieldLisseSheaves ℓ X ⥤ SimpleFieldLisseSheaves ℓ X :=
  (P).inverse ⋙ localFourierHenselianSimpleFunctor e hIrr ⋙ (P).functor

instance (e : LocalFourierEndLisse k ℓ .zero ≌ LocalFourierSlopeLisse k ℓ)
    (hIrr : PreservesIrreducibleMonodromy k ℓ e) :
    (localFourierCompletedSimpleFunctor e hIrr).Full := by
  unfold localFourierCompletedSimpleFunctor
  infer_instance

instance (e : LocalFourierEndLisse k ℓ .zero ≌ LocalFourierSlopeLisse k ℓ)
    (hIrr : PreservesIrreducibleMonodromy k ℓ e) :
    (localFourierCompletedSimpleFunctor e hIrr).Faithful := by
  unfold localFourierCompletedSimpleFunctor
  infer_instance

/-- The monodromy of a simple sheaf on `LaurentSeries k` is the restriction of the monodromy of
its henselian preimage. -/
def completedSimpleMonodromyEquiv (G : SimpleFieldLisseSheaves ℓ X) :
    FiniteRepresentation.Equiv (fieldMonodromyRepresentation ℓ X ΩX G.obj)
      ((fieldMonodromyRepresentation ℓ K ΩK ((P).inverse.obj G).obj).restrict
        (completionRestriction k)) :=
  (equivOfIso ((fieldMonodromyFunctor ℓ X ΩX).mapIso
    ((ObjectProperty.ι _).mapIso ((P).counitIso.app G)))).symm.trans
    (endCompletionMonodromyEquiv k ℓ ((P).inverse.obj G).obj).symm

/-- The monodromy of the image of a simple sheaf on `LaurentSeries k` is the restriction of the
monodromy of `e` applied to its henselian preimage. -/
def localFourierCompletedMonodromyEquiv
    (e : LocalFourierEndLisse k ℓ .zero ≌ LocalFourierSlopeLisse k ℓ)
    (hIrr : PreservesIrreducibleMonodromy k ℓ e)
    (G : SimpleFieldLisseSheaves ℓ X) :
    FiniteRepresentation.Equiv
      (fieldMonodromyRepresentation ℓ X ΩX ((localFourierCompletedSimpleFunctor e hIrr).obj G).obj)
      ((fieldMonodromyRepresentation ℓ K ΩK (e.functor.obj ((P).inverse.obj G).obj).obj).restrict
        (completionRestriction k)) :=
  (endCompletionMonodromyEquiv k ℓ (e.functor.obj ((P).inverse.obj G).obj).obj).symm

omit [Fintype k] in
/-- Restriction along `completionRestriction k` does not change the rank. -/
theorem rank_restrict_completionRestriction
    (A : FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ) Gal(ΩK/K)) :
    (A.restrict (completionRestriction k)).rank = A.rank :=
  rfl

/-- **Image.** Every simple lisse sheaf on `LaurentSeries k` all of whose slopes are `< 1` is
isomorphic to the image of a simple sheaf. -/
theorem localFourierCompletedSimpleFunctor_essImage
    (e : LocalFourierEndLisse k ℓ .zero ≌ LocalFourierSlopeLisse k ℓ)
    (hIrr : PreservesIrreducibleMonodromy k ℓ e)
    (G : SimpleFieldLisseSheaves ℓ X)
    (hG : slopeSupport (MonoidHom.id _) (fieldMonodromyRepresentation ℓ X ΩX G.obj) ⊆
      Set.Iio (1 : ℝ)) :
    ∃ H : SimpleFieldLisseSheaves ℓ X,
      Nonempty ((localFourierCompletedSimpleFunctor e hIrr).obj H ≅ G) := by
  let H := (P).inverse.obj G
  have hH : endLisseSlopesLessThanOne k ℓ H.obj := by
    change slopeSupport (MonoidHom.id _)
      ((fieldMonodromyRepresentation ℓ K ΩK H.obj).restrict (completionRestriction k)) ⊆ _
    rw [← slopeSupport_of_equiv _ (completedSimpleMonodromyEquiv G)]
    exact hG
  let W : LocalFourierSlopeLisse k ℓ := ⟨H.obj, hH⟩
  let V := e.inverse.obj W
  have hV : Simple V := by
    have : Simple (e.functor.obj V).obj :=
      haveI : Simple ((ObjectProperty.ι (endLisseSlopesLessThanOne k ℓ)).obj
          ((𝟭 (LocalFourierSlopeLisse k ℓ)).obj W)) := H.property
      Simple.of_iso ((ObjectProperty.ι _).mapIso (e.counitIso.app W))
    exact (simple_equivalence_functor_obj_iff e hIrr V).mp this
  let V' : SimpleFieldLisseSheaves ℓ K := ⟨V, hV⟩
  refine ⟨(P).functor.obj V', ⟨?_⟩⟩
  exact (localFourierHenselianSimpleFunctor e hIrr ⋙ (P).functor).mapIso
      ((P).unitIso.app V').symm ≪≫
    (P).functor.mapIso (ObjectProperty.isoMk _
      ((ObjectProperty.ι _).mapIso (e.counitIso.app W))) ≪≫ (P).counitIso.app G

variable [Fact (ringChar k ≠ ℓ)]

/-- **Rank and Swan conductor.** For a prime `ℓ` different from the characteristic of `k`, if
`e` lifts `F^(0,∞')` for a nontrivial `ψ` and a system `S`, the rank and Swan statement of
`F^(0,∞')` gives the rank `r + s` and the Swan conductor `s` for the image of a simple sheaf of
rank `r` and Swan conductor `s`. -/
theorem localFourierCompletedSimpleFunctor_rank_swan
    (e : LocalFourierEndLisse k ℓ .zero ≌ LocalFourierSlopeLisse k ℓ)
    (hIrr : PreservesIrreducibleMonodromy k ℓ e)
    (hRS : LocalFourierZeroInfinityRankSwanStatement.{u})
    {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1) {S : LocalFourierSystem k}
    (hLift : IsLocalFourierLisseLift ℓ ψ .zeroInfinity S (𝟭 _)
      (e.functor ⋙ ObjectProperty.ι (endLisseSlopesLessThanOne k ℓ)))
    (G : SimpleFieldLisseSheaves ℓ X) :
    ((fieldMonodromyRepresentation ℓ X ΩX
        ((localFourierCompletedSimpleFunctor e hIrr).obj G).obj).rank : ℝ) =
        (fieldMonodromyRepresentation ℓ X ΩX G.obj).rank +
          ladicSwan (MonoidHom.id _) (fieldMonodromyRepresentation ℓ X ΩX G.obj) ∧
      ladicSwan (MonoidHom.id _)
          (fieldMonodromyRepresentation ℓ X ΩX
            ((localFourierCompletedSimpleFunctor e hIrr).obj G).obj) =
        ladicSwan (MonoidHom.id _) (fieldMonodromyRepresentation ℓ X ΩX G.obj) := by
  obtain ⟨θ, hθ, -⟩ := hLift
  let H := (P).inverse.obj G
  obtain ⟨W, θ', hθ', -, -, hRank, hSwan⟩ := hRS k ℓ ψ hψ S H.obj
  let eW : FiniteRepresentation.Equiv
      (fieldMonodromyRepresentation ℓ K ΩK (e.functor.obj H.obj).obj) W :=
    IsLocalFourierStalkIdentification.equiv (hθ H.obj) hθ'
  let eF := (localFourierCompletedMonodromyEquiv e hIrr G).trans
    (restrictEquiv (completionRestriction k) eW)
  let eG := completedSimpleMonodromyEquiv G
  have hSwanG : ladicSwan (MonoidHom.id _) (fieldMonodromyRepresentation ℓ X ΩX G.obj) =
      ladicSwan (MonoidHom.id _)
        ((fieldMonodromyRepresentation ℓ K ΩK H.obj).restrict (completionRestriction k)) :=
    ladicSwan_eq_of_equiv _ eG
  refine ⟨?_, ?_⟩
  · rw [rank_eq_of_equiv eF, rank_eq_of_equiv eG, hSwanG]
    exact hRank
  · rw [ladicSwan_eq_of_equiv _ eF, hSwanG]
    exact hSwan

end Functor

end Langlands.Henniart.Laumon
