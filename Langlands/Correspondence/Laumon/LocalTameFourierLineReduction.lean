import Langlands.Correspondence.Laumon.LocalTameFourierReduction
import Langlands.Correspondence.Laumon.LocalTameFourierReferenceStalks
import Langlands.Correspondence.Laumon.TameLisseLineDecomposition
import Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeCoefficients

/-!
# Reduction of the tame local Fourier line case to the character formulas

The character formulas give the ranks and wild actions for the constant input and
the Kummer inputs once the reference stalks are identified as tame lines. Tensoring
by an arithmetic line gives the result for every tame rank-one input.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

attribute [local instance] endConstantsAlgebra isSepClosure_endConstants

local notation "η[" k "]" => puncturedEnd k FourierEnd.zero
local notation "Lisse[" k "," ℓ "]" => ProEtale.LisseSheaf ℓ (η[k])
local notation "Λ[" ℓ "]" => Profinite.padicAlgClRingObj ℓ
local notation "ΓΛ[" ℓ "]" => MonObj.Γ (Profinite.padicAlgClRingObj ℓ)

section General

/-- A module isomorphic to a finite module is finite of the same rank. -/
private theorem finite_finrank_of_iso {R : Type*} [Ring R] {M N : ModuleCat.{u + 1} R}
    (e : M ≅ N) [Module.Finite R N] :
    Module.Finite R M ∧ Module.finrank R M = Module.finrank R N :=
  ⟨Module.Finite.equiv e.toLinearEquiv.symm, e.toLinearEquiv.finrank_eq⟩

/-- A zero module over a nontrivial ring is finite of rank zero. -/
private theorem finite_finrank_of_isZero {R : Type*} [Ring R] (hR : Nontrivial R)
    {M : ModuleCat.{u + 1} R} (h : IsZero M) : Module.Finite R M ∧ Module.finrank R M = 0 :=
  have : Subsingleton M := ModuleCat.isZero_iff_subsingleton.mp h
  ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩

/-- An endomorphism intertwined by an isomorphism with the identity is the identity. -/
private theorem eq_id_of_comm_of_iso {C : Type*} [Category C] {M N : C} (e : M ≅ N)
    {a : M ⟶ M} {b : N ⟶ N} (he : a ≫ e.hom = e.hom ≫ b) (hb : b = 𝟙 N) : a = 𝟙 M := by
  rw [← cancel_mono e.hom, he, hb, Category.comp_id, Category.id_comp]

variable {k : Type u} [Field k] (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
  [MonObj Λ] [IsCommMonObj Λ] {A : Type u} [CommRing A] {ι' : A →+* endStrictRing k}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}

end General

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The global sections of `Λ = ℚ̲̄_ℓ` form a nontrivial ring. -/
private theorem nontrivial_globalSections :
    Nontrivial (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) :=
  ⟨⟨1, 0, fun h ↦ Profinite.PadicAlgCl.one_ne_zero_end_regular ℓ
    (by rw [← map_one Mod.regularEndRingHom, h, map_zero])⟩⟩

private theorem IsTameLineStalk.of_equivariantlyIsomorphic
    {M N : ModuleCat.{u + 1} ΓΛ[ℓ]} {a : Gal(endGenericClosure k/endField k) → (M ⟶ M)}
    {b : Gal(endGenericClosure k/endField k) → (N ⟶ N)}
    (he : IsEquivariantlyIsomorphic a b) (h : IsTameLineStalk ℓ b) :
    IsTameLineStalk ℓ a :=
  Exists.elim he fun e he =>
    have := h.1
    have hM := finite_finrank_of_iso e
    ⟨hM.1, hM.2.trans h.2.1, fun σ hσ => eq_id_of_comm_of_iso e (he σ) (h.2.2 σ hσ)⟩

/-- Tensoring by a line from the constants preserves the tame Fourier stalk property in
each phase. The input and output comparisons use the same arithmetic line. -/
def TameLocalFourierBaseLineTensorStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 → ∀ (φ : LocalFourierPhase) (S : LocalFourierSystem k)
      (V : Lisse[k, ℓ]) (U : ProEtale.LisseSheaf ℓ (Spec (.of k))),
    Module.finrank (PadicAlgCl ℓ) (fieldMonodromyRepresentation ℓ k (endConstants k) U) = 1 →
    HasTameLocalFourierStalk ℓ ψ φ S V →
    HasTameLocalFourierStalk ℓ ψ φ S
      (fieldLisseTensor ℓ V (U.upperStar ℓ (puncturedEndToBase k .zero)))

variable [Fintype k] [Fact (ringChar k ≠ ℓ)] (ψ : AddChar k (PadicAlgCl ℓ))
  (φ : LocalFourierPhase) (S : LocalFourierSystem k)

local notation "DΛ[" X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj (Λ[ℓ]) X))

/-- The map of local Fourier stalks induced by an isomorphism of inputs is an isomorphism. -/
theorem isIso_localFourierStalkMap {C C' : DΛ[η[k]]} (g : C ≅ C') :
    IsIso (localFourierStalkMap ℓ ψ φ S g.hom) := by
  have := isIso_map_of_isFunctorial S.2.1 Λ[ℓ]
    (L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ[ℓ]⟧).map
      ((localFourierKernel ℓ ψ φ).map g.hom)) inferInstance
  infer_instance

/-- An isomorphism of lisse inputs preserves the tame Fourier stalk property. -/
theorem hasTameLocalFourierStalk_of_lisseIso {A B : Lisse[k, ℓ]} (e : A ≅ B)
    (h : HasTameLocalFourierStalk ℓ ψ φ S B) :
    HasTameLocalFourierStalk ℓ ψ φ S A := by
  have : IsIso (localFourierLisseMap ℓ ψ φ S ((ObjectProperty.ι _).map e.hom)) :=
    isIso_localFourierStalkMap ℓ ψ φ S ((DerivedCategory.singleFunctor _ 0).mapIso
      ((ProEtale.adicSheafEquivCondensedMod ℓ η[k]).functor.mapIso ((ObjectProperty.ι _).mapIso e)))
  have hRank : endLisseRank ℓ A = endLisseRank ℓ B :=
    (FiniteRepresentation.equivOfIso
      ((fieldMonodromyFunctor ℓ (endField k) (endGenericClosure k)).mapIso e)).toLinearEquiv.finrank_eq
  have := h.1
  have hF := finite_finrank_of_iso
    (asIso (localFourierLisseMap ℓ ψ φ S ((ObjectProperty.ι _).map e.hom)))
  refine ⟨hF.1, hF.2.trans (h.2.1.trans (congrArg (tameFourierRank φ) hRank.symm)),
    fun σ hσ => ?_⟩
  exact eq_id_of_comm_of_iso
    (asIso (localFourierLisseMap ℓ ψ φ S ((ObjectProperty.ι _).map e.hom)))
    (localFourierLisseMap_wild_equivariant ℓ ψ φ S _ hσ) (h.2.2 σ hσ)

/-- On a line, a tame line stalk in the phases `F^(0,∞')` and `F^(∞,0')` has the expected
rank. -/
private theorem hasTameLocalFourierStalk_of_lineStalk {V : Lisse[k, ℓ]}
    (hV : endLisseRank ℓ V = 1) (hφ : φ ≠ LocalFourierPhase.infinityInfinity)
    (h : IsTameLineStalk ℓ (localFourierStalkAction ℓ ψ φ S (localFourierInput ℓ V))) :
    HasTameLocalFourierStalk ℓ ψ φ S V := by
  refine ⟨h.1, h.2.1.trans ?_, h.2.2⟩
  rw [hV]
  cases φ
  · rfl
  · rfl
  · exact (hφ rfl).elim

/-- A zero stalk `F^(∞,∞')` has the tame Fourier stalk property. -/
private theorem hasTameLocalFourierStalk_of_zeroInfinityInfinity {V : Lisse[k, ℓ]}
    (h : IsZero (localFourierInfinityInfinity ℓ ψ V)) :
    HasTameLocalFourierStalk ℓ ψ .infinityInfinity S V := by
  have hF := finite_finrank_of_isZero (nontrivial_globalSections ℓ) h
  exact ⟨hF.1, hF.2, fun _ _ => h.eq_of_src _ _⟩

/-- The rank-one local Fourier theorem follows from the Kummer decomposition, the character
formulas, the reference stalks and the compatibility with tensoring by a base line. -/
def TameLocalFourierLineReductionStatement : Prop :=
  TameLisseLineDecompositionStatement.{u} → LocalFourierTameCharacterStatement.{u} →
    LocalTameFourierReferenceStalksStatement.{u} → TameLocalFourierBaseLineTensorStatement.{u} →
    TameLocalFourierLineStatement.{u}

/-- Given the property for the unit and for every nontrivial Kummer line at the end `e`, the
decomposition at `e` and the tensor compatibility give it for every tame line. -/
private theorem hasTameLocalFourierStalk_of_decomposition
    (hDecomp : TameLisseLineDecompositionStatement.{u})
    (hTensor : TameLocalFourierBaseLineTensorStatement.{u}) (hψ : ψ ≠ 1) (e : FourierEnd)
    (hUnit : HasTameLocalFourierStalk ℓ ψ φ S (LisseSheaf.unit ℓ))
    (hKummer : ∀ (n : ℕ) [NeZero n] (ζ₀ : k) (hζ₀ : IsPrimitiveRoot ζ₀ n)
      (χ : AddChar (ZMod n) (PadicAlgCl ℓ)), χ ≠ 1 →
      HasTameLocalFourierStalk ℓ ψ φ S (endKummerSheaf k ℓ n hζ₀ e χ))
    (V : Lisse[k, ℓ]) (hV : IsTameEndLisse k ℓ V) (hr : endLisseRank ℓ V = 1) :
    HasTameLocalFourierStalk ℓ ψ φ S V :=
  Exists.elim (hDecomp k ℓ e V hV hr) fun U hU =>
    Or.elim hU.2
      (fun hc => Nonempty.elim hc fun i =>
        hasTameLocalFourierStalk_of_lisseIso ℓ ψ φ S i
          (hTensor k ℓ ψ hψ φ S _ U hU.1 hUnit))
      (fun hk => Exists.elim hk fun n hk => Exists.elim hk fun hn hk =>
        Exists.elim hk fun ζ₀ hk => Exists.elim hk fun hζ₀ hk => Exists.elim hk fun χ hk =>
          Nonempty.elim hk.2 fun i =>
            hasTameLocalFourierStalk_of_lisseIso ℓ ψ φ S i
              (hTensor k ℓ ψ hψ φ S _ U hU.1 (@hKummer n hn ζ₀ hζ₀ χ hk.1)))

omit [Fact (ringChar k ≠ ℓ)] in
/-- A nontrivial Kummer line at the end `e` has rank one. -/
private theorem endLisseRank_endKummerSheaf (n : ℕ) [NeZero n] {ζ₀ : k}
    (hζ₀ : IsPrimitiveRoot ζ₀ n) (e : FourierEnd) (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    endLisseRank ℓ (endKummerSheaf k ℓ n hζ₀ e χ) = 1 := by
  have hn : ¬ ringChar k ∣ n := by
    rw [← CharP.cast_eq_zero_iff k (ringChar k)]
    exact (kummerExponent_isUnit hζ₀).ne_zero
  exact Exists.elim (exists_endUniformizer_root k (Nat.pos_of_ne_zero (NeZero.ne n)) hn)
    fun ϖ hϖ => (fieldMonodromy_endKummerSheaf_of_root k ℓ n hζ₀ e χ ϖ hϖ).1

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
/-- The unit lisse sheaf has rank one. -/
private theorem endLisseRank_unit : endLisseRank ℓ (LisseSheaf.unit (Y := η[k]) ℓ) = 1 :=
  finrank_globalSections_upperStar_adicConstantSheaf _

set_option maxHeartbeats 400000 in
/-- Reduce the local Fourier assertion for tame lines to the constant and Kummer formulas. -/
theorem tameLocalFourierLineReduction : TameLocalFourierLineReductionStatement.{u} := by
  intro hDecomp hChar hRef hTensor k _ _ ℓ _ _ ψ hψ φ S V hV hr
  have hC := hChar k ℓ ψ hψ S
  have hR := hRef k ℓ ψ hψ
  cases φ with
  | zeroInfinity =>
    exact hasTameLocalFourierStalk_of_decomposition ℓ ψ _ S hDecomp hTensor hψ .zero
      (hasTameLocalFourierStalk_of_lineStalk ℓ ψ _ S (endLisseRank_unit ℓ) (by decide)
        (IsTameLineStalk.of_equivariantlyIsomorphic ℓ hC.1.1 hR.1))
      (fun n _ ζ₀ hζ₀ χ hχ => hasTameLocalFourierStalk_of_lineStalk ℓ ψ _ S
        (endLisseRank_endKummerSheaf ℓ n hζ₀ .zero χ) (by decide)
        (IsTameLineStalk.of_equivariantlyIsomorphic ℓ (hC.2 n ζ₀ hζ₀ χ hχ).1
          (hR.2.2 n ζ₀ hζ₀ χ hχ).1))
      V hV hr
  | infinityZero =>
    exact hasTameLocalFourierStalk_of_decomposition ℓ ψ _ S hDecomp hTensor hψ .infinity
      (hasTameLocalFourierStalk_of_lineStalk ℓ ψ _ S (endLisseRank_unit ℓ) (by decide)
        (IsTameLineStalk.of_equivariantlyIsomorphic ℓ hC.1.2.1 hR.2.1))
      (fun n _ ζ₀ hζ₀ χ hχ => hasTameLocalFourierStalk_of_lineStalk ℓ ψ _ S
        (endLisseRank_endKummerSheaf ℓ n hζ₀ .infinity χ) (by decide)
        (IsTameLineStalk.of_equivariantlyIsomorphic ℓ (hC.2 n ζ₀ hζ₀ χ hχ).2.1
          (hR.2.2 n ζ₀ hζ₀ χ hχ).2))
      V hV hr
  | infinityInfinity =>
    exact hasTameLocalFourierStalk_of_decomposition ℓ ψ _ S hDecomp hTensor hψ .infinity
      (hasTameLocalFourierStalk_of_zeroInfinityInfinity ℓ ψ S hC.1.2.2)
      (fun n _ ζ₀ hζ₀ χ hχ => hasTameLocalFourierStalk_of_zeroInfinityInfinity ℓ ψ S
        (hC.2 n ζ₀ hζ₀ χ hχ).2.2)
      V hV hr

end Langlands.Henniart.Laumon
