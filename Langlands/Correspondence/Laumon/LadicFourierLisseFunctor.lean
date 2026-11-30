import Langlands.MathlibBase
import Langlands.Correspondence.HenniartLadicCarrierEquiv
import Langlands.Correspondence.Laumon.FieldMonodromySimpleClasses
import Langlands.Correspondence.Laumon.FieldMonodromyTwist
import Langlands.Correspondence.Laumon.LadicFourierClassMap

/-! # The numerical Fourier bijection from the lisse Fourier functor -/

noncomputable section

set_option autoImplicit false

universe u uV

namespace Langlands.Henniart.Laumon

open _root_.AlgebraicGeometry CategoryTheory FiniteRepresentation LocalNumerical
open scoped ValuativeRel

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (Ω : Type u) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Γ" => Ω ≃ₐ[K] Ω
local notation "E" => PadicAlgCl ℓ
local notation "C" => SimpleFieldLisseSheaves ℓ K
local notation "M" => fieldMonodromyRepresentation ℓ K Ω
local notation "eM" => fieldMonodromySimpleClassEquiv ℓ K Ω
local notation "f" => MonoidHom.id Γ

private theorem classOf_monodromy (G : C) :
    classOf (M G.obj) =
      ladicClassForget K Ω ℓ ((eM : Skeleton C ≃ IrreducibleLadicClassesByRank.{u, u, u+1} K Ω ℓ)
        (toSkeleton G)).2 := by
  obtain ⟨A, hA⟩ := Quotient.exists_rep (ladicClassForget K Ω ℓ
    (fieldMonodromySimpleClassEquiv.{u, u+1} ℓ K Ω (toSkeleton G)).2)
  obtain ⟨e⟩ := fieldMonodromySimpleClassEquiv_rep ℓ K Ω G hA
  exact ((classOf_eq_iff _ _).mpr ⟨e⟩).trans hA

private theorem monodromyClass_tensorLine (G : C)
    (χ : ladicUnramifiedCharacters K Ω ℓ)
    (H : ProEtale.LisseSheaf ℓ (Spec (.of K))) (hRank : (M H).rank = 1)
    (hχ : ∀ g v, fieldMonodromy ℓ K Ω H g v = (χ.val g : E) • v) :
    let e := fieldMonodromySimpleClassEquiv.{u, u+1} ℓ K Ω
    let T : C := ⟨fieldLisseTensor ℓ G.obj H,
      (simple_fieldLisseTensor_iff ℓ G.obj H χ.val.toMonoidHom hRank hχ).mpr G.property⟩
    let := ladicUnramifiedTwistAction.{u, u, u+1} K Ω ℓ
    e (toSkeleton T) = χ • e (toSkeleton G) := by
  intro e T _
  let A := e (toSkeleton G)
  let B := e (toSkeleton T)
  have hForget : ladicClassForget K Ω ℓ B.2 =
      ladicClassForget K Ω ℓ (ladicUnramifiedTwist K Ω ℓ A.1 χ A.2) := by
    rw [ladicClassForget_unramifiedTwist, ← classOf_monodromy K Ω ℓ G, ← classOf_monodromy K Ω ℓ T,
      twistClassEquiv_classOf]
    exact (classOf_eq_iff _ _).mpr
      ⟨fieldMonodromyTensorLineEquiv ℓ G.obj H χ.val.toMonoidHom hRank hχ⟩
  change B = χ • A
  obtain ⟨m, B⟩ := B
  obtain ⟨n, A⟩ := A
  change ladicClassForget K Ω ℓ B = ladicClassForget K Ω ℓ (ladicUnramifiedTwist K Ω ℓ n χ A) at hForget
  have hr : m + 1 = n + 1 := B.property.symm.trans
    ((congrArg classRank hForget).trans (ladicUnramifiedTwist K Ω ℓ n χ A).property)
  have hmn : n = m := (Nat.add_right_cancel hr).symm
  subst n
  change (⟨m, B⟩ : IrreducibleLadicClassesByRank.{u, u, u+1} K Ω ℓ) =
    ⟨m, ladicUnramifiedTwist K Ω ℓ m χ A⟩
  exact congrArg (Sigma.mk m) (Subtype.ext (forgetPropertyClass_injective _ hForget))

private theorem slopeSupport_eq_of_equiv
    (hℓ : (ℓ : 𝓀[K]) ≠ 0) (ι : E →+* ℂ)
    {A B : FiniteRepresentation.{0, u, u+1} E Γ}
    (e : FiniteRepresentation.Equiv A B)
    (hc : IsLadicContinuous ℓ A) (hf : IsLadicDefinedOverFiniteExtension ℓ A)
    (hi : A.representation.IsIrreducible) :
    slopeSupport f A = slopeSupport f B := by
  have hcB := hc.of_equiv ℓ e
  have hfB := hf.of_equiv ℓ e
  have hiB := isIrreducible_of_equiv ℓ e hi
  obtain ⟨hWcA, hWiA⟩ := ladicScalarExtension_restrict_isContinuous_isIrreducible K Ω ℓ hℓ ι A hc hf hi
  obtain ⟨hWcB, hWiB⟩ := ladicScalarExtension_restrict_isContinuous_isIrreducible K Ω ℓ hℓ ι B hcB hfB hiB
  have hKer : A.representation.ker = B.representation.ker := by
    ext g
    change A.representation g = 1 ↔ B.representation g = 1
    rw [← e.conj_apply_self g]
    exact (map_eq_one_iff e.toLinearEquiv.conjRingEquiv
      e.toLinearEquiv.conjRingEquiv.injective).symm
  have hBreak : ladicGaloisLastBreak K Ω ℓ A = ladicGaloisLastBreak K Ω ℓ B := by
    unfold ladicGaloisLastBreak ladicGaloisTrivialityThresholds
    rw [hKer]
  rw [absolute_slopeSupport_eq_singleton K Ω ℓ hℓ ι A hc hf hi,
    absolute_slopeSupport_eq_singleton K Ω ℓ hℓ ι B hcB hfB hiB,
    ladicSwan_eq_rank_mul_galoisLastBreak K Ω ℓ A hc hi ι hWcA hWiA,
    ladicSwan_eq_rank_mul_galoisLastBreak K Ω ℓ B hcB hiB ι hWcB hWiB, hBreak,
    rank_eq_of_equiv e]

/-- The rank, Swan, image and tensor properties of local Fourier on simple
lisse sheaves after identifying the two completed end fields. -/
def HasLocalFourierClassLaws (F : C ⥤ C) : Prop :=
  F.Full ∧ F.Faithful ∧
    (∀ G : C, ((M (F.obj G).obj).rank : ℝ) = (M G.obj).rank + ladicSwan f (M G.obj) ∧
      ladicSwan f (M (F.obj G).obj) = ladicSwan f (M G.obj)) ∧
    (∀ G : C, slopeSupport f (M G.obj) ⊆ Set.Iio (1 : ℝ) →
      ∃ H : C, Nonempty (F.obj H ≅ G)) ∧
    ∀ χ : ladicUnramifiedCharacters K Ω ℓ,
      ∃ (L : ProEtale.LisseSheaf ℓ (Spec (.of K)))
        (hRank : (M L).rank = 1)
        (hχ : ∀ g v, fieldMonodromy ℓ K Ω L g v = (χ.val g : E) • v),
        ∀ G : C, Nonempty
          ((F.obj ⟨fieldLisseTensor ℓ G.obj L,
              (simple_fieldLisseTensor_iff ℓ G.obj L χ.val.toMonoidHom hRank hχ).mpr G.property⟩).obj ≅
            fieldLisseTensor ℓ (F.obj G).obj L)

/-- The local Fourier properties of an actual lisse functor on the completed
field give the corresponding fixed-Swan, twist-equivariant bijection. The
comparison of the class-side Swan exponent with the slope-weighted Swan
conductor is a premise. -/
theorem exists_ladicSwanRankShiftEquiv_of_lisseFunctor
    (hSwan : TransportedLadicSwanStatement.{u, u, u+1})
    (hℓ : (ℓ : 𝓀[K]) ≠ 0) (ι : E →+* ℂ) (F : C ⥤ C)
    (hF : HasLocalFourierClassLaws K Ω ℓ F)
    (k s : ℕ) :
    let A := {ρ : IrreducibleLadicClass.{u, u, u+1} K Ω ℓ k.succPNat // LadicHasSwan K Ω ℓ ι ρ s}
    let B := {ρ : IrreducibleLadicClass.{u, u, u+1} K Ω ℓ (k + s).succPNat // LadicHasSwan K Ω ℓ ι ρ s}
    ∃ φ : A ≃ B, ∀ (χ : ladicUnramifiedCharacters K Ω ℓ) (a : A),
      ∃ h : LadicHasSwan K Ω ℓ ι (ladicUnramifiedTwist K Ω ℓ k χ a.val) s,
        (φ ⟨ladicUnramifiedTwist K Ω ℓ k χ a.val, h⟩).val =
          ladicUnramifiedTwist K Ω ℓ (k + s) χ (φ a).val := by
  obtain ⟨hFull, hFaithful, hRankSwan, hSurj, hTensor⟩ := hF
  let : F.Full := hFull
  let : F.Faithful := hFaithful
  let e := fieldMonodromySimpleClassEquiv.{u, u+1} ℓ K Ω
  let P : IrreducibleLadicClassesByRank.{u, u, u+1} K Ω ℓ →
      IrreducibleLadicClassesByRank.{u, u, u+1} K Ω ℓ :=
    e ∘ F.mapSkeleton.obj ∘ e.symm
  have hP (G : C) : P (e (toSkeleton G)) = e (toSkeleton (F.obj G)) := by
    change e (F.mapSkeleton.obj (e.symm (e (toSkeleton G)))) = _
    rw [_root_.Equiv.symm_apply_apply, F.mapSkeleton_obj_toSkeleton]
  have hRep (c : IrreducibleLadicClassesByRank.{u, u, u+1} K Ω ℓ) :
      ∃ G : C, e (toSkeleton G) = c := by
    refine ⟨(fromSkeleton C).obj (e.symm c), ?_⟩
    rw [toSkeleton_fromSkeleton_obj, _root_.Equiv.apply_symm_apply]
  refine exists_ladicSwanRankShiftEquiv_of_twist K Ω ℓ hSwan
    hℓ ι (absolute_slopeSupport_eq_singleton K Ω ℓ hℓ ι) P ?_ ?_ ?_ ?_ k s
  · intro c
    obtain ⟨G, rfl⟩ := hRep c
    rw [hP]
    exact ⟨M G.obj, M (F.obj G).obj, classOf_monodromy K Ω ℓ G,
      classOf_monodromy K Ω ℓ (F.obj G), hRankSwan G⟩
  · exact e.injective.comp (F.mapSkeleton_injective.comp e.symm.injective)
  · intro c
    obtain ⟨G, rfl⟩ := hRep c
    rintro ⟨B, hB, hSlope⟩
    obtain ⟨eB⟩ := fieldMonodromySimpleClassEquiv_rep ℓ K Ω G hB
    obtain ⟨hc, hf, hi, _⟩ := irreducibleLadicClass_rep_properties K Ω ℓ _ (classOf_monodromy K Ω ℓ G)
    rw [← slopeSupport_eq_of_equiv K Ω ℓ hℓ ι eB hc hf hi] at hSlope
    obtain ⟨H, ⟨hiso⟩⟩ := hSurj G hSlope
    exact ⟨e (toSkeleton H), (hP H).trans (congrArg e (congr_toSkeleton_of_iso hiso))⟩
  · intro _ χ c
    obtain ⟨G, rfl⟩ := hRep c
    obtain ⟨L, hRank, hχ, hL⟩ := hTensor χ
    let T (A : C) : C := ⟨fieldLisseTensor ℓ A.obj L,
      (simple_fieldLisseTensor_iff ℓ A.obj L χ.val.toMonoidHom hRank hχ).mpr A.property⟩
    have hT (A : C) : e (toSkeleton (T A)) = χ • e (toSkeleton A) :=
      monodromyClass_tensorLine K Ω ℓ A χ L hRank hχ
    obtain ⟨hiso⟩ := hL G
    have hIso : F.obj (T G) ≅ T (F.obj G) := ObjectProperty.isoMk _ hiso
    rw [← hT G, hP, hP, ← hT (F.obj G)]
    exact congrArg e (congr_toSkeleton_of_iso hIso)

/-- The completed local Fourier functor implies the numerical bijection
over Laurent series fields in every representation carrier universe, given
the Swan comparison on the monodromy carriers. -/
theorem laumonLadicTwistBijection_of_simpleLisseFunctor
    (hSwan : TransportedLadicSwanStatement.{u, u, u+1})
    (hF : ∀ (𝓀 : Type u) [Field 𝓀] [Finite 𝓀] (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓀) ≠ 0 →
      let X := LaurentSeries 𝓀
      let : ValuativeRel X := LocalField.Laurent.valuativeRel 𝓀
      ∃ F : SimpleFieldLisseSheaves ℓ X ⥤ SimpleFieldLisseSheaves ℓ X,
        HasLocalFourierClassLaws X (SeparableClosure X) ℓ F) :
    LaumonLadicTwistBijectionStatement.{u, uV} := by
  apply laumonLadicTwistBijection_of_carrierUniverse.{u, u+1, uV}
  intro 𝓀 _ _ ℓ _ hℓ ι k s _
  let X := LaurentSeries 𝓀
  let : ValuativeRel X := LocalField.Laurent.valuativeRel 𝓀
  have hℓX : (ℓ : 𝓀[X]) ≠ 0 := by
    intro h
    apply hℓ
    have h' := congrArg (LocalField.Laurent.residueEquiv 𝓀) h
    rwa [map_natCast, map_zero] at h'
  obtain ⟨F, hFourier⟩ := hF 𝓀 ℓ hℓ
  exact exists_ladicSwanRankShiftEquiv_of_lisseFunctor X (SeparableClosure X) ℓ hSwan hℓX ι F
    hFourier k s

end Langlands.Henniart.Laumon
