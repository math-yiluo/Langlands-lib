import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.LocalFourierCompletedFunctor
import Langlands.Correspondence.Laumon.LocalFourierUnramifiedTwist
import Langlands.Correspondence.Laumon.CompletedUnramifiedLine
import Langlands.Correspondence.Laumon.UnramifiedLinesProof
import Langlands.Correspondence.Laumon.CompletionGaloisProof
import Langlands.Correspondence.Laumon.SwanComparisonProof
import Langlands.Correspondence.Laumon.LocalFourierComparison

/-! # Unramified twists and the local Fourier functor on the completed end

The local Fourier functor on the simple lisse sheaves of `LaurentSeries k`
(`localFourierCompletedSimpleFunctor`) commutes with tensoring by the completed unramified line
of an unramified character `χ`, provided the equivalence it is built from lifts `F^(0,∞')` and
the local Fourier stalks commute with unramified twists (`LocalFourierUnramifiedTwistStatement`).
With the other four laws this gives `HasLocalFourierClassLaws` for that functor, and hence
Laumon's rank-shift bijection `LaumonLadicTwistBijectionStatement` from the local Fourier
equivalence, its rank and Swan formula, the concentration statement and the twist statement
(Laumon 1987, Théorème (2.4.3)(i) b)–c), p. 163; Henniart 1988, §4.3, p. 510).
-/

noncomputable section

set_option autoImplicit false

universe u uV

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

namespace Langlands.Henniart.Laumon

open _root_.AlgebraicGeometry CategoryTheory FiniteRepresentation LocalNumerical

section RestrictTwist

/-- Restricting a twist along `f` is the twist of the restriction by the pulled-back
character. -/
def restrictTwistEquiv {L : Type} [Field L] {G H : Type u} [Group G] [Group H] (f : H →* G)
    (c : G →* Lˣ) (c' : H →* Lˣ) (hc : ∀ σ, c (f σ) = c' σ)
    (A : FiniteRepresentation.{0, u, u + 1} L G) :
    FiniteRepresentation.Equiv ((FiniteRepresentation.twist c A).restrict f)
      (FiniteRepresentation.twist c' (A.restrict f)) :=
  Representation.Equiv.mk (LinearEquiv.refl L A) fun σ => LinearMap.ext fun v => by
    change (c (f σ) : L) • A.representation (f σ) v = (c' σ : L) • A.representation (f σ) v
    rw [hc]

end RestrictTwist

section StalkTwist

variable {ℓ : ℕ} [Fact ℓ.Prime] {G H : Type u} [Group G] [Group H] (f : H →* G)
  {M M' : ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ))}
  {act : G → (M ⟶ M)} {act' : G → (M' ⟶ M')}

/-- Two representations identified with two local Fourier stalks, together with an isomorphism
of the stalks that multiplies the actions of the image of `f` by a character `c`, give an
equivalence of the restriction of the first representation along `f` with the twist by `c` of
the restriction of the second. -/
def IsLocalFourierStalkIdentification.twistEquiv
    {W W' : FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ) G}
    {θ : W ≃ₗ[PadicAlgCl ℓ] (localFourierStalkScalars ℓ).obj M}
    {θ' : W' ≃ₗ[PadicAlgCl ℓ] (localFourierStalkScalars ℓ).obj M'}
    (h : IsLocalFourierStalkIdentification ℓ act W θ)
    (h' : IsLocalFourierStalkIdentification ℓ act' W' θ')
    (τ : M ≅ M') (c : H →* (PadicAlgCl ℓ)ˣ)
    (hτ : ∀ σ, IsTwistedIntertwining (act (f σ)) (act' (f σ)) τ.hom
      (Profinite.PadicAlgCl.constRingHom ℓ (c σ : PadicAlgCl ℓ))) :
    FiniteRepresentation.Equiv (W.restrict f) (FiniteRepresentation.twist c (W'.restrict f)) :=
  Representation.Equiv.mk
    (θ.trans (((localFourierStalkScalars ℓ).mapIso τ).toLinearEquiv.trans θ'.symm))
    fun σ => LinearMap.ext fun v => by
      let R := localFourierStalkScalars.{u} ℓ
      let τR := (R.mapIso τ).toLinearEquiv
      change θ'.symm (τR (θ (W.representation (f σ) v))) =
        (c σ : PadicAlgCl ℓ) • W'.representation (f σ) (θ'.symm (τR (θ v)))
      have h1 : θ (W.representation (f σ) v) = (R.map (act (f σ))).hom (θ v) := h (f σ) v
      have h2 : τR ((R.map (act (f σ))).hom (θ v)) =
          (c σ : PadicAlgCl ℓ) • (R.map (act' (f σ))).hom (τR (θ v)) := hτ σ (θ v)
      have h3 : ∀ y : R.obj M', θ'.symm ((R.map (act' (f σ))).hom y) =
          W'.representation (f σ) (θ'.symm y) := by
        intro y
        rw [LinearEquiv.symm_apply_eq, h' (f σ), LinearEquiv.apply_symm_apply]
      rw [h1, h2, map_smul, h3]

end StalkTwist

section Line

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "X" => LaurentSeries k
local notation "ΩX" => SeparableClosure X
local notation "K" => endField k
local notation "ΩK" => endGenericClosure k
local notation "E" => PadicAlgCl ℓ

/-- The restriction from the completed to the henselian absolute Galois group, as an isomorphism
of groups (`henselianCompletionGalois`). -/
def completionRestrictionMulEquiv : Gal(ΩX/X) ≃* Gal(ΩK/K) :=
  MulEquiv.ofBijective (completionRestriction k) (henselianCompletionGalois k).bijective

/-- The unramified line of `χ` on `Spec k` pulled back to the henselian origin end. -/
abbrev endUnramifiedLine (χ : ladicUnramifiedCharacters X ΩX ℓ) :
    ProEtale.LisseSheaf ℓ (Spec (.of K)) :=
  (unramifiedLine k ℓ χ).upperStar ℓ (puncturedEndToBase k .zero)

/-- The character `χ` transported to the henselian absolute Galois group. -/
def endUnramifiedCharacter (χ : ladicUnramifiedCharacters X ΩX ℓ) : Gal(ΩK/K) →* Eˣ :=
  χ.val.toMonoidHom.comp (completionRestrictionMulEquiv k).symm.toMonoidHom

/-- On restrictions of completed Galois elements the transported character is `χ`. -/
theorem endUnramifiedCharacter_completionRestriction (χ : ladicUnramifiedCharacters X ΩX ℓ)
    (σ : Gal(ΩX/X)) :
    endUnramifiedCharacter k ℓ χ (completionRestriction k σ) = χ.val σ :=
  congrArg χ.val.toMonoidHom ((completionRestrictionMulEquiv k).symm_apply_apply σ)

/-- The henselian unramified line has rank one. -/
theorem endUnramifiedLine_rank (χ : ladicUnramifiedCharacters X ΩX ℓ) :
    (fieldMonodromyRepresentation ℓ K ΩK (endUnramifiedLine k ℓ χ)).rank = 1 :=
  (rank_endCompletionLisseFunctor_obj k ℓ _).symm.trans
    (completedUnramifiedLine_rank_monodromy k ℓ χ .zero).1

/-- The henselian unramified line of `χ` has scalar monodromy given by the transported
character (`unramifiedLineMonodromy`). -/
theorem endUnramifiedLine_monodromy (χ : ladicUnramifiedCharacters X ΩX ℓ) (g : Gal(ΩK/K))
    (v : ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint K ΩK)
      (endUnramifiedLine k ℓ χ)) :
    fieldMonodromy ℓ K ΩK (endUnramifiedLine k ℓ χ) g v =
      (endUnramifiedCharacter k ℓ χ g : E) • v := by
  obtain ⟨σ, rfl⟩ := (henselianCompletionGalois k).surjective g
  rw [endUnramifiedCharacter_completionRestriction]
  exact (unramifiedLineMonodromy k ℓ χ).2.1 .zero σ v

/-- After restriction to the completed Galois group, the monodromy of the tensor product with the
henselian unramified line of `χ` is the twist by `χ`. -/
def endUnramifiedLineTensorRestrictEquiv (χ : ladicUnramifiedCharacters X ΩX ℓ)
    (V : ProEtale.LisseSheaf ℓ (Spec (.of K))) :
    FiniteRepresentation.Equiv
      ((fieldMonodromyRepresentation ℓ K ΩK
        (fieldLisseTensor ℓ V (endUnramifiedLine k ℓ χ))).restrict (completionRestriction k))
      (FiniteRepresentation.twist χ.val.toMonoidHom
        ((fieldMonodromyRepresentation ℓ K ΩK V).restrict (completionRestriction k))) :=
  (restrictEquiv (completionRestriction k)
    (fieldMonodromyTensorLineEquiv ℓ V (endUnramifiedLine k ℓ χ)
      (endUnramifiedCharacter k ℓ χ) (endUnramifiedLine_rank k ℓ χ)
      (endUnramifiedLine_monodromy k ℓ χ))).trans
    (restrictTwistEquiv (completionRestriction k) (endUnramifiedCharacter k ℓ χ)
      χ.val.toMonoidHom (endUnramifiedCharacter_completionRestriction k ℓ χ) _)

end Line

section TwistLaw

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]

local notation "X" => LaurentSeries k
local notation "ΩX" => SeparableClosure X
local notation "K" => endField k
local notation "ΩK" => endGenericClosure k
local notation "P" => endCompletionSimpleEquivalence k ℓ

/-- The henselian preimage of `G ⊗ L`, for the completed unramified line `L` of `χ`, is isomorphic
to the tensor product of the henselian preimage of `G` with the henselian unramified line. -/
theorem nonempty_iso_completedPreimage_tensor (χ : ladicUnramifiedCharacters X ΩX ℓ)
    (G : SimpleFieldLisseSheaves ℓ X)
    (hT : Simple (fieldLisseTensor ℓ G.obj (completedUnramifiedLine k ℓ χ .zero))) :
    Nonempty (((P).inverse.obj
        ⟨fieldLisseTensor ℓ G.obj (completedUnramifiedLine k ℓ χ .zero), hT⟩).obj ≅
      fieldLisseTensor ℓ ((P).inverse.obj G).obj (endUnramifiedLine k ℓ χ)) := by
  let T : SimpleFieldLisseSheaves ℓ X :=
    ⟨fieldLisseTensor ℓ G.obj (completedUnramifiedLine k ℓ χ .zero), hT⟩
  let HG := ((P).inverse.obj G).obj
  let HT := ((P).inverse.obj T).obj
  rw [← nonempty_iso_endCompletionLisseFunctor_obj_iff]
  let FX := fieldMonodromyFunctor ℓ X ΩX
  let : FX.Full := fieldMonodromyFunctor_full ℓ (fieldGaloisToAut_isHomeomorph X ΩX).surjective
  let : FX.Faithful := fieldMonodromyFunctor_faithful ℓ X ΩX
  exact ⟨FX.preimageIso (isoOfEquiv
    ((endCompletionMonodromyEquiv k ℓ HT).symm.trans
      ((completedSimpleMonodromyEquiv T).symm.trans
        ((completedUnramifiedLineTensorEquiv k ℓ χ .zero G.obj).trans
          ((FiniteRepresentation.twistEquiv χ.val.toMonoidHom
              (completedSimpleMonodromyEquiv G)).trans
            ((endUnramifiedLineTensorRestrictEquiv k ℓ χ HG).symm.trans
              (endCompletionMonodromyEquiv k ℓ _)))))))⟩

variable [Fact (ringChar k ≠ ℓ)]

/-- **Twist law.** If `e` lifts `F^(0,∞')` for a system `S` and the local Fourier stalks commute
with unramified twists, the local Fourier functor on the simple lisse sheaves of `LaurentSeries k`
commutes with tensoring by the completed unramified line of `χ`. -/
theorem localFourierCompletedSimpleFunctor_tensor
    (e : LocalFourierEndLisse k ℓ .zero ≌ LocalFourierSlopeLisse k ℓ)
    (hIrr : PreservesIrreducibleMonodromy k ℓ e)
    {ψ : AddChar k (PadicAlgCl ℓ)} {S : LocalFourierSystem k}
    (hLift : IsLocalFourierLisseLift ℓ ψ .zeroInfinity S (𝟭 _)
      (e.functor ⋙ ObjectProperty.ι (endLisseSlopesLessThanOne k ℓ)))
    (hTw : LocalFourierUnramifiedTwistStatement.{u})
    (χ : ladicUnramifiedCharacters X ΩX ℓ) (G : SimpleFieldLisseSheaves ℓ X)
    (hT : Simple (fieldLisseTensor ℓ G.obj (completedUnramifiedLine k ℓ χ .zero))) :
    Nonempty (((localFourierCompletedSimpleFunctor e hIrr).obj
        ⟨fieldLisseTensor ℓ G.obj (completedUnramifiedLine k ℓ χ .zero), hT⟩).obj ≅
      fieldLisseTensor ℓ ((localFourierCompletedSimpleFunctor e hIrr).obj G).obj
        (completedUnramifiedLine k ℓ χ .zero)) := by
  obtain ⟨θ, hθ, -⟩ := hLift
  let T : SimpleFieldLisseSheaves ℓ X :=
    ⟨fieldLisseTensor ℓ G.obj (completedUnramifiedLine k ℓ χ .zero), hT⟩
  let HG := ((P).inverse.obj G).obj
  let HT := ((P).inverse.obj T).obj
  let LK := endUnramifiedLine k ℓ χ
  obtain ⟨i⟩ := nonempty_iso_completedPreimage_tensor χ G hT
  obtain ⟨τ, hτ⟩ := hTw k ℓ ψ .zeroInfinity S χ HG
  let FK := fieldMonodromyFunctor ℓ K ΩK
  let eI : FiniteRepresentation.Equiv
      (fieldMonodromyRepresentation ℓ K ΩK (e.functor.obj HT).obj)
      (fieldMonodromyRepresentation ℓ K ΩK (e.functor.obj (fieldLisseTensor ℓ HG LK)).obj) :=
    equivOfIso (FK.mapIso ((ObjectProperty.ι _).mapIso (e.functor.mapIso i)))
  let eτ := IsLocalFourierStalkIdentification.twistEquiv (completionRestriction k)
    (hθ (fieldLisseTensor ℓ HG LK)) (hθ HG) τ χ.val.toMonoidHom hτ
  let FX := fieldMonodromyFunctor ℓ X ΩX
  let : FX.Full := fieldMonodromyFunctor_full ℓ (fieldGaloisToAut_isHomeomorph X ΩX).surjective
  let : FX.Faithful := fieldMonodromyFunctor_faithful ℓ X ΩX
  exact ⟨FX.preimageIso (isoOfEquiv
    ((localFourierCompletedMonodromyEquiv e hIrr T).trans
      ((restrictEquiv (completionRestriction k) eI).trans
        (eτ.trans
          ((FiniteRepresentation.twistEquiv χ.val.toMonoidHom
              (localFourierCompletedMonodromyEquiv e hIrr G).symm).trans
            (completedUnramifiedLineTensorEquiv k ℓ χ .zero _).symm)))))⟩

/-- **The five local Fourier laws.** For a nontrivial `ψ` and a system `S`, an equivalence `e`
lifting `F^(0,∞')` and preserving irreducible monodromy gives a functor on the simple lisse
sheaves of `LaurentSeries k` with all the properties of `HasLocalFourierClassLaws`, given the
rank and Swan statement and the unramified twist statement for the local Fourier stalks. -/
theorem hasLocalFourierClassLaws_localFourierCompletedSimpleFunctor
    (e : LocalFourierEndLisse k ℓ .zero ≌ LocalFourierSlopeLisse k ℓ)
    (hIrr : PreservesIrreducibleMonodromy k ℓ e)
    (hRS : LocalFourierZeroInfinityRankSwanStatement.{u})
    {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1) {S : LocalFourierSystem k}
    (hLift : IsLocalFourierLisseLift ℓ ψ .zeroInfinity S (𝟭 _)
      (e.functor ⋙ ObjectProperty.ι (endLisseSlopesLessThanOne k ℓ)))
    (hTw : LocalFourierUnramifiedTwistStatement.{u}) :
    HasLocalFourierClassLaws X ΩX ℓ (localFourierCompletedSimpleFunctor e hIrr) :=
  ⟨inferInstance, inferInstance,
    localFourierCompletedSimpleFunctor_rank_swan e hIrr hRS hψ hLift,
    localFourierCompletedSimpleFunctor_essImage e hIrr,
    fun χ => ⟨completedUnramifiedLine k ℓ χ .zero,
      (completedUnramifiedLine_rank_monodromy k ℓ χ .zero).1,
      (completedUnramifiedLine_rank_monodromy k ℓ χ .zero).2,
      fun G => localFourierCompletedSimpleFunctor_tensor e hIrr hLift hTw χ G _⟩⟩

end TwistLaw

/-- Every finite field carries a nontrivial additive character with values in `ℚ̄_ℓ`: a
primitive `p`-th root of unity composed with the trace to the prime field. -/
theorem exists_addChar_padicAlgCl_ne_one (k : Type*) [Field k] [Finite k] (ℓ : ℕ)
    [Fact ℓ.Prime] : ∃ ψ : AddChar k (PadicAlgCl ℓ), ψ ≠ 1 := by
  classical
  let p := ringChar k
  have hp : Fact p.Prime := ⟨CharP.char_is_prime k _⟩
  have : NeZero p := ⟨hp.1.ne_zero⟩
  have : NeZero (p : ℚ_[ℓ]) := ⟨Nat.cast_ne_zero.mpr hp.1.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl ℓ) p
  let : Algebra (ZMod p) k := ZMod.algebra _ _
  have hprim := AddChar.zmodChar_primitive_of_primitive_root p hζ
  refine ⟨(AddChar.zmodChar p ((IsPrimitiveRoot.iff_def ζ p).mp hζ).left).compAddMonoidHom
    (Algebra.trace (ZMod p) k).toAddMonoidHom, ?_⟩
  obtain ⟨a, ha⟩ := FiniteField.trace_to_zmod_nondegenerate k one_ne_zero
  rw [one_mul] at ha
  exact AddChar.ne_one_iff.2 ⟨a, fun hf => ha ((hprim.zmod_char_eq_one_iff p _).mp hf)⟩

/-- **Laumon's rank-shift bijection, conditionally.** The local Fourier equivalence, its rank and
Swan formula, the concentration statement (which supplies a compatible system) and the
compatibility of the local Fourier stalks with unramified twists imply
`LaumonLadicTwistBijectionStatement`. -/
theorem laumonLadicTwistBijection_of_localFourier
    (hEq : LocalFourierEquivalenceStatement.{u})
    (hRS : LocalFourierZeroInfinityRankSwanStatement.{u})
    (hConc : LocalFourierConcentrationStatement.{u})
    (hTw : LocalFourierUnramifiedTwistStatement.{u}) :
    LaumonLadicTwistBijectionStatement.{u, uV} := by
  apply laumonLadicTwistBijection_of_simpleLisseFunctor transportedLadicSwan
  intro 𝓀 _ _ ℓ _ hℓ
  let : Fintype 𝓀 := Fintype.ofFinite 𝓀
  have : Fact (ringChar 𝓀 ≠ ℓ) :=
    ⟨fun h => hℓ (by rw [← h]; exact ringChar.Nat.cast_ringChar)⟩
  obtain ⟨ψ, hψ⟩ := exists_addChar_padicAlgCl_ne_one 𝓀 ℓ
  obtain ⟨S, -⟩ := hConc 𝓀 ℓ ψ hψ
  obtain ⟨e, -, hLift, -, -, hIrr⟩ := hEq 𝓀 ℓ ψ hψ S
  exact ⟨localFourierCompletedSimpleFunctor e hIrr,
    hasLocalFourierClassLaws_localFourierCompletedSimpleFunctor e hIrr hRS hψ hLift hTw⟩

end Langlands.Henniart.Laumon
