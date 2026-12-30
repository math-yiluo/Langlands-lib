import Langlands.Endoscopy.GlobalPacket.AdjointBlocks
import Langlands.Endoscopy.GlobalPacket.SelectionProof

/-! # The adjoint and block tests on the same restricted occurrence -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField
namespace Langlands.Endoscopy.GlobalPacket
open Langlands.Global Packet Parameter Generic Langlands.Stabilization.StandardModel
open ParameterImage Adjoint
universe u f w p q v t r

namespace Adjoint

/-- Test the source component character on every lift of a legal vector. -/
def SourceTest {W : Type w} [Group W] {L : MatrixLGroup W} {P : Type p} [Group P]
    {ψ : ParameterImage L P} {T : ψ.AdjointBasis} {F : Type f} [Field F] [NumberField F]
    {E : Type u} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s : Blocks c} (M : Model s T) (R : RootNumbers T F)
    {K : Place F → Type v} [∀ a, Fintype (K a)] {Irr : Place F → Type t}
    (D : ∀ a, Localization s (K a))
    {Q : ∀ a, PairedPacket.{t,v,r} (Irr a) (D a).family.Full} (π : Restricted Q)
    (legal : A s.Index → Prop) : Prop :=
  ∀ x, legal x → ∀ g, M.Lift x g → Localization.pairing D π (s.family.centralRelations.mkQ x) =
    ((R.epsilon (ψ.proj g) : ℤ) : ℂ)

/-- The comparison for all lifts and its consequences on each component domain. -/
def Comparison {W : Type w} [Group W] {L : MatrixLGroup W} {P : Type p} [Group P]
    {ψ : ParameterImage L P} {T : ψ.AdjointBasis} {F : Type f} [Field F] [NumberField F]
    {E : Type u} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s : Blocks c} (M : Model s T) (R : RootNumbers T F)
    {C : PairFactors s} (h : C.Signs) : Prop :=
  (∀ x g, M.Lift x g →
    R.value g = h.epsilon (s.family.centralRelations.mkQ x) ∧
    ((R.epsilon (ψ.proj g) : ℤ) : ℂ) =
      ∏ i with x i ≠ 0, ∏ j ∈ Finset.univ.erase i,
        C.root i j ^ min (i.val.n : ℕ) (j.val.n : ℕ)) ∧
  ∀ {K : Place F → Type v} [∀ a, Fintype (K a)] {Irr : Place F → Type t}
    (D : ∀ a, Localization s (K a))
    {Q : ∀ a, PairedPacket.{t,v,r} (Irr a) (D a).family.Full} (π : Restricted Q),
    (M.Presents (fun _ => True) →
      (SourceTest M R D π (fun _ => True) ↔ Selected D π h)) ∧
    (M.Presents (fun x => x ∈ s.family.plus) →
      (SourceTest M R D π (fun x => x ∈ s.family.plus) ↔ SelectedSp D π h) ∧
      (s.family.det (z s.Index) = 1 → (SelectedSp D π h ↔ Selected D π h)) ∧
      ∀ hz : s.family.det (z s.Index) = 0,
        (SourceTest M R D π (fun x => x ∈ s.family.plus) ↔ SelectedEven D π h hz) ∧
        (SelectedEven D π h hz ↔ ∃ a, RowTest (R := C) D π a))

/-- The common-twist calculation for the two lengths 2 and 1 in rank three.
The Hecke character and the specified analytic values are inputs. -/
def ThreeTest : Prop :=
  ∀ {F : Type f} [Field F] [NumberField F] {E : Type u} [Field E] [NumberField E]
    [Algebra F E] (d : Unitary.Datum F E), d.κ = 1 →
    ∀ (χ : HeckeCharacter E) (root : HeckeCharacter E → ℂ), χ.IsUnitary →
      HeckeCharacter.comap d.conj.toRingEquiv χ = χ⁻¹ →
      (∀ a : IdeleClasses F, (χ ^ 2) (AdelicFunctoriality.ideleClassInclusion a) = 1) →
      root χ = 1 → root (χ ^ 3) = -1 → root (HeckeCharacter.comap d.conj.toRingEquiv χ) = root χ →
      let c := HeckeCharacter.comap d.conj.toRingEquiv
      let η := (χ ^ 2)⁻¹
      d.parity 3 = 1 ∧ η.IsUnitary ∧ c η = η⁻¹ ∧
      (∀ a : IdeleClasses F, η (AdelicFunctoriality.ideleClassInclusion a) = 1) ∧
      χ * η = χ⁻¹ ∧ χ ^ 2 * η = 1 ∧
      (∀ α β : HeckeCharacter E, (α * η) * c (β * η) = α * c β) ∧
      χ * c (χ ^ 2) = χ⁻¹ ∧ root (χ * c (χ ^ 2)) = 1 ∧
      root ((χ * η) * c (χ ^ 2 * η)) = 1 ∧
      root (χ * χ ^ 2) = -1 ∧ root ((χ * η) * (χ ^ 2 * η)) = 1

end Adjoint

/-- The ordinary comparison, Mok's comparison using the conjugated second
class, and the common-twist test. -/
def AdjointSelectionStatement : Prop :=
  (∀ {E : Type u} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {W : Type w} [Group W] {L : MatrixLGroup W} {P : Type p} [Group P]
    {ψ : ParameterImage L P} {T : ψ.AdjointBasis} {s : Blocks (RingEquiv.refl E)}
    {A₁ : AdditiveData E} (B : SourcePairs.{u,q} A₁ s) (law : B.Laws)
    (M : Model s T) (R : RootNumbers T E) (U : OrdinaryData s P),
    M.Rectangles U.rankin → U.Compatible B R → Orthogonal B →
      Comparison.{u,u,w,p,v,t,r} M R (B.signs law)) ∧
  (∀ {F : Type f} [Field F] [NumberField F] {E : Type u} [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)]
    {W : Type w} [Group W] {L : MatrixLGroup W} {P : Type p} [Group P]
    {ψ : ParameterImage L P} {T : ψ.AdjointBasis}
    (d : Unitary.Datum F E) {s : Blocks d.conj.toRingEquiv}
    (A₀ : AdditiveData F) {A₁ : AdditiveData E} (B : SourcePairs.{u,q} A₁ s) (law : B.Laws)
    (M : Model s T) (R : RootNumbers T F) (U : UnitaryData d s P),
    M.Rectangles U.rankin → U.Compatible A₀ B R → Orthogonal B →
      Comparison.{u,f,w,p,v,t,r} M R (B.signs law)) ∧
  ThreeTest.{u,f}

end Langlands.Endoscopy.GlobalPacket
