import Langlands.Representation.RealReductive.Bridge.HarishChandraTransport
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeRepresentationBridgeProof
import Langlands.Representation.RealReductive.HarishChandraSpaceDense

/-! # Infinitesimal characters of Harris representations from Harish-Chandra modules of the
similitude group -/

noncomputable section

open Langlands.Shimura Langlands.Shimura.KottwitzReal

set_option autoImplicit false

namespace Langlands.RealReductive.Bridge

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- On a nonzero module, scalar operators determine their scalars. -/
theorem smul_one_eq_smul_one_iff {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (a c : ℂ) : (a • 1 : Module.End ℂ V) = c • 1 ↔ a = c := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hv' := LinearMap.congr_fun h v
  simp only [LinearMap.smul_apply, Module.End.one_apply] at hv'
  exact smul_left_injective ℂ hv hv'

/-- A dense set in a nonzero `T₁` space has a nonzero element. -/
theorem exists_ne_zero_mem_of_dense {X : Type*} [TopologicalSpace X] [T1Space X] [Zero X]
    [Nontrivial X] {S : Set X} (hS : Dense S) : ∃ x ∈ S, x ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  obtain ⟨x, hx0, hxS⟩ := hS.inter_open_nonempty {0}ᶜ isOpen_compl_singleton ⟨v, hv⟩
  exact ⟨x, hxS, hx0⟩

local notation "R" => harrisSimilitude D C
local notation "Z𝔤" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra)

/-- The enveloping centre of the Harris Lie algebra mapped to the enveloping centre of the
similitude group through `harrisSimilitudeComplexLieEquiv`. -/
def harrisEnvelopingCenterMap (z : Z𝔤) :
    letI : Module.Finite ℚ A := D.finite_rat
    (R).envelopingCenter :=
  letI : Module.Finite ℚ A := D.finite_rat
  ⟨envelopingHom (harrisSimilitudeComplexLieEquiv D C).toLieHom z,
    envelopingHom_mem_center (harrisSimilitudeComplexLieEquiv D C) z.2⟩

/-- If the Harish-Chandra space of the Hilbert representation of `P` is its finite part, and a
Harish-Chandra module structure on it matches `P.lie` through
`harrisSimilitudeComplexLieEquiv`, then a specified infinitesimal character `ξ` of that
structure gives the action of the Harris enveloping centre on the finite part. -/
theorem RealRepresentation.lift_center_eq_of_hasSpecifiedInfinitesimalCharacter
    (P : RealRepresentation.{u,v,w,h} D C) :
    letI : Module.Finite ℚ A := D.finite_rat
    (∀ x : P.Space,
      x ∈ harishChandraSpace R (harrisHilbertRepresentation D C P).toFrechet ↔
        x ∈ P.finitePart.toSubmodule) →
    ∀ {dπ : (R).complexLieAlgebra →ₗ⁅ℂ⁆
      Module.End ℂ (harishChandraSpace R (harrisHilbertRepresentation D C P).toFrechet)},
    (∀ (z : D.complexLieAlgebra)
      (x : harishChandraSpace R (harrisHilbertRepresentation D C P).toFrechet)
      (hx : (x.1 : P.Space) ∈ P.finitePart.toSubmodule),
      ((dπ (harrisSimilitudeComplexLieEquiv D C z) x).1 : P.Space) =
        (P.lie z ⟨x.1, hx⟩ : P.Space)) →
    ∀ {ξ : (R).envelopingCenter →ₐ[ℂ] ℂ}, HasSpecifiedInfinitesimalCharacter R dπ ξ →
    ∀ z : Z𝔤,
    UniversalEnvelopingAlgebra.lift ℂ P.lie z = ξ (harrisEnvelopingCenterMap D C z) • 1 := by
  let : Module.Finite ℚ A := D.finite_rat
  intro hmem dπ hlie ξ hξ z
  let f : P.finitePart.toSubmodule →ₗ[ℂ]
      harishChandraSpace R (harrisHilbertRepresentation D C P).toFrechet :=
    { toFun := fun x => ⟨x.1, (hmem x.1).mpr x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective f := by
    intro x y hxy
    have h := congrArg Subtype.val hxy
    exact Subtype.ext h
  refine lift_eq_smul_one_of_intertwines (harrisSimilitudeComplexLieEquiv D C).toLieHom
    P.lie dπ f (fun Y x => Subtype.ext (hlie Y (f x) x.2).symm) hinj z _ ?_
  exact (hξ (harrisEnvelopingCenterMap D C z)).trans (Algebra.algebraMap_eq_smul_one _)

/-- If the Harish-Chandra space of the Hilbert representation of `P` is its finite part, the
finite part is nonzero: the Harish-Chandra space is dense (`dense_harishChandraSpace`) in the
nonzero space of the irreducible `P`. -/
theorem RealRepresentation.nontrivial_finitePart_of_harishChandraSpace
    (P : RealRepresentation.{u,v,w,h} D C) :
    letI : Module.Finite ℚ A := D.finite_rat
    (∀ x : P.Space,
      x ∈ harishChandraSpace R (harrisHilbertRepresentation D C P).toFrechet ↔
        x ∈ P.finitePart.toSubmodule) →
    Nontrivial P.finitePart.toSubmodule := by
  let : Module.Finite ℚ A := D.finite_rat
  intro hmem
  have : Nontrivial P.Space := P.irreducible.1
  have hd : Dense {x : P.Space | x ∈ P.finitePart.toSubmodule} :=
    Dense.mono (fun x hx => (hmem x).mp hx)
      (dense_harishChandraSpace R (harrisHilbertRepresentation D C P).toFrechet)
  obtain ⟨x, hx, hx0⟩ := exists_ne_zero_mem_of_dense hd
  exact ⟨⟨⟨x, hx⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩⟩

/-- Two Harris representations with nonzero finite parts, on which an element of the
enveloping centre acts by the same scalar, satisfy the same scalar conditions for it. -/
theorem RealRepresentation.lift_eq_smul_one_iff_of_eq (P Q : RealRepresentation.{u,v,w,h} D C)
    [Nontrivial P.finitePart.toSubmodule] [Nontrivial Q.finitePart.toSubmodule] (z : Z𝔤) (a : ℂ)
    (hP : UniversalEnvelopingAlgebra.lift ℂ P.lie z = a • 1)
    (hQ : UniversalEnvelopingAlgebra.lift ℂ Q.lie z = a • 1) (c : ℂ) :
    UniversalEnvelopingAlgebra.lift ℂ Q.lie z = c • 1 ↔
      UniversalEnvelopingAlgebra.lift ℂ P.lie z = c • 1 := by
  rw [hP, hQ, smul_one_eq_smul_one_iff, smul_one_eq_smul_one_iff]

/-- A Harris representation on which the positive scalars act by a character, embedded by an
intertwining isometry in a Hilbert representation of the similitude group that realizes a module
with infinitesimal character `ξ`, has a nonzero finite part, on which the enveloping centre acts
through `ξ`. The Harish-Chandra module structure is the one of the representation clause of the
similitude bridge (`harrisSimilitudeRepresentationBridge`). -/
theorem RealRepresentation.lift_center_eq_of_isOfHilbertRepresentation
    (P : RealRepresentation.{u,v,w,h} D C)
    (hψ : ∃ ψ : positiveRealScalars →* ℂˣ, ∀ (r : positiveRealScalars) (x : P.Space),
      P.action (scalarPoint D.rationalInvolution r.val) x = (ψ r : ℂ) • x) :
    letI : Module.Finite ℚ A := D.finite_rat
    ∀ {X : GKModule R}
      {π : HilbertRepresentation (AlgebraInvolution.Points D.rationalInvolution ℝ)},
      X.IsOfHilbertRepresentation π → ∀ {ξ : (R).envelopingCenter →ₐ[ℂ] ℂ},
      X.HasInfinitesimalCharacter ξ → ∀ ι : P.Space →ₗᵢ[ℂ] π.Space,
      (∀ g x, ι (P.action g x) = π.action g (ι x)) →
      Nontrivial P.finitePart.toSubmodule ∧
        ∀ z : Z𝔤, UniversalEnvelopingAlgebra.lift ℂ P.lie z =
          ξ (harrisEnvelopingCenterMap D C z) • 1 := by
  let : Module.Finite ℚ A := D.finite_rat
  intro X π hX ξ hξ ι hι
  have h3 := (harrisSimilitudeRepresentationBridge.{u,v,w,h,h} D C).2.2 P hψ
  obtain ⟨hmem, ρ, dπ, hHC, hlie⟩ := h3
  have hdπ : HasSpecifiedInfinitesimalCharacter R dπ ξ :=
    GKModule.hasSpecifiedInfinitesimalCharacter_of_linearIsometry hX hξ
      (π₂ := harrisHilbertRepresentation D C P) ι hι hHC
  exact ⟨RealRepresentation.nontrivial_finitePart_of_harishChandraSpace D C P hmem,
    RealRepresentation.lift_center_eq_of_hasSpecifiedInfinitesimalCharacter D C P hmem hlie hdπ⟩

end Langlands.RealReductive.Bridge
