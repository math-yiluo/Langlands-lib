import Langlands.GroupTheory.ExtensionCentralPushout
import Mathlib.Topology.Algebra.Group.Extension
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Covering.Quotient
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! # Finite pushouts and genuine characters of central covers -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open GroupTheory

universe u v w z

variable {A : Type u} {E : Type v} {B : Type w} [Group A] [Group E] [Group B]
  {n : ℕ}

/-- Genuine functions for a specified kernel map and the standard complex embedding. -/
abbrev GenuineFunction (i : rootsOfUnity n ℂ →* E) (X : Type z) [MulAction ℂˣ X] :=
  {f : E → X // ∀ a e, f (i a * e) = (a : ℂˣ) • f e}

/-- Anti-genuine functions transform by the inverse embedding. -/
abbrev AntiGenuineFunction (i : rootsOfUnity n ℂ →* E) (X : Type z) [MulAction ℂˣ X] :=
  {f : E → X // ∀ a e, f (i a * e) = (a : ℂˣ)⁻¹ • f e}

/-- Continuous complex characters with specified restriction. -/
abbrev CharacterOver [TopologicalSpace E] (i : A →* E) (ε : A →* ℂˣ) :=
  {χ : E →ₜ* ℂˣ // ∀ a, χ (i a) = ε a}

/-- Continuous genuine characters, allowing nonunitary values away from the kernel. -/
abbrev GenuineCharacter [TopologicalSpace E] (i : rootsOfUnity n ℂ →* E) :=
  CharacterOver i (rootsOfUnity n ℂ).subtype

variable [TopologicalSpace A] (S : GroupExtension A E B) (hS : S.inl.range ≤ Subgroup.center E)
  (x : A →ₜ* rootsOfUnity n ℂ)

/-- The given character as a homomorphism to the centre. -/
def centreCharacter : A →* Subgroup.center (rootsOfUnity n ℂ) :=
  x.toMonoidHom.codRestrict _ fun a => Subgroup.mem_center_iff.mpr (fun b => mul_comm b (x a))

/-- Push out a central extension along the finite character, with the quotient topology. -/
abbrev FinitePushout := CentralPushout S hS (centreCharacter x)

/-- The resulting extension by the full group of roots of unity. -/
abbrev finiteExtension : GroupExtension (rootsOfUnity n ℂ) (FinitePushout S hS x) B :=
  centralPushoutExtension S hS (centreCharacter x)

/-- The map to the finite cover from the original cover. -/
abbrev toFinitePushout : E →* FinitePushout S hS x :=
  centralPushoutFromOld S hS (centreCharacter x)

/-- Topological extension and genuine character comparison for the finite pushout
of (2.1.1), abstracted over its input extension. -/
def FinitePushoutStatement : Prop :=
  ∀ (K : Type u) (P : Type v) (G : Type w) [CommGroup K] [Group P] [Group G]
    [TopologicalSpace K] [TopologicalSpace P] [TopologicalSpace G]
    [IsTopologicalGroup K] [IsTopologicalGroup P] [IsTopologicalGroup G]
    [T2Space K] [T2Space P] [T2Space G] [CompactSpace K] [LocallyCompactSpace P]
    (D : GroupExtension K P G) (hD : D.inl.range ≤ Subgroup.center P)
    (_ : TopologicalGroup.IsSES D.inl D.rightHom) (m : ℕ) [NeZero m]
    (χ : K →ₜ* rootsOfUnity m ℂ),
    let R := finiteExtension D hD χ
    IsTopologicalGroup (FinitePushout D hD χ) ∧ T2Space (FinitePushout D hD χ) ∧
    LocallyCompactSpace (FinitePushout D hD χ) ∧ R.inl.range ≤ Subgroup.center _ ∧
    TopologicalGroup.IsSES R.inl R.rightHom ∧ IsCoveringMap R.rightHom ∧
    Continuous (toFinitePushout D hD χ) ∧
    (∀ k, toFinitePushout D hD χ (D.inl k) = R.inl (χ k)) ∧
    ∃ e : GenuineCharacter R.inl ≃
        CharacterOver D.inl ((rootsOfUnity m ℂ).subtype.comp χ.toMonoidHom),
      ∀ θ p, (e θ).val p = θ.val (toFinitePushout D hD χ p)

end Langlands.Endoscopy.Cover
