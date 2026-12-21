import Langlands.Stabilization.Spectral.AdelicSpectralLabel
import Langlands.TraceFormula.CyclicFixedTypeTraceExpansionStatement

/-! # Compact types and trace support of adelic representations -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

open Global Global.AdelicGroupPoints TraceFormula

universe v

/-- Restrictions on the left and right types. Each side can be a direct sum
of a finite number of compact types. -/
structure TestTypes (C : Type) [Group C] [TopologicalSpace C] where
  left : CompactTypeData C
  right : CompactTypeData C

namespace TestTypes

variable {C A : Type} [Group C] [TopologicalSpace C] [Group A] (j : C →* A)

/-- Left translation acting on functions of the group coordinate. -/
def leftAction : Representation ℂ C (A → ℂ) where
  toFun k :=
    { toFun := fun f x => f ((j k)⁻¹ * x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; simp
  map_mul' k l := by ext f x; simp [mul_assoc]

/-- Right translation acting on functions of the group coordinate. -/
def rightAction : Representation ℂ C (A → ℂ) where
  toFun k :=
    { toFun := fun f x => f (x * j k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; simp
  map_mul' k l := by ext f x; simp [mul_assoc]

/-- Membership in the two type spans for the homomorphism `j`. -/
def Contains (T : TestTypes C) (f : A → ℂ) : Prop :=
  f ∈ T.left.span (leftAction j) ∧ f ∈ T.right.span (rightAction j)

end TestTypes

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

local notation "A" => AdelicGroupPoints F G

/-- The finite-place group at the displayed finite places, embedded with
identity coordinates at infinity and at all other finite places. -/
def displayedFinite (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    (V : Finset (FinitePlace F)) : Subgroup (AdelicGroupPoints F G) :=
  (infinite F G).toMonoidHom.ker ⊓ ⨅ p ∉ V, (atPlace F G (.inr p)).toMonoidHom.ker

variable [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G}

/-- The inclusion of the compact at infinity. -/
def AdelicTwist.infiniteCompact (D : AdelicTwist F G) : D.K →* A :=
  (ofInfinite F G).toMonoidHom.comp D.K.subtype

/-- Product of the chosen compact at infinity and levels at all finite places. -/
def AdelicLevels.full (K : AdelicLevels F G) (D : AdelicTwist F G) : Subgroup A :=
  D.K.comap (infinite F G).toMonoidHom ⊓
    ⨅ p : FinitePlace F, (K.L p).toSubgroup.comap (atPlace F G (.inr p)).toMonoidHom

/-- Compact at infinity and at the displayed finite places only. -/
def AdelicLevels.displayed (K : AdelicLevels F G) (D : AdelicTwist F G)
    (V : Finset (FinitePlace F)) : Subgroup A :=
  K.full D ⊓ ⨅ p ∉ V, (atPlace F G (.inr p)).toMonoidHom.ker

namespace AdelicOmegaRep

variable (π : AdelicOmegaRep.{0,v} D)

/-- The trace does not vanish identically on the indicated test space. -/
def TraceOnTypes {C : Type} [Group C] [TopologicalSpace C]
    (j : C →* A) (T : TestTypes C) : Prop :=
  ∃ f : D.Test, T.Contains j f.val ∧ π.character f ≠ 0

/-- Occurrence of at least one of the specified infinite compact types
in the underlying ordinary representation. -/
def HasInfiniteType (T : CompactTypeData D.K) : Prop :=
  ∃ f : T.representation.IntertwiningMap (π.ordinary.comp D.infiniteCompact), f ≠ 0

/-- Nonvanishing on tests bi-invariant at the displayed finite places. -/
def TraceAtLevel (V : Finset (FinitePlace F)) (J : OpenSubgroup (displayedFinite F G V)) : Prop :=
  ∃ f : D.Test, (∀ k ∈ J, ∀ x : A,
    f.val (k.val * x) = f.val x ∧ f.val (x * k.val) = f.val x) ∧ π.character f ≠ 0

end AdelicOmegaRep

end Langlands.Stabilization.Spectral
