import Langlands.Shimura.PEL.PolarizedWeilLevelWitness
import Mathlib.CategoryTheory.IsomorphismClasses

/-! # The groupoid of rational isogeny witnesses with polarized Weil levels -/

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Langlands.Shimura.PEL.PolarizedWeilLevel

open Langlands.AbelianScheme Langlands.AbelianScheme.Tate
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open GroupScheme.Tate (Index)

variable (preservation : pullbackTensorComparisonIsIsoStatement.{u})
  (composition : PullbackTensorCompositionStatement.{u})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{u})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{u})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{u})
  (symmetry : PullbackTensorSymmetryStatement.{u})
  (stability : PicardZeroPullbackStatement.{u})
  (square : MumfordBundlePicardZeroStatement.{u})
  (universality : PicardZeroUniversalBaseChangeStatement.{u})
  (S : Scheme.{u}) (D : Type v) [Ring D] [Algebra ℚ D] [StarRing D]

variable {S D}
  (compatibility : RelativeFiniteWeilTransitionStatement.{u})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (V : Type w) [AddCommGroup V] [Module ℚ V] [Module D V] [IsScalarTower ℚ D V]
  (ψ : LinearMap.BilinForm ℚ V)
  {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ S)
  (hs : ∀ Y : Cover S, Finite (Fiber s Y))
  (htor : TorsionFiniteEtaleStatement.{u})
  (hu : ∀ n : Index (fun _ => True), IsUnit (n.val : Γ(S, ⊤)))
  [hμfin : ∀ n : Index (fun _ => True), IsFinite (mu S n.val).X.hom]
  [hμet : ∀ n : Index (fun _ => True), Etale (mu S n.val).X.hom]
  [QuasiSeparatedSpace S]

local notation "LevelIndex" => FiniteAdelicScalarExtensionLevel D V ψ

local notation "Data" => LevelData preservation composition unitCoherence associativity
  comparison symmetry stability square universality compatibility h V ψ s hs htor hu

variable (additivity : PairAdditivity preservation composition unitCoherence associativity
  comparison symmetry stability square universality (S := S) (D := D))

local notation "Mult" => Multiple preservation composition unitCoherence associativity
  comparison symmetry stability square universality additivity

local notation "transport" => levelIso preservation composition unitCoherence associativity
  comparison symmetry stability square universality compatibility h V ψ s hs htor hu additivity



/-- Actual polarized rational actions with an invariant Weil level orbit. -/
structure LevelGroupoid (_ : PairAdditivity preservation composition unitCoherence associativity
    comparison symmetry stability square universality (S := S) (D := D)) (K : LevelIndex) where
  representative : Data K

local notation "G" => LevelGroupoid (D := D) preservation composition unitCoherence associativity
  comparison symmetry stability square universality compatibility h V ψ s hs htor hu additivity

/-- An equivariant rational isomorphism carrying the polarization up to a multiplier
and transporting the actual level orbit. -/
abbrev LevelWitness {K : LevelIndex} (X Y : G K) : Type u := by
  let x : Data K := X.representative
  let y : Data K := Y.representative
  exact {e : x.1.actionObj ≅ y.1.actionObj //
    ∃ (q : ℚˣ) (he : Mult x.1 y.1 q e), transport x.1 y.1 K q e he x.2 = y.2}

local notation "Witness" => LevelWitness (D := D) preservation composition unitCoherence associativity
  comparison symmetry stability square universality compatibility h V ψ s hs htor hu additivity

/-- Composition and inversion of level-preserving rational isomorphisms give the groupoid. -/
instance levelGroupoid {K : LevelIndex} : Groupoid (G K) where
  Hom := Witness
  id X := ⟨Iso.refl _, 1, multiple_refl preservation composition unitCoherence associativity comparison
    symmetry stability square universality additivity X.representative.1, by
    rw [levelIso_refl]; rfl⟩
  comp f g := ⟨f.1 ≪≫ g.1, by
    obtain ⟨q, hf⟩ := f.2
    obtain ⟨r, hg⟩ := g.2
    exact ⟨q * r, witness_trans preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h V ψ s hs htor hu additivity hf hg⟩⟩
  inv f := ⟨f.1.symm, by
    obtain ⟨q, hf⟩ := f.2
    exact ⟨q⁻¹, witness_symm preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h V ψ s hs htor hu additivity hf⟩⟩
  id_comp f := Subtype.ext (Iso.refl_trans f.1)
  comp_id f := Subtype.ext (Iso.trans_refl f.1)
  assoc f g h := Subtype.ext (Iso.trans_assoc f.1 g.1 h.1)
  inv_comp f := Subtype.ext (Iso.ext f.1.inv_hom_id)
  comp_inv f := Subtype.ext (Iso.ext f.1.hom_inv_id)

local notation "GClass[" K "]" => Quotient (isIsomorphicSetoid (G K))
local notation "ambientClass[" K "]" => IsoClass preservation composition unitCoherence associativity
  comparison symmetry stability square universality compatibility h V ψ s hs htor hu additivity K
local notation "mkAmbient" => classOf preservation composition unitCoherence associativity comparison
  symmetry stability square universality compatibility h V ψ s hs htor hu additivity

/-- Existence of an arrow in the groupoid is exactly equality of the published classes. -/
theorem nonempty_levelWitness_iff_classOf_eq {K : LevelIndex} (X Y : G K) :
    Nonempty (Witness X Y) ↔ mkAmbient X.representative = mkAmbient Y.representative := by
  rw [classOf_eq_iff]
  constructor
  · rintro ⟨e, q, he, hl⟩
    exact ⟨q, e, he, hl⟩
  · rintro ⟨q, e, he, hl⟩
    exact ⟨e, q, he, hl⟩

/-- The quotient of objects by groupoid isomorphisms is the published level quotient. -/
def levelGroupoidClassEquiv {K : LevelIndex} : GClass[K] ≃ ambientClass[K] := by
  let f : GClass[K] → ambientClass[K] := Quotient.lift (fun (X : G K) => mkAmbient X.representative) (by
    intro X Y hXY
    exact (nonempty_levelWitness_iff_classOf_eq preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility h V ψ s hs htor hu
      additivity X Y).mp (Groupoid.isIsomorphic_iff_nonempty_hom.mp hXY))
  apply Equiv.ofBijective f
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro X Y hXY
    apply Quotient.sound
    exact (Groupoid.isIsomorphic_iff_nonempty_hom.mpr
      ((nonempty_levelWitness_iff_classOf_eq preservation composition unitCoherence associativity
        comparison symmetry stability square universality compatibility h V ψ s hs htor hu
        additivity X Y).mpr hXY))
  · intro y
    obtain ⟨X, rfl⟩ := classOf_surjective preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h V ψ s hs htor hu additivity K y
    exact ⟨Quotient.mk _ (⟨X⟩ : G K), rfl⟩

end Langlands.Shimura.PEL.PolarizedWeilLevel
