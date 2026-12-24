import Langlands.Endoscopy.GenericIntertwining.UnitaryArtinTransfer
import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockDiagonals

/-! # Torus values on the middle interval of a unitary Levi -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalReflection.Tower QuasiSplitUnitary Parameter ArtinBlocks Weil.Local UnitaryBlocks
open _root_.Langlands.Endoscopy.Classification
open _root_.Langlands.LocalFactor.CommonClosure

universe u

/-- Diagonals at a Weil element and its conjugate, or at its square
with anti-invariant torus coordinates in the outside coset. -/
def UnitaryResidualTorusStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (D : Extension F)
    (q : Quadratic (localWeilGroup F)), q.val.ker = weilSubgroup F D →
  ∀ (m : ℕ) (ψ : (unitaryIndex q m).Param)
    (φ₀ : LRep .nonarchimedean (weilSubgroup F D) m)
    (φ : LRep .nonarchimedean (unitaryIndex q m).Weil (unitaryIndex q m).degree),
    RepresentsTemperedParameter (unitaryIndex q m) ψ φ →
    (∀ (w : (unitaryIndex q m).Weil) (hw : CoTempered.ground _ w ∈ weilSubgroup F D) (x : SL₂),
      φ.val (w,x) = φ₀.val (⟨CoTempered.ground _ w,hw⟩,x)) →
  ∀ (x s : base F), s ∉ sub F D → ∃ t₀ : Fin m → Additive ℂˣ,
    (∀ (hx : x ∈ sub F D) (hc : s * x * s⁻¹ ∈ sub F D),
      IndexedDiagonal (φ₀.val (inside F D x hx,1)) (fun j : Fin m => ((t₀ j).toMul : ℂ)) ∧
      IndexedDiagonal (φ₀.val (inside F D (s * x * s⁻¹) hc,1))
        (fun j : Fin m => ((-t₀ j.rev).toMul : ℂ))) ∧
    (x ∉ sub F D → (∀ j, t₀ j.rev = -t₀ j) ∧ ∀ h₂ : x ^ 2 ∈ sub F D,
      IndexedDiagonal (φ₀.val (inside F D (x ^ 2) h₂,1))
        (fun j : Fin m => ((t₀ j - t₀ j.rev).toMul : ℂ)))

end Langlands.Endoscopy.GenericIntertwining
