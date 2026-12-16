import Langlands.Endoscopy.Real.OrthogonalBlockCentralizerStatement
import Langlands.Endoscopy.Real.OrthogonalParityStatement
import Langlands.Endoscopy.Real.FiniteIsometryCentralizerStatement
import Langlands.Weil.CommutingSemisimplicityStatement
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Detecting the orthogonal block decomposition by finiteness -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Parameter Weil.Archimedean

universe u v

/-- For a finite isometry centralizer, the vanishing of its skew-adjoint
commutant implies that every commuting linear operator is self-adjoint. -/
theorem FiniteIsometryCentralizerStatement.selfadjoint
    (hf : FiniteIsometryCentralizerStatement.{u, v})
    {F : Type u} [Field F] [CharZero F] {V : Type v} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (B : EpsilonHermitianForm (_root_.RingInvo.id F) 1 V)
    (hb : B.Nondegenerate) (S : Set B.isometryGroup) (hs : Finite (Subgroup.centralizer S))
    (T : V →ₗ[F] V) (hc : ∀ g ∈ S, ∀ x, T (g.val x) = g.val (T x)) :
    ∀ x y, B (T x) y = B x (T y) := by
  let L : LinearMap.BilinForm F V := LinearMap.mk₂ F B B.map_add_left B.map_smul_left
    B.map_add_right (fun a x y => by
      change B x (a • y) = a * B x y
      rw [B.map_smul_right, mul_comm]
      rfl)
  have hl : L.Nondegenerate := ⟨hb, fun _ h => hb.eq_zero_of_right h⟩
  have symm (x y) : B x y = B y x := by
    simpa only [Units.val_one, Int.cast_one, one_mul] using! B.conj_swap y x
  let A := L.leftAdjointOfNondegenerate hl T
  have ha (x y) : B (A x) y = B x (T y) := L.isAdjointPairLeftAdjointOfNondegenerate hl T x y
  have hca (g) (hg : g ∈ S) (x : V) : A (g.val x) = g.val (A x) := by
    apply hb.ext_left
    intro y
    obtain ⟨z, rfl⟩ := g.val.surjective y
    rw [ha, hc g hg, B.isometryGroup_apply, B.isometryGroup_apply, ha]
  have hsub : A - T = 0 := by
    apply (hf B S hs).1
    · intro x y
      rw [LinearMap.sub_apply, LinearMap.sub_apply, B.map_sub_left, B.map_sub_right,
        ha, symm x (A y), ha, symm y (T x)]
      abel
    · intro g hg x
      rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, hc g hg, hca g hg]
  rw [sub_eq_zero.mp hsub] at ha
  exact ha

/-- In the completely reducible case, finite special centralizer is equivalent
to a sum of inequivalent irreducible orthogonal representations. -/
def OrthogonalBlockExistenceStatement : Prop :=
  ∀ {Γ : Type u} [Group Γ] {m : ℕ} (ρ : Γ →* full m (1 : ℂˣ)),
    (columnRep ((orthogonalGL m).comp ρ)).IsSemisimpleRepresentation →
    (Finite (specialParameterCentralizer ρ) ↔ ∃ n, Nonempty (OrthogonalBlocks ρ (Fin n)))

/-- The Weil test in `IsL` supplies complete reducibility at the real place. -/
theorem OrthogonalBlockExistenceStatement.realWeil
    (hb : OrthogonalBlockExistenceStatement.{0}) (hs : OrthogonalSectionStatement.{0})
    (hc : CommutingSemisimplicityStatement.{0, 0, 0})
    {m : ℕ} {χ : RealWeil →* ℤˣ} (φ : OrthogonalSection m χ)
    (hφ : IsL (k := .archimedean) (W := RealWeil) φ.toGL) :
    Finite φ.dualCentralizer ↔ ∃ n, Nonempty (OrthogonalBlocks φ.toFull (Fin n)) := by
  rw [((hs m χ).2 φ).1]
  apply hb
  apply (hc.realWeil (columnRep φ.toGL)).mpr
  exact fun z => hφ.1 (RealWeil.ofComplex z)

end Langlands.Endoscopy.Real
