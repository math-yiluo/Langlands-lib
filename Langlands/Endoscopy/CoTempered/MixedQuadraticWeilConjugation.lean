import Langlands.Endoscopy.CoTempered.MixedBlockLabel
import Langlands.Endoscopy.CoTempered.MixedColumnGalois
import Langlands.WeilDeligne.InvariantRestriction

/-! # Block decompositions of L-parameters under a change of Weil coordinates -/

noncomputable section

namespace Langlands.Endoscopy.CoTempered.MixedOperators
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.LocalKind Langlands.Weil.Local
open Langlands.FiniteRepresentation

universe u t uG uV uW


section Pair
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

/-- A change of Weil coordinates does not change the Deligne monodromy. -/
theorem deligneMonodromy_changeWeil {n : ℕ} (s : G ≃ₜ* H) (φ : LRep nonarchimedean H n) :
    deligneMonodromy (changeWeil s φ) = deligneMonodromy φ := by
  have h (z : ℂ) : rootAction (changeWeil s φ) z = rootAction φ z := by
    change (φ.val (s 1, deligneRoot z)).val = (φ.val (1, deligneRoot z)).val
    rw [map_one]
  unfold deligneMonodromy
  simp only [h]

/-- The diagonal of a Weil norm depends only on the norm. -/
theorem WeilNorm.diagonal_eq_of_norm_eq [IsTopologicalGroup G] (ν : WeilNorm G) {a b : G}
    (h : ν.norm a = ν.norm b) : ν.diagonal a = ν.diagonal b := by
  have hh : ν.half a = ν.half b := by
    change Real.sqrt (ν.norm a) = Real.sqrt (ν.norm b)
    rw [h]
  have key : ∀ (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0), x = y →
      Matrix.SpecialLinearGroup.diag2 x hx = Matrix.SpecialLinearGroup.diag2 y hy := by
    rintro x y hx hy rfl
    rfl
  exact key _ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ν.positive a)).ne')
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ν.positive b)).ne')
    (congrArg (fun x : ℝ => (x : ℂ)) hh)

end Pair

variable {p : ℕ} [Fact p.Prime] {K : PadicField.{u} p}

/-- A change of Weil coordinates preserving the norm character preserves the geometric
norm. -/
theorem localGeometricNorm_comp (α : localWeilGroup K ≃ₜ* localWeilGroup K)
    (hα : ∀ w, localNormCharacter K (α w) = localNormCharacter K w) (w : localWeilGroup K) :
    (localGeometricNorm K).norm (α w) = (localGeometricNorm K).norm w := by
  apply Complex.ofReal_injective
  rw [← localGeometricNorm_spec, ← localGeometricNorm_spec]
  exact congrArg Units.val (hα w)

/-- The geometric pair of `φ ∘ α` is the restriction along `α` of the geometric pair of
`φ`. -/
def localWDPairChangeWeilEquiv (α : localWeilGroup K ≃ₜ* localWeilGroup K)
    (hα : ∀ w, localNormCharacter K (α w) = localNormCharacter K w) {N : ℕ} (φ : LRep nonarchimedean (localWeilGroup K) N) :
    WeilDeligneRepresentation.Equiv
      (WeilDeligneRepresentation.restrictInvariant
        (α : localWeilGroup K →ₜ* localWeilGroup K).toMonoidHom hα (localWDPair.{u,t} K φ))
      (localWDPair.{u,t} K (changeWeil α φ)) where
  representationEquiv := Representation.Equiv.mk (LinearEquiv.refl ℂ _) (fun w => by
    have hd := WeilNorm.diagonal_eq_of_norm_eq (localGeometricNorm K)
      (localGeometricNorm_comp α hα w)
    change wdCoordinates.{t} N (φ.val (α w, (localGeometricNorm K).diagonal (α w))).val =
      wdCoordinates.{t} N (φ.val (α w, (localGeometricNorm K).diagonal w)).val
    rw [hd])
  comm_monodromy := by
    change wdCoordinates.{t} N (deligneMonodromy φ) =
      wdCoordinates.{t} N (deligneMonodromy (changeWeil α φ))
    rw [deligneMonodromy_changeWeil]

/-- A block decomposition `⊕_i σ_i ⊗ Sp(m_i + 1)` of the geometric class of `φ` gives the
block decomposition `⊕_i (σ_i ∘ α) ⊗ Sp(m_i + 1)` of the geometric class of `φ ∘ α`,
whenever `α` preserves the norm character. -/
theorem isBlockSum_changeWeil (α : localWeilGroup K ≃ₜ* localWeilGroup K)
    (hα : ∀ w, localNormCharacter K (α w) = localNormCharacter K w) {N : ℕ+} (φ : LRep nonarchimedean (localWeilGroup K) N)
    {r : ℕ} {d m : Fin r → ℕ}
    {σ : ∀ i, Correspondence.IrreducibleWeilClass.{u,t} K (d i).succPNat}
    (h : Correspondence.IsBlockSum K σ m (localWDClass.{u,t} K N (lClassOf φ))) :
    Correspondence.IsBlockSum K
      (fun i => continuousIrreducibleRestrictEquiv α (d i + 1) (σ i)) m
      (localWDClass.{u,t} K N (lClassOf (changeWeil α φ))) := by
  obtain ⟨B, A, hB, hA, ⟨f⟩⟩ := h
  have hA' : WeilDeligneRepresentation.classOf A =
      WeilDeligneRepresentation.classOf (localWDPair.{u,t} K φ) :=
    hA.trans (parameterForget_localWDClass.{u,t} K N (lClassOf φ))
  obtain ⟨g⟩ := (WeilDeligneRepresentation.classOf_eq_iff _ _).mp hA'
  let a := (α : localWeilGroup K →ₜ* localWeilGroup K).toMonoidHom
  have ha : ∀ w, (localNormCharacter K).toMonoidHom (a w) =
      (localNormCharacter K).toMonoidHom w := hα
  refine ⟨fun i => restrict a (B i), localWDPair.{u,t} K (changeWeil α φ), fun i => ?_,
    (parameterForget_localWDClass.{u,t} K N (lClassOf (changeWeil α φ))).symm,
    ⟨(WeilDeligneRepresentation.directSumBlockRestrictInvariantEquiv a ha B
      (fun i => m i + 1)).trans
      ((WeilDeligneRepresentation.restrictInvariantEquiv a ha (f.trans g)).trans
        (localWDPairChangeWeilEquiv α hα φ))⟩⟩
  show _ = forgetPropertyClass _ (continuousIrreducibleRestrictClass α (σ i).val)
  rw [forget_continuousIrreducibleRestrictClass]
  change _ = restrictClass a (Correspondence.weilClassForget K (σ i))
  rw [← hB i]
  rfl

namespace GeometricColumn
open Langlands.LocalFactor CommonClosure
variable {F : PadicField.{u} p} {E : Extension F}

/-- Conjugation by the lift preserves the norm character of the quadratic field, since the
norm character of `E` is the restriction of that of `F` and `ℂˣ` is commutative. -/
theorem localNormCharacter_conjugation (s : QuadraticWeilLift F E)
    (w : localWeilGroup (E.asPadicField (p := p))) :
    localNormCharacter (E.asPadicField (p := p)) (conjugation s w) =
      localNormCharacter (E.asPadicField (p := p)) w := by
  rw [← localNormCharacter_extensionWeilMap F (E.asPadicField (p := p))
      (intermediateEmbedding F E) (conjugation s w),
    ← localNormCharacter_extensionWeilMap F (E.asPadicField (p := p))
      (intermediateEmbedding F E) w,
    conjugation, extensionWeilMap_finiteGaloisWeilConjugation, map_mul, map_mul, map_inv,
    mul_inv_cancel_comm]

end GeometricColumn

end Langlands.Endoscopy.CoTempered.MixedOperators
