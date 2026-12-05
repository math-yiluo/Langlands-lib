import Langlands.AllFieldBZ.Representation.Derivative.HighestProduct
import Langlands.AllFieldBZ.Representation.Derivative.GeneralLinearDerivativeCharacterTwist
import Langlands.AllFieldBZ.Representation.Derivative.GeneralLinearDerivativeExactnessProof
import Langlands.AllFieldBZ.Representation.Derivative.MirabolicDerivativeVanishing
import Langlands.AllFieldBZ.Representation.Derivative.OrderedCuspidalProductNondegeneracyProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentProductRankZero
import Langlands.Representation.Derivative.ShortExactFunctorLaws
import Langlands.AllFieldBZ.Representation.Derivative.GeneralLinearHighestDerivativeIrreducibilityStatement
import Mathlib.Data.Nat.Find

/-!
# Towers of highest derivatives

`HighestDerivativeTower T ψ n Q` says that taking highest derivatives of a smooth representation
`Q` of `GL_n` repeatedly reaches a one-dimensional representation of `GL_0`. Towers are stable
under isomorphism, rank transport and binary normalized products. Irreducible representations
have towers once their highest positive derivatives are irreducible, and then so do normalized
products of irreducible representations. A tower gives an exact functor to representations of
`GL_0` that sends `Q` to a line and is unchanged, up to a linear equivalence, by twists by
characters of the determinant. See the paired Markdown.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Langlands.AllFieldBZ.Derivative

open Langlands.GeneralLinear Langlands.HarmonicAnalysis
open Langlands.AllFieldBZ.Derivative.CharacterTwist

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)
  (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)

/-- A tower of highest derivatives of a smooth representation `Q` of `GL_n`: either `n = 0`
and `Q` is a line, or for some order `k ≤ n` every derivative of order above `k` vanishes and
the derivative of order `k` has a tower. -/
inductive HighestDerivativeTower :
    (n : ℕ) → (letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear n F.Carrier)) → Prop
  | line (Q : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear 0 F.Carrier)) :
      Module.finrank ℂ Q = 1 → HighestDerivativeTower 0 Q
  | step {n : ℕ} (Q : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear n F.Carrier))
      (k : ℕ) (hk : k ≤ n)
      (hvan : letI := T.topology
        ∀ (j : ℕ) (hj : j ≤ n), k < j →
          Subsingleton ((generalLinearDerivative T ψ n j hj).obj Q)) :
      HighestDerivativeTower (n - k)
        (letI := T.topology; (generalLinearDerivative T ψ n k hk).obj Q) →
      HighestDerivativeTower n Q

namespace HighestDerivativeTower

variable {T ψ}

/-- Towers are invariant under isomorphism. -/
theorem of_iso {n : ℕ}
    {Q : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear n F.Carrier)}
    (hQ : HighestDerivativeTower T ψ n Q) :
    letI := T.topology
    ∀ {Q' : SmoothRep.{0, uF, uV} ℂ (GeneralLinear n F.Carrier)}, (Q ≅ Q') →
      HighestDerivativeTower T ψ n Q' := by
  let _ := T.topology
  induction hQ with
  | line Q h =>
    intro Q' e
    exact .line Q' ((SmoothRep.equivOfIso e).toLinearEquiv.finrank_eq.symm.trans h)
  | step Q k hk hvan _ ih =>
    intro Q' e
    refine .step Q' k hk (fun j hj hkj => ?_)
      (ih ((generalLinearDerivative T ψ _ k hk).mapIso e))
    let _ := hvan j hj hkj
    exact (SmoothRep.equivOfIso ((generalLinearDerivative T ψ _ j hj).mapIso e.symm)
      ).toLinearEquiv.toEquiv.injective.subsingleton

/-- Towers are invariant under rank transport. -/
theorem rankCast {a b : ℕ} (h : a = b)
    {Q : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear a F.Carrier)}
    (hQ : HighestDerivativeTower T ψ a Q) :
    HighestDerivativeTower T ψ b ((generalLinearRankCast T h).obj Q) := by
  subst h
  exact hQ

/-! ## Binary products -/

/-- The tower step for a binary product: if `r` and `s` bound the derivatives of `A` and `B`
and the product of their derivatives of orders `r` and `s` has a tower, so has `A × B`. -/
theorem binaryProduct_step {a b : ℕ}
    (A : letI := T.topology;
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear a F.Carrier))
    (B : letI := T.topology;
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear b F.Carrier))
    (r s : ℕ) (hr : r ≤ a) (hs : s ≤ b)
    (hA : letI := T.topology
      ∀ j (hj : j ≤ a), r < j →
        Subsingleton ((generalLinearDerivative T ψ a j hj).obj A))
    (hB : letI := T.topology
      ∀ j (hj : j ≤ b), s < j →
        Subsingleton ((generalLinearDerivative T ψ b j hj).obj B))
    (h : HighestDerivativeTower.{uF, max uF uV} T ψ ((a - r) + (b - s))
      (letI := T.topology;
        (T.binaryNormalizedProductFunctor (a - r) (b - s)).obj
          ((generalLinearDerivative T ψ a r hr).obj A,
            (generalLinearDerivative T ψ b s hs).obj B))) :
    HighestDerivativeTower.{uF, max uF uV} T ψ (a + b)
      (letI := T.topology; (T.binaryNormalizedProductFunctor a b).obj (A, B)) := by
  let _ := T.topology
  refine .step _ (r + s) (by omega)
    (fun j hj hlt => HighestProduct.subsingleton_above T ψ A B r s hA hB j hj hlt) ?_
  obtain ⟨e⟩ := HighestProduct.highestIso T ψ A B r s hr hs hA hB (by omega)
  exact (h.rankCast _).of_iso e.symm

/-- A binary normalized product of two representations with towers has a tower. -/
theorem binaryProduct {a : ℕ}
    {A : letI := T.topology;
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear a F.Carrier)}
    (hA : HighestDerivativeTower.{uF, max uF uV} T ψ a A) :
    ∀ {b : ℕ} {B : letI := T.topology;
        SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear b F.Carrier)},
      HighestDerivativeTower.{uF, max uF uV} T ψ b B →
      HighestDerivativeTower.{uF, max uF uV} T ψ (a + b)
        (letI := T.topology; (T.binaryNormalizedProductFunctor a b).obj (A, B)) := by
  let _ := T.topology
  induction hA with
  | line A hA1 =>
    intro b B hB
    induction hB with
    | line B hB1 =>
      refine .line _ ?_
      change Module.finrank ℂ ((T.binaryNormalizedProductFunctor 0 0).obj (A, B)) = 1
      rw [(T.binaryZeroZeroTensorEquiv rfl rfl (A, B)).toLinearEquiv.finrank_eq]
      change Module.finrank ℂ (A ⊗[ℂ] B) = 1
      rw [Module.finrank_tensorProduct, hA1, hB1]
    | step B s hs hvanB _ ih =>
      exact binaryProduct_step A B 0 s le_rfl hs
        (fun j hj hlt => absurd hlt (by omega)) hvanB ih
  | step A r hr hvanA _ ihA =>
    intro b B hB
    cases hB with
    | line B hB1 =>
      exact binaryProduct_step A B r 0 hr le_rfl hvanA
        (fun j hj hlt => absurd hlt (by omega)) (ihA (.line B hB1))
    | step B s hs hvanB hBt =>
      exact binaryProduct_step A B r s hr hs hvanA hvanB (ihA hBt)

end HighestDerivativeTower

/-! ## Irreducible representations -/

/-- At positive rank, vanishing of every positive derivative forces the representation to
vanish (BZ77 §3.5). -/
theorem subsingleton_of_forall_generalLinearDerivative_pos {N : ℕ} (hN : 0 < N) :
    letI := T.topology
    ∀ A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear N F.Carrier),
      (∀ (j : ℕ) (hj : j ≤ N), 0 < j →
        Subsingleton ((generalLinearDerivative T ψ N j hj).obj A)) →
      Subsingleton A := by
  let := T.topology
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  intro A hA
  apply Mirabolic.subsingleton_of_forall_mirabolicDerivative T ψ M
    ((generalLinearRestriction T M).obj A)
  intro n j h
  subst M
  have hvan := hA (j + 1) (by omega) (by omega)
  have key : ∀ (m : ℕ) (hm : n + j + 1 = m + j + 1),
      Subsingleton
        ((generalLinearRankCast T hm ⋙ generalLinearDerivativePositive T ψ m j).obj A) →
      Subsingleton
        ((mirabolicDerivative T ψ n j).obj ((generalLinearRestriction T (n + j)).obj A)) := by
    intro m hm hv
    have hmn : m = n := by omega
    subst m
    exact hv
  exact key _ (Langlands.Derivative.rank_eq_of_succ_le (by omega)) hvan

namespace HighestDerivativeTower

/-- If highest positive derivatives of irreducible representations are irreducible, every
irreducible representation has a tower. -/
theorem of_isIrreducible (hI : GeneralLinearHighestDerivativeIrreducibility.{uF, uV} F T) :
    letI := T.topology
    ∀ (N : ℕ) (π : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier)),
      π.IsIrreducible → HighestDerivativeTower.{uF, max uF uV} T ψ N π := by
  let _ := T.topology
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro π hπ
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact .line π (Classification.SegmentProductRankZero.finrank_one_of_irreducible π hπ)
    let P : ℕ → Prop := fun j =>
      ∃ hj : j ≤ N, Nontrivial ((generalLinearDerivative T ψ N j hj).obj π)
    let k := Nat.findGreatest P N
    have hk : k ≤ N := Nat.findGreatest_le N
    have hzero : P 0 := ⟨Nat.zero_le N, _root_.Langlands.Derivative.OrderedCuspidalProductNondegeneracy.nontrivial_of_isIrreducible π.representation hπ⟩
    have hspec : P k := Nat.findGreatest_spec (Nat.zero_le N) hzero
    have hnonzero : Nontrivial ((generalLinearDerivative T ψ N k hk).obj π) :=
      hspec.choose_spec
    have hhigh : ∀ (j : ℕ) (hj : j ≤ N), k < j →
        Subsingleton ((generalLinearDerivative T ψ N j hj).obj π) := by
      intro j hj hkj
      rw [← not_nontrivial_iff_subsingleton]
      intro hjnonzero
      exact Nat.findGreatest_is_greatest hkj hj ⟨hj, hjnonzero⟩
    have hpos : 0 < k := by
      by_contra hpos
      have hk0 : k = 0 := by omega
      have hsub : Subsingleton π :=
        subsingleton_of_forall_generalLinearDerivative_pos T ψ hN π
          (fun j hj hj0 => hhigh j hj (by omega))
      have hnt : Nontrivial π := _root_.Langlands.Derivative.OrderedCuspidalProductNondegeneracy.nontrivial_of_isIrreducible π.representation hπ
      exact false_of_nontrivial_of_subsingleton π
    have hirr := hI N hN ψ π hπ k hk hpos hnonzero hhigh
    exact .step π k hk hhigh (ih (N - k) (by omega) _ hirr)

/-- If every irreducible representation of every `GL_N` has a tower, so has every normalized
product of irreducible representations over a nonempty block shape (`B.length = l + 1`), by
induction on the number of blocks. -/
theorem normalizedProduct
    (hirr : letI := T.topology
      ∀ (N : ℕ) (π : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier)),
        π.IsIrreducible → HighestDerivativeTower.{uF, max uF uV} T ψ N π)
    (l : ℕ) :
    letI := T.topology
    ∀ {r : ℕ} (B : BlockShape r), B.length = l + 1 →
      ∀ (σ : ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (B.size i) F.Carrier)),
        (∀ i, (σ i).IsIrreducible) →
        HighestDerivativeTower.{uF, max uF uV} T ψ r
          ((T.normalizedProductInductionFunctor B).obj σ) := by
  let _ := T.topology
  induction l with
  | zero =>
    intro r B hB σ hσ
    let X : SmoothRep.{0, uF, uV} ℂ (GeneralLinear r F.Carrier) :=
      (B.singleBlock_size hB (B.singleBlockIndex hB)) ▸ σ (B.singleBlockIndex hB)
    have htransport : ∀ {a b : ℕ} (h : a = b)
        (Y : SmoothRep.{0, uF, uV} ℂ (GeneralLinear a F.Carrier)), Y.IsIrreducible →
        (h ▸ Y : SmoothRep.{0, uF, uV} ℂ (GeneralLinear b F.Carrier)).IsIrreducible := by
      intro a b h Y hY
      subst h
      exact hY
    have hX : X.IsIrreducible := htransport _ _ (hσ (B.singleBlockIndex hB))
    let e : (T.normalizedProductInductionFunctor B).obj σ ≅
        SmoothRep.universeLift.{uF} X :=
      (T.normalizedProductInductionFunctor B).mapIso
        (eqToIso (OrderedCuspidalProductNondegeneracy.singleFamily_eq T B hB σ).symm) ≪≫
      OrderedCuspidalProductNondegeneracy.singletonProductLiftIso T B hB X
    exact (hirr r _ ((SmoothRep.isIrreducible_universeLift_iff X).mpr hX)).of_iso e.symm
  | succ k ih =>
    intro r B hB σ hσ
    have h : B.length = k + 2 := hB
    have hhead := hirr _ _
      ((SmoothRep.isIrreducible_universeLift_iff.{uF} (σ (B.headIndex h))).mpr
        (hσ (B.headIndex h)))
    have htail := ih (B.tailShape h) rfl (fun j => σ (B.tailIndex h j))
      (fun j => hσ (B.tailIndex h j))
    exact ((hhead.binaryProduct htail).rankCast (B.headRank_add_tailRank h)).of_iso
      (OrderedCuspidalProductNondegeneracy.headTailBridge T B h σ).symm

/-! ## The exact functor of a tower -/

/-- A tower gives an exact functor to representations of `GL_0` which sends `Q` to a line and
whose values on a representation and on its twist by `η ∘ det` are linearly equivalent. -/
theorem exists_functor {n : ℕ}
    {Q : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear n F.Carrier)}
    (hQ : HighestDerivativeTower T ψ n Q) :
    letI := T.topology
    ∃ J : SmoothRep.{0, uF, uV} ℂ (GeneralLinear n F.Carrier) ⥤
        SmoothRep.{0, uF, uV} ℂ (GeneralLinear 0 F.Carrier),
      Langlands.Derivative.Mirabolic.MapsShortExactIntertwiners J ∧
      Module.finrank ℂ (J.obj Q) = 1 ∧
      ∀ (η : Induction.SmoothCharacter ℂ F.Carrierˣ)
        (A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear n F.Carrier)),
        Nonempty (J.obj ((SmoothRep.twistFunctor (determinantCharacter T η n)
          (isOpen_ker_determinantCharacter T η n)).obj A) ≃ₗ[ℂ] J.obj A) := by
  let _ := T.topology
  induction hQ with
  | line Q h =>
    refine ⟨𝟭 _, Langlands.Derivative.LevelCalculus.mapsShortExact_id, h, fun η A => ?_⟩
    exact ⟨LinearEquiv.refl ℂ A⟩
  | step Q k hk _ _ ih =>
    obtain ⟨J, hJ, hJQ, hJtw⟩ := ih
    refine ⟨generalLinearDerivative T ψ _ k hk ⋙ J,
      Langlands.Derivative.LevelCalculus.mapsShortExact_comp
        (generalLinearDerivativeExactness F T ψ _ k hk) hJ, hJQ, fun η A => ?_⟩
    obtain ⟨e⟩ := hJtw η ((generalLinearDerivative T ψ _ k hk).obj A)
    exact ⟨(SmoothRep.equivOfIso
      (J.mapIso ((generalLinearDerivativeTwistIso T ψ η _ k hk).app A))).toLinearEquiv.trans e⟩

end HighestDerivativeTower

end Langlands.AllFieldBZ.Derivative
