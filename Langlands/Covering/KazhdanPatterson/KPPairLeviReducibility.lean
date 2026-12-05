import Langlands.Covering.KazhdanPatterson.KPAdjacentTwistReducibility
import Langlands.Covering.KazhdanPatterson.CoverParabolicFunctorComparison
import Langlands.Representation.CuspidalSupport.AssociationReduction

/-!
# Reducibility of a shifted pair as a relative induction to the whole cover

Let `ρ` be a genuine representation of the cover of `GL_r` with reducibility exponent `s₀`. For a
metaplectic tensor of `ρ ν ^ t` and `ρ ν ^ (t + s₀)` on the covered Levi of the two-block shape
`(r, r)` of `GL_s` (with `r + r = s`), the relative induction of its pullback to a covered
standard Levi `M̃_{I₂}` of the same shape, to the covered Levi of the set of all simple roots, is
reducible. This is the Library's two-block criterion `kpTwoBlockShiftedProduct_reducible_iff`,
read through the comparison `kpNormalizedInductionShapeIso` of normalized induction with relative
induction.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} (hr : 0 < r) (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ k, CentralTwoCocycle (GeneralLinear k F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ k, LocalSplitData (projection ((K k).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (ρ : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c)) (D r).topology ε)

local notation "G" => fun k => CentralTwoCocycle.pointwiseMul (K k) (determinantTwist H c)

set_option maxHeartbeats 4000000 in
/-- For a metaplectic tensor `A` of `ρ ν ^ t` and `ρ ν ^ t'`, with `t' = t + s₀`, on the covered
Levi of the shape `(r, r)` of `GL_s`, where `s₀` is the reducibility exponent of `ρ`, the relative
induction of the pullback of `A` to a covered standard Levi `M̃_{I₂}` of that shape, to the covered
Levi `M̃_{J₂}` of the set of all simple roots, is not irreducible. -/
theorem kpPairLeviInduction_not_isIrreducible
    (s₀ : ℝ) (hred : IsKPReducibilityExponent hn hA K H c D ε hr ρ s₀) (t t' : ℝ)
    (ht' : t' = t + s₀) {s : ℕ} (hs : r + r = s)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.ofPair r r hr hr hs)
        (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c) (G s)
      (MonoidHom.id (rootsOfUnity n F)) ((BlockShape.ofPair r r hr hr hs).leviEmbedding F))
    (ω : Subgroup.center (G s).Extension →* ℂˣ)
    (A : KPGenuineLeviSmoothRep.{u, u} (G s) (D s).topology ε (BlockShape.ofPair r r hr hr hs))
    (hAt : IsGenuineMetaplecticTensorProduct (BlockShape.ofPair r r hr hr hs) n (G s) hn (D s) ε
      (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c m hA
      (fun i => D ((BlockShape.ofPair r r hr hr hs).size i)) Nat.zero_lt_two
      (blockPairFamily (T := fun k => KPGenuineSmoothRep.{u, u} (G k) (D k).topology ε)
        hr hr hs (kpTwoBlockTwistMember K H c D ε ρ t)
        (kpTwoBlockTwistMember K H c D ε ρ t')) ω A)
    {I₂ J₂ : Finset (Fin (s - 1))} (hI₂J₂ : I₂ ⊆ J₂) (hJ₂ : J₂ = Finset.univ)
    (hB₂ : kpRootShape s I₂ = BlockShape.ofPair r r hr hr hs) :
    letI := (D s).topology
    ¬ ((kpLeviInduction (G s) (D s) hn hI₂J₂).obj
      (SmoothRep.pullback (kpShapeLeviEquiv (G s) (D s) I₂ hB₂) A.obj)).IsIrreducible := by
  subst hJ₂ ht'
  subst hs
  let : TopologicalSpace (G (r + r)).Extension := (D (r + r)).topology
  have hnot := (kpTwoBlockShiftedProduct_reducible_iff hr hn hA K H c D ε ρ s₀ hred t s₀ m ω A
    hAt).mpr (Or.inl rfl)
  intro hirr
  apply hnot
  have h1 := SmoothRep.isIrreducible_of_iso
    (kpNormalizedInductionShapeIso (G (r + r)) (D (r + r)) hn ε I₂ hB₂ A).symm hirr
  exact (CuspidalSupport.isIrreducible_comp_mulEquiv_iff _
    (kpWholeLeviEquiv (G (r + r)) (D (r + r))).toMulEquiv).mp h1

end Langlands.KazhdanPatterson
