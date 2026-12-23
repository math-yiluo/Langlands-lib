import Langlands.Endoscopy.Tempered.FiniteSelectionStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Whittaker

universe u v w i g r o a j l t k b s m

set_option maxHeartbeats 1800000 in
/-- Each selected connected induction is an equivariant retract of a
restricted full induction. The inclusion respects the paired operators,
so ordinary Whittaker invariance passes to every selected generic summand. -/
def SelectedActionStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) [NonarchimedeanGroup P.H] [LocallyCompactSpace P.H],
    (∀ K : OpenSubgroup (P.R.linear.Levi P.p), ∃ L : OpenSubgroup (P.R.linear.Levi P.p),
      IsCompact (L : Set (P.R.linear.Levi P.p)) ∧ L ≤ K) →
    ∀ {Z : Type k} {W : Z → Type b} [∀ d, AddCommGroup (W d)] [∀ d, Module ℂ (W d)]
      (Y : ∀ d, Representation ℂ P.H (W d)) (T : ∀ d, (Y d).IntertwiningMap (Y d)),
    FiniteLocal.Selection.{u,v,w,i,g,r,o,a,j,l,t,k,b} P Y T →
    (∀ d, ∃ (b : P.residualOcc) (ι : (Y d).IntertwiningMap (restrictedInd P.R P.p b))
        (π : Representation.IntertwiningMap (restrictedInd P.R P.p b) (Y d)),
      Function.LeftInverse π ι ∧ ∀ f, occurrenceMap P.R P.p P.z b (ι f) = ι (T d f)) ∧
    ∀ (N : Subgroup (P.B.group P.x).X) (η : N →* ℂˣ) (U : Subgroup P.H) (χ : U →* ℂˣ)
      (e : U ≃* N), (∀ n, (e n).val = (n.val : (P.B.group P.x).X) ∧ η (e n) = χ n) →
      (∀ (c : P.p.Class) (ℓ : functionals N η (P.R.ind P.p c)) v,
        ℓ.val (P.R.selfMap P.p P.z c v) = ℓ.val v) →
      (∀ d (ℓ : functionals U χ (Y d)) v, ℓ.val (T d v) = ℓ.val v) ∧
      ∀ Δ : ∀ d, Splitting.{g,b,s,m} (Y d), FixesGeneric T Δ U χ

end Langlands.Endoscopy.Tempered
