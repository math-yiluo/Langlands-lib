import Langlands.BaseChange.Unitary.SimilitudeOrbitSelector
import Langlands.BaseChange.Unitary.SimilitudeStableConjugacyDescent
import Langlands.BaseChange.Unitary.SimilitudeAdelicClassInvariance

/-! # Isolating adelic rational fibres by avoiding finite lists at one place -/
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
open Langlands.QuotientIntegration
set_option maxRecDepth 2400
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField Opposite Topology
open _root_.Algebra
open Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.BaseChange.Unitary

open private atPlace_rational_eq from Langlands.BaseChange.Unitary.SimilitudeStableConjugacyDescent
open private stableConjugate_of_conjugate from Langlands.BaseChange.Unitary.SimilitudeAdelicClassInvariance

variable {k : Type} [Field k] [NumberField k]
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
  {i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
  {i' : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H}
  (v : Langlands.Global.FinitePlace k)

local notation "Gv" => PlaceGroupPoints k G (.inr v)
local notation "Hv" => PlaceGroupPoints k H (.inr v)
local notation "θ₁" => ContinuousMulEquiv.refl (normOneSubgroup k G)

/-- Every tensor test with this local component and compact support bound
has its centrally averaged rational contributions in the specified fibre. -/
def SimilitudeIsolatesRationalFibre (d : SimilitudeTraceNormalization k G i)
    (θ : normOneSubgroup k G ≃ₜ* normOneSubgroup k G) (K : Set (AdelicGroupPoints k G))
    (P : AdelicGroupPoints k G → Prop) (a : Gv → ℂ) : Prop :=
  ∀ (S : Finset (Langlands.Global.FinitePlace k)) (U : SimilitudeTensorLevel k G S)
    (f : SimilitudeTensorTest k G U), v ∈ S → tsupport f.global ⊆ K → f.atFinite v = a →
    ∀ q : rationalNormOneSubgroup k G, (∃ h : normOneSubgroup k G,
      similitudeCentralAverage k G i d f.global (twistedConj θ h q.val) ≠ 0) → P q.val

variable (g : RationalGroupPoints k G)
local notation "gv" => atPlace k G (.inr v) (rational k G g)

/-- A single finite list suffices for ordinary rational isolation at any one
finite place. -/
theorem exists_similitudeOrdinaryIsolationList (d : SimilitudeTraceNormalization k G i)
    {K : Set (AdelicGroupPoints k G)} (hk : IsCompact K) :
    ∃ R : Set Gv, R.Finite ∧ ∀ a : Gv → ℂ,
      SimilitudeFiniteOrbitAvoidance (MonoidHom.id _) R (SimilitudeStablyConjugate gv) a →
      SimilitudeIsolatesRationalFibre v d θ₁ K (IsSimilitudeAdelicStableClass g) a := by
  obtain ⟨R, hR, h⟩ := exists_similitudeFiniteOrbitList k G i v d θ₁ (MonoidHom.id _)
    (fun _ hx => hx) (fun _ => rfl) hk
  refine ⟨R, hR, ?_⟩
  rintro a ha S U f hv hf rfl ⟨_, y, rfl⟩ hy
  have hloc := h S U f hv hf (SimilitudeStablyConjugate gv)
    (fun _ _ hx hxy => IsTwistedConjugate.trans hx (stableConjugate_of_conjugate hxy))
    ha ⟨_, y, rfl⟩ hy
  change SimilitudeStablyConjugate gv (atPlace k G (.inr v) (rational k G y)) at hloc
  rw [atPlace_rational_eq, atPlace_rational_eq] at hloc
  exact (isSimilitudeAdelicStableClass_rational_iff v g y).2
    ((similitudeStableConjugacyCoefficientExtension (E := FiniteCompletion k v) g y).1 hloc)

omit [LocallyOfFiniteType G.X.hom] in
/-- The twisted list uses the same place. The period condition ensures that
twisted conjugacy preserves the prescribed stable norm fibre. -/
theorem exists_similitudeTwistedIsolationList (d : SimilitudeTraceNormalization k H i')
    (j : G ⟶ H) (τ : Aut H) (l : ℕ) (hτ : τ ^ l = 1)
    {K : Set (AdelicGroupPoints k H)} (hk : IsCompact K) :
    ∃ R : Set Hv, R.Finite ∧ ∀ a : Hv → ℂ,
      SimilitudeFiniteOrbitAvoidance (H.affinePointsTarget τ.asIso.hom (placeCompletion k (.inr v)))
        R (IsSimilitudeStableNorm j τ l gv) a →
      SimilitudeIsolatesRationalFibre v d (normOneAut k τ) K (IsSimilitudeAdelicNormClass j τ l g) a := by
  obtain ⟨R, hR, h⟩ := exists_similitudeFiniteOrbitList k H i' v d (normOneAut k τ)
    (H.affinePointsTarget τ.asIso.hom (placeCompletion k (.inr v)))
    (fun q hq => (normOneAut_mem_rationalNormOneSubgroup_iff k τ q).mpr hq)
    (fun x => atPlace_map k H τ.asIso.hom (.inr v) x.val) hk
  refine ⟨R, hR, ?_⟩
  rintro a ha S U f hv hf rfl ⟨_, y, rfl⟩ hy
  have hloc := h S U f hv hf (IsSimilitudeStableNorm j τ l gv)
    (fun _ _ hx hxy => isSimilitudeStableNorm_of_twistedConjugate j τ l hτ _ hx hxy)
    ha ⟨_, y, rfl⟩ hy
  change IsSimilitudeStableNorm j τ l gv (atPlace k H (.inr v) (rational k H y)) at hloc
  rw [atPlace_rational_eq, atPlace_rational_eq] at hloc
  exact (isSimilitudeAdelicNormClass_rational_iff v j τ l g y).2
    ((isSimilitudeStableNorm_affinePointMap_iff (E := FiniteCompletion k v) j τ l g y).1 hloc)

end Langlands.BaseChange.Unitary
