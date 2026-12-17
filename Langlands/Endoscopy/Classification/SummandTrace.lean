import Langlands.Endoscopy.Classification.LocalIntertwiningStatement

/-! # The trace of a scalar action on the summands of a local induction -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open HarmonicAnalysis

universe u v w i g r o a

/-- The test operator has finite rank, even if the summands and the induced space
are infinite dimensional and live in different universes. -/
theorem Summands.trace_scalar (L : LocalGroup.{g})
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ L.X V}
    {J : Type*} [Fintype J] {U : J → Type*} [∀ j, AddCommGroup (U j)] [∀ j, Module ℂ (U j)]
    {τ : ∀ j, Representation ℂ L.X (U j)} (S : Summands ρ τ)
    (hρ : IsAdmissible ρ) (hτ : ∀ j, IsAdmissible (τ j)) (T : Module.End ℂ V)
    (c : J → ℂ) (hc : ∀ j y, T (S.inc j y) = c j • S.inc j y) (f : SchwartzBruhat L.X) :
    let A := Character.finiteRankIntegratedAction L.haar ρ hρ f
    FiniteRankEnd.trace ⟨T.comp A.val, A.property.comp_left T⟩ =
      ∑ j, c j * Character.distribution L.haar (τ j) (hτ j) f := by
  intro A
  let X : finiteRankEnd V := ⟨T.comp A.val, A.property.comp_left T⟩
  let Y (j : J) := (S.proj j).toLinearMap.comp X.val
  have hY (j : J) : (Y j).HasNoetherianRange := X.property.comp_left _
  let Z (j : J) : finiteRankEnd V :=
    ⟨(S.inc j).toLinearMap.comp (Y j), (hY j).comp_left _⟩
  have hz : X = ∑ j, Z j := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    ext y
    rw [LinearMap.sum_apply]
    exact (S.total (X.val y)).symm
  change FiniteRankEnd.trace X = _
  rw [hz, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [Z]
  rw [FiniteRankEnd.trace_comp_of_hasNoetherianRange (Y j) (hY j) (S.inc j).toLinearMap,
    Character.distribution_apply, ← smul_eq_mul, ← map_smul]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  ext y
  change S.proj j (T (Hecke.integratedAction L.haar ρ hρ.1 f (S.inc j y))) =
    c j • Hecke.integratedAction L.haar (τ j) (hτ j).1 f y
  rw [← Hecke.integratedAction_intertwiner L.haar (hτ j).1 hρ.1 (S.inc j), hc,
    map_smul, S.retract]

namespace PacketTable.Transfers.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K}

/-- The unnormalized packet character of a word, defined on the entire test space
without restricting the support to the associated component. -/
def wordCharacter (p : B.Presentation x) (z : p.Word) : Distribution (B.group x).X :=
  ∑ j : (B.packet x).Occ, B.sign x j (p.component z) • (B.group x).theta ((B.packet x).label j)

theorem wordCharacter_apply (p : B.Presentation x) (z : p.Word) (f : B.S.Test (B.P x).group) :
    wordCharacter p z f = ∑ j : (B.packet x).Occ,
      B.sign x j (p.component z) * B.S.theta (B.P x).group ((B.packet x).label j) f := by
  simp only [wordCharacter, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- Count one copy of the list of summands for each occurrence of the inducing
class, including coincident classes. -/
theorem traceSum_eq_of_acts (p : B.Presentation x) (N : p.Counts)
    (S : R.Splitting p N) (h : R.Acts p N) (z : p.Word) (f : B.S.Test (B.P x).group) :
    R.traceSum p z f = wordCharacter p z f := by
  rw [wordCharacter_apply, ← Equiv.sum_comp N.matchOcc, Fintype.sum_sigma]
  unfold traceSum
  refine Finset.sum_congr rfl fun j _ => ?_
  let c := (B.packet p.residual).toSupport j
  have hs := Summands.trace_scalar (B.group x) (S c) (R.adm p c)
    (fun b => (N.label c.val b).property) (R.selfMap p z c).toLinearMap
    (fun b => B.sign x (N.matchOcc ⟨j, b⟩) (p.component z))
    (fun b => h z ⟨j, b⟩ ((S c).inc b)) f
  refine hs.trans (Finset.sum_congr rfl fun b _ => ?_)
  rw [N.preserves]
  rfl

/-- The all-test direction from the scalar relation to the distributional
one, given the comparison of the operator and packet formulas under ECR2. -/
theorem alir_of_scalar (compare : LocalIntertwiningStatement.{u,v,w,i,g,r,o,a})
    (hE : D.ECR2 x) (hR : R.Scalar x) : R.ALIR x := by
  apply (compare R x hE).2.mpr
  constructor
  · intro p
    obtain ⟨N, hN, _⟩ := hR p
    exact ⟨N, hN⟩
  · intro p z f
    obtain ⟨N, ⟨⟨S⟩, _⟩, h⟩ := hR p
    exact (wordCharacter_apply p z f).symm.trans (R.traceSum_eq_of_acts p N S h z f).symm

end PacketTable.Transfers.Operators
end Langlands.Endoscopy.Classification
