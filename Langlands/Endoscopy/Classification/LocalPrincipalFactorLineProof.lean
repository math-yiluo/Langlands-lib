import Langlands.Endoscopy.Classification.LocalPrincipalFactorLine
import Langlands.Group.GL.LocalFieldTopology
import Langlands.Representation.Twist.ContinuousCharacterProof
import Langlands.Topology.LocallyProfiniteProof

/-! # The character of a central translation -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme SimultaneousTransfer TwistedTransferFactor Principal
open scoped PointInstances
universe u g r

variable {F : Type u} [Field F]

namespace RootLine

private theorem fixedArgument {L : RootLine F} {α : L.D.X} {b : Fˣ} {r : RootTerm F}
    (i : r.K →ₐ[F] L.D.K) (hb : r.typeTwo = L.D.b α) (hs : r.dualNorm = L.D.s α)
    (hz : i (r.norm : r.K) = (L.D.z α : L.D.K) * (algebraMap F L.D.K (b : F)) ^ L.weight α)
    (ha : i (r.a : r.K) = (L.D.a α : L.D.K)) (hw : L.weight α = 0) :
    i (rootArgument r.typeTwo r.dualNorm r.norm r.a) =
      rootArgument (L.D.b α) (L.D.s α) (L.D.z α) (L.D.a α) := by
  rw [hw, zpow_zero, mul_one] at hz
  rw [hb, hs]
  unfold rootArgument
  split_ifs <;> simp [hz, ha]

theorem AtRoot.value_eq {L : RootLine F} {α : L.D.X} (hα : α ∈ L.D.R)
    {b c : Fˣ} {r s : RootTerm F} (hr : L.AtRoot α b r) (hs : L.AtRoot α c s) :
    r.value = s.value := by
  obtain ⟨i, hi, si, zi, ai, ci⟩ := hr
  obtain ⟨j, hj, sj, zj, aj, cj⟩ := hs
  unfold RootTerm.value
  obtain ⟨mi, ei⟩ := ci (Units.mk0 _ r.nonzero)
  obtain ⟨mj, ej⟩ := cj (Units.mk0 _ s.nonzero)
  rw [ei, ej]
  by_cases h : TransferFactor.IsSymmetric L.D.ρ α
  · obtain ⟨σ, hσ⟩ := h
    have he := L.invariant σ α hα
    rw [hσ, L.opposite α hα] at he
    have hw : L.weight α = 0 := by omega
    apply congrArg (L.χ α)
    apply Units.ext
    exact (fixedArgument i hi si zi ai hw).trans (fixedArgument j hj sj zj aj hw).symm
  · exact (L.minimal α hα h _ mi).trans (L.minimal α hα h _ mj).symm

theorem Displays.deltaII_eq {L : RootLine F} {b c : Fˣ} {R S : RootProduct F}
    (hR : L.Displays b R) (hS : L.Displays c S) : R.deltaII = S.deltaII := by
  obtain ⟨e, he⟩ := hR
  obtain ⟨f, hf⟩ := hS
  unfold RootProduct.deltaII
  rw [← Equiv.prod_comp e, ← Equiv.prod_comp f]
  exact Finset.prod_congr rfl fun O _ => (he O).value_eq (L.D.rep_mem O) (hf O)

end RootLine

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

namespace CentralParameter

variable (A : CentralParameter F)

private def point (b : Fˣ) : (GaloisSide F → PUnit.{1}) × (AlgebraicClosure F)ˣ :=
  (1, Units.map (algebraMap F (AlgebraicClosure F)).toMonoidHom b)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem point_mul (b c : Fˣ) : point (b * c) = point b * point c := by
  exact Prod.ext (Subsingleton.elim _ _) (map_mul _ b c)

private theorem point_cycle (b : Fˣ) : (TorusComplex.points A.act).IsCycle (point b) := by
  refine ⟨IsLocallyConstant.const _, fun _ _ => Subsingleton.elim _ _, fun σ => ?_⟩
  have h : A.act σ (point b).2 = (point b).2 := by
    apply Units.ext
    rw [A.action]
    exact σ.commutes (b : F)
  change (1 : (AlgebraicClosure F)ˣ) = (point b).2⁻¹ * A.act σ (point b).2
  rw [h, inv_mul_cancel]

private theorem param_cycle :
    (TorusComplex.parameters (1 : WeilSide F →* MulAut ℂˣ)).IsCycle (A.param, 1) := by
  exact ⟨A.param.continuous, fun σ τ => map_mul A.param σ τ, fun _ => Subsingleton.elim _ _⟩

theorem value_mul (b c : Fˣ) : A.value (b * c) = A.value b * A.value c := by
  change (A.pairing.pair (point (b * c)) (A.param, 1))⁻¹ = _
  rw [point_mul, A.pairing.mul_left _ _ _ (A.point_cycle b) (A.point_cycle c)
    (by rw [← point_mul]; exact A.point_cycle _) A.param_cycle, mul_inv]
  rfl

/-- The inverse abelian pairing as a character of the split torus. -/
def character : Fˣ →* ℂˣ where
  toFun := A.value
  map_one' := by
    have h := A.value_mul 1 1
    rw [one_mul] at h
    exact mul_left_cancel (show A.value 1 * A.value 1 = A.value 1 * 1 by rw [← h, mul_one])
  map_mul' := A.value_mul

theorem locallyConstant : IsLocallyConstant A.character := by
  have := LocalFieldTopology.units_locallyCompactSpace F
  have := LocalFieldTopology.units_totallyDisconnectedSpace F
  have : NonarchimedeanGroup Fˣ := by
    refine ⟨fun U hU => ?_⟩
    obtain ⟨H, _, hH⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig _).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
    exact ⟨H, hH⟩
  have h := RankinSelberg.isLocallyConstant_of_continuous_complex_character
    A.character A.continuous.inv
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro b
  obtain ⟨U, ho, hb, he⟩ := (IsLocallyConstant.iff_exists_open _).mp h b
  exact ⟨U, ho, hb, fun c hc => Units.ext (he c hc)⟩

variable {A}

theorem Restricts.deltaImp_eq {b : Fˣ} {p : PairingTerm F} (h : A.Restricts b p) :
    p.deltaImp = A.value b := by
  obtain ⟨f, g, hn, ⟨u, hu⟩, hg⟩ := h
  change p.geometric = f.push (point b) * p.X.boundary u at hu
  have hc := p.geometric_cycle
  rw [hu] at hc
  have hn' := hn _ _ (A.point_cycle b) p.dual_cycle
  rw [hg] at hn'
  unfold PairingTerm.deltaImp
  rw [hu, p.pairing.change_left _ _ _ (f.cycle (A.point_cycle b)) p.dual_cycle hc, ← hn']
  rfl

theorem Compares.factor_eq {X : Type*} {b : Fˣ} {B : Bifactor F X} {x y : X}
    (h : A.Compares b B x y) {Δ : X → ℂˣ} (hΔ : B.IsFactor Δ) :
    Δ y = A.value b * Δ x := by
  obtain ⟨⟨L, hx, hy⟩, hp⟩ := h
  have hr := hΔ y x
  rw [Bifactor.relative, hy.deltaII_eq hx, mul_inv_cancel, one_mul, hp.deltaImp_eq] at hr
  rw [← hr, inv_mul_cancel_right]

end CentralParameter

theorem factorLine : FactorLineStatement.{u,g,r} := by
  intro F _ _ _ _ _ A
  refine ⟨A.character, A.locallyConstant, fun _ => rfl, ?_⟩
  intro G H _ _ _ _ _ _ α P E S N M U V θ C R T δ ε e b hR hT h x
  have hx : C.e.symm x.val.point ∈ N.locus E δ.val := by
    by_contra hn
    have he := hR x
    rw [NormData.extend, dite_eq_right hn, mul_zero] at he
    exact (R.factor x.val).ne_zero he
  have hy : C.e.symm (e x).val.point ∈ N.locus E ε.val := by
    by_contra hn
    have he := hT (e x)
    rw [NormData.extend, dite_eq_right hn, mul_zero] at he
    exact (T.factor (e x).val).ne_zero he
  have hΔ := (h x hx hy).factor_eq M.factors.ratio
  apply Units.ext
  rw [Units.val_mul, hT, hR, NormData.extend, dite_eq_left hy, NormData.extend, dite_eq_left hx,
    hΔ, Units.val_mul, mul_left_comm]
  rfl

end Langlands.Endoscopy.Classification.PrincipalCuts
