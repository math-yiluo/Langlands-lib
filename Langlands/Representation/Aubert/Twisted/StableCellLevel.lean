import Langlands.Representation.Aubert.General.OppositeCellUnit
import Langlands.Representation.Aubert.Twisted.LeviTransport

/-! # Stable levels and transport of sections in the open cell -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
open CategoryTheory
universe uG uV

namespace Langlands.Aubert.Twisted
open General General.FaceStage

variable {G B : Type uG} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
  {θ : G ≃ₜ* G} {σ : B ≃ₜ* B} {Q M N U : Subgroup G} {b : B ≃ₜ* M}

/-- Intersect a level with its preimage under the component automorphism. -/
def stablePart (θ : G ≃ₜ* G) (K : OpenSubgroup G) : OpenSubgroup G :=
  K ⊓ OpenSubgroup.comap θ.toMonoidHom θ.continuous K

theorem stablePart_mem (hθ : Function.Involutive θ) (K : OpenSubgroup G) (g : G) :
    g ∈ stablePart θ K ↔ θ g ∈ stablePart θ K := by
  change (g ∈ K ∧ θ g ∈ K) ↔ (θ g ∈ K ∧ θ (θ g) ∈ K)
  rw [hθ, and_comm]

theorem stablePart_level (hQ : ∀ x, x ∈ Q ↔ θ x ∈ Q) (hU : ∀ x, x ∈ U ↔ θ x ∈ U)
    (hd : ∀ x : G, x ∈ Q → x ∈ U → x = 1)
    {K : OpenSubgroup G} (hK : IsOppositeCellLevel Q U K) :
    IsOppositeCellLevel Q U (stablePart θ K) := by
  intro x hx
  change x ∈ K ∧ θ x ∈ K at hx
  obtain ⟨q, hq, u, hu, huK, he⟩ := hK x hx.1
  obtain ⟨q', hq', u', hu', huK', he'⟩ := hK (θ x) hx.2
  have h : q'⁻¹ * θ q = u' * (θ u)⁻¹ := by
    rw [he, map_mul] at he'
    calc
      _ = q'⁻¹ * (θ q * θ u) * (θ u)⁻¹ := by group
      _ = _ := by rw [he']; group
  have h1 := hd _ (Q.mul_mem (Q.inv_mem hq') ((hQ q).mp hq))
    (by rw [h]; exact U.mul_mem hu' (U.inv_mem ((hU u).mp hu)))
  rw [h, mul_inv_eq_one] at h1
  exact ⟨q, hq, u, hu, ⟨huK, show θ u ∈ K from h1 ▸ huK'⟩, he⟩

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]

omit [LocallyCompactSpace G] in
theorem exists_stable_level (hθ : Function.Involutive θ)
    (hQ : ∀ x, x ∈ Q ↔ θ x ∈ Q) (hU : ∀ x, x ∈ U ↔ θ x ∈ U)
    (hd : ∀ x : G, x ∈ Q → x ∈ U → x = 1)
    (hcof : ∀ W : OpenSubgroup G, ∃ K : OpenSubgroup G,
      IsCompact (K : Set G) ∧ IsOppositeCellLevel Q U K ∧ K ≤ W)
    (W : OpenSubgroup G) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ IsOppositeCellLevel Q U K ∧
      K ≤ W ∧ ∀ g, g ∈ K ↔ θ g ∈ K := by
  obtain ⟨K, hc, hf, hw⟩ := hcof W
  exact ⟨stablePart θ K, hc.inter_right (K.isClosed.preimage θ.continuous),
    stablePart_level hQ hU hd hf, le_trans inf_le_left hw, stablePart_mem hθ K⟩

variable (L : LeviCompatibility Q N b θ σ) (h : IsSemidirectDecomposition Q M N)
  (hc : IsClosed (N : Set G))

/-- Transport an open-cell section at an invariant level. -/
theorem LeviCompatibility.induce_cell {X Y : SmoothRep.{0,uG,max uG uV} ℂ B}
    (T : Transport σ X Y) (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (hk : ∀ g, g ∈ K ↔ θ g ∈ K) (x : X)
    (hx : x ∈ fixedVectors (inducingRepresentation h hc (SmoothRep.pullback b.symm X))
      (Induction.conjOpenSubgroup Q K 1).toSubgroup)
    (hy : T.lin x ∈ fixedVectors (inducingRepresentation h hc (SmoothRep.pullback b.symm Y))
      (Induction.conjOpenSubgroup Q K 1).toSubgroup) :
    (L.induce.{uG,uV} h hc T).lin (cellFunction h hc (SmoothRep.pullback b.symm X) K hK x hx) =
      cellFunction h hc (SmoothRep.pullback b.symm Y) K hK (T.lin x) hy := by
  let f := cellFunction h hc (SmoothRep.pullback b.symm X) K hK x hx
  let g := (L.induce.{uG,uV} h hc T).lin f
  apply smoothFunctions_ext
  intro y
  by_cases he : ∃ q : Q, ∃ k : K, y = (q : G) * (k : G)
  · obtain ⟨q, k, rfl⟩ := he
    erw [cellFunction_apply (SmoothRep.pullback b.symm Y) K hK (T.lin x) hy q k]
    refine (g.1.2 q (k : G)).trans (congrArg _ ?_)
    change T.lin (coarseEval.{uG,uV} h hc b X f (θ.symm k)) = T.lin x
    let k' : K := ⟨θ.symm k, (hk _).mpr (by rw [θ.apply_symm_apply]; exact k.property)⟩
    have h1 := cellFunction_apply (SmoothRep.pullback b.symm X) K hK x hx 1 k'
    rw [OneMemClass.coe_one, one_mul, map_one, Module.End.one_apply] at h1
    exact congrArg T.lin h1
  · have hn : ¬ ∃ q : Q, ∃ k : K, θ.symm y = (q : G) * (k : G) := by
      rintro ⟨q, k, hqk⟩
      apply he
      refine ⟨⟨θ q, (L.parabolic _).mp q.property⟩, ⟨θ k, (hk _).mp k.property⟩, ?_⟩
      simpa only [θ.apply_symm_apply, map_mul] using congrArg θ hqk
    erw [cellFunction_eq_zero (SmoothRep.pullback b.symm Y) K hK (T.lin x) hy y he]
    change T.lin (coarseEval.{uG,uV} h hc b X f (θ.symm y)) = 0
    exact (congrArg T.lin (cellFunction_eq_zero (SmoothRep.pullback b.symm X) K hK x hx _ hn)).trans
      (map_zero _)

section Unit
open MeasureTheory
variable {P : Subgroup G} (d : IsSemidirectDecomposition P M U) (hu : IsClosed (U : Set G))

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

variable (ν : Measure U) [ν.IsHaarMeasure] [ν.Regular]
  (hp : Continuous h.projection) (hd : ∀ g : G, g ∈ Q → g ∈ U → g = 1)
  (hcof : ∀ W : OpenSubgroup G, ∃ K : OpenSubgroup G,
    IsCompact (K : Set G) ∧ IsOppositeCellLevel Q U K ∧ K ≤ W)
  (hmod : ∀ m : M,
    ((HaarModulus.closedInverseHalfCharacter U hu M d.levi_le_normalizer m : ℂˣ) : ℂ) *
    ((HaarModulus.closedHalfCharacter N hc Q h.le_normalizer
      ⟨m, h.levi_le m.property⟩ : ℂˣ) : ℂ) *
    ((Jacquet.complexCharacter (HaarModulus.closedRestrictCharacter U hu M
      d.levi_le_normalizer) m : ℂˣ) : ℂ) = 1)

/-- The normalized open-cell unit commutes with transport over an involution.
Both representatives can be taken at the same level and with the same volume. -/
theorem LeviCompatibility.cell_unit (R : LeviCompatibility P U b θ σ)
    (hθ : Function.Involutive θ) {X Y : SmoothRep.{0,uG,max uG uV} ℂ B}
    (T : Transport σ X Y) (x : X) :
    (R.restrict d hu (L.induce.{uG,uV} h hc T)).lin
      (SmoothRep.hom ((oppositeCellUnit.{uG,uV} h hc hu d.levi_le_normalizer ν hp hd hcof hmod).app
        (SmoothRep.pullback b.symm X)) x) =
    SmoothRep.hom ((oppositeCellUnit.{uG,uV} h hc hu d.levi_le_normalizer ν hp hd hcof hmod).app
      (SmoothRep.pullback b.symm Y)) (T.lin x) := by
  obtain ⟨W, hw⟩ := exists_openSubgroup_forall_mem_fixedVectors (hU := hc) hp
    (SmoothRep.pullback b.symm X) x
  obtain ⟨W', hw'⟩ := exists_openSubgroup_forall_mem_fixedVectors (hU := hc) hp
    (SmoothRep.pullback b.symm Y) (T.lin x)
  obtain ⟨K, hK, hf, hle, hk⟩ := exists_stable_level hθ L.parabolic R.radical hd hcof (W ⊓ W')
  have hx := hw K (le_trans hle inf_le_left)
  have hy := hw' K (le_trans hle inf_le_right)
  erw [oppositeCellUnit_app_apply.{uG,uV} h hc hu d.levi_le_normalizer ν hp hd hcof hmod
      (SmoothRep.pullback b.symm X) K hK hf x hx,
    oppositeCellUnit_app_apply.{uG,uV} h hc hu d.levi_le_normalizer ν hp hd hcof hmod
      (SmoothRep.pullback b.symm Y) K hK hf (T.lin x) hy,
    map_smul, R.restrict_mk, L.induce_cell.{uG,uV} h hc T K hK hk x hx hy]
  rfl

end Unit
end Langlands.Aubert.Twisted
