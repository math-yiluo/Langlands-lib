import Langlands.Endoscopy.Weighted.LocalBlockPeeling
import Langlands.Endoscopy.Weighted.LocalModelProof
import Langlands.Endoscopy.Weighted.RationalPinnedProof
import Langlands.Endoscopy.Weighted.LeviHeightProof
import Langlands.Endoscopy.Weighted.LocalLieFamilyProof

/-! # Local realization at every admitted subsystem -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection InducedDiagramProof
open scoped ValuativeRel

universe u v w a b c
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ]
  {D : BasedDatum.{a,b,c}} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem localModelInputs [Finite Γ] (π : UnramifiedQuotient F Γ)
    (σ : Γ →* D.datum.Aut) (M : Set D.I) (e : V ≃ₗ[ℝ] RealCocharacters D)
    (p : ℕ) [Fact p.Prime] [CharP F p] : LocalModelInputs π σ M e p :=
  ⟨LocalModel.localModelStatement π σ M p, fun C =>
    ⟨rationalPinned π σ M C.M C.P C.L, leviHeightStatement π σ M C.M C.P C.L e,
      localLieFamily C e⟩⟩

namespace InducedDiagramProof

/-- The Weyl group of a reflection-stable root subset acts on the
unchanged character lattice through the original Weyl group. -/
theorem subBased_weyl_dvd (R : Set D.I)
    (h : ∀ i ∈ R, ∀ j ∈ R, D.datum.reflectionPerm i j ∈ R) :
    Nat.card (subBased R h).datum.weylGroup ∣ Nat.card D.datum.weylGroup := by
  let B := subBased R h
  let f := (RootPairing.Equiv.weightHom B.datum).domRestrict B.datum.weylGroup
  have hf : Function.Injective f.rangeRestrict := fun _ _ e =>
    Subtype.ext (RootPairing.Equiv.weightHom_injective _ (congrArg Subtype.val e))
  refine dvd_trans (Subgroup.card_dvd_of_injective f.rangeRestrict hf) ?_
  have he : leviWeyl B Set.univ = leviWeyl D R := by
    have hs : {i : ↥R | i.val ∈ R} = Set.univ := Set.eq_univ_of_forall fun i => i.property
    exact (congrArg (leviWeyl B) hs.symm).trans (leviWeyl_sub R h R (Set.Subset.refl _))
  rw [leviWeyl_univ] at he
  change Nat.card ((RootPairing.Equiv.weightHom B.datum).domRestrict B.datum.weylGroup).range ∣ _
  rw [he]
  refine dvd_trans (Subgroup.card_dvd_of_le (leviWeyl_le R)) ?_
  rw [leviWeyl_univ]
  exact Subgroup.card_range_dvd _

end InducedDiagramProof

namespace RootInduction
variable {E : RootInduction ρ σ S M} {h : InvariantCut σ M}
  {L : h.Interval} {R : Node S} (hr : (h.cuts E).Admits L R)

/-- Use the original character and cocharacter lattices, with roots
restricted to an admitted subsystem in any Levi. -/
def admittedDatum : InducedDatum ρ R where
  H := subBased R.val ((h.cuts E).closed L.cut.levi hr).reflect
  η := subAction ρ R.val ((h.cuts E).closed L.cut.levi hr).reflect
    ((h.cuts E).closed L.cut.levi hr).stable
  T := {j | j.val ∈ S}
  restrict := subRestriction ρ R.val ((h.cuts E).closed L.cut.levi hr).reflect
    ((h.cuts E).closed L.cut.levi hr).stable S R.property
  index := Equiv.refl _
  root _ := rfl
  pairing _ _ := rfl
  action _ _ := rfl
  roots _ := Iff.rfl
  levi := by
    obtain ⟨z, hz, hm⟩ := id h
    apply InvariantCut.levi
    refine ⟨z, E.fixed_cut z hz hm, ?_⟩
    intro j
    change j.val ∈ S ↔ z (D.datum.root j.val) = 0
    exact (Set.ext_iff.mp ((h.cuts E).inter hr) j.val).symm.trans
      ((and_iff_right j.property).trans (hm j.val))

variable [Finite Γ] (π : UnramifiedQuotient F Γ) (e : V ≃ₗ[ℝ] RealCocharacters D)

/-- A normalized local family at a node, with no auxiliary places chosen. -/
structure NodeModel (ρ : Γ →* D.datum.Aut) {S : Set D.I} (R : Node S) where
  datum : InducedDatum ρ R
  C : LocalLevi π datum.η datum.T
  U : LocalLieFamily C (datum.frame e)
  normalized : U.Normalized

include hr in
theorem nodeModel_nonempty (hc : E.HasChamber) (p : ℕ) [Fact p.Prime] [CharP F p]
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ) :
    Nonempty (NodeModel π e ρ R) := by
  let B := admittedDatum hr
  have hd : Nat.card B.H.datum.weylGroup ∣ Nat.card D.datum.weylGroup :=
    subBased_weyl_dvd R.val ((h.cuts E).closed L.cut.levi hr).reflect
  obtain ⟨C, U, hu⟩ := (localModelInputs π B.η B.T (B.frame e) p).family
    (fun hp => hw (dvd_trans hp hd)) hg B.levi (B.directions h hc ((h.cuts E).inter hr))
  exact ⟨⟨B, C, U, hu⟩⟩

end RootInduction
end Langlands.Endoscopy.Weighted
