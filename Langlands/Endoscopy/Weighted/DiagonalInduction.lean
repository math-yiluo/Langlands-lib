import Langlands.Endoscopy.Weighted.InducedDiagramProof
import Langlands.Endoscopy.Weighted.DiagonalLift

/-! # Diagonal interpolation data for an endoscopic induction -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction
open Nonstandard InducedDiagramProof DiagonalPencil LocalField
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 13000

universe u
variable {D : BasedDatum} {Γ : Type*} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} (E : RootInduction ρ σ S M)

include E in
theorem endoscopic_closed : IsClosedStable ρ S := by
  refine ⟨?_, endoscopic_stable E⟩
  intro i hi j hj
  obtain ⟨hi, hi'⟩ := (E.roots i).mp hi
  obtain ⟨hj, hj'⟩ := (E.roots j).mp hj
  refine (E.roots _).mpr ⟨?_, coroot_reflect E.κ hi' hj'⟩
  obtain ⟨y, hy⟩ := E.levi.1
  rw [hy] at hi hj ⊢
  change D.datum.toLinearMap (D.datum.root i) y = 0 at hi
  change D.datum.toLinearMap (D.datum.root (D.datum.reflectionPerm i j)) y = 0
  rw [D.datum.root_reflectionPerm, D.datum.reflection_apply, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, hi, smul_zero, sub_zero]
  exact hj

/-- The endoscopic Levi root datum on the original pair of lattices. -/
abbrev endoscopicDatum : RootDatum S D.X D.Y := subDatum S E.endoscopic_closed.reflect

def endoscopicAction : Γ →* E.endoscopicDatum.Aut :=
  subAction ρ S E.endoscopic_closed.reflect E.endoscopic_closed.stable

def endoscopicChart : LeviQuotientChart D S E.endoscopicDatum where
  weight := LinearEquiv.refl ℤ _
  index := Equiv.refl _
  root _ := rfl
  pairing _ _ := rfl

theorem endoscopic_matches : E.endoscopicChart.MatchesAction ρ E.endoscopicAction :=
  fun _ => ⟨1, fun _ => rfl⟩

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Finite Γ] (π : UnramifiedQuotient F Γ) (r : ℕ) [NeZero r]

/-- The finite fields, twisting and regular auxiliary data used to interpolate
on a diagonal pencil for this induction. -/
structure DiagonalModel where
  k : Type u
  K : Type u
  L : Type
  [baseField : Field k]
  [baseFinite : Finite k]
  [upperField : Field K]
  [upperFinite : Finite K]
  [auxField : Field L]
  [auxFinite : Finite L]
  [extension : Algebra k K]
  [toAux : Algebra k L]
  [auxExtension : Algebra K L]
  [auxTower : IsScalarTower k K L]
  [constants : Algebra k F]
  [closure : Algebra k (SeparableClosure F)]
  [tower : IsScalarTower k F (SeparableClosure F)]
  card : Nat.card k = residueCardinality F
  large : r * Nat.card D.I < Nat.card k
  exponent : 1 < r
  twist : DiagonalTwist π k K r
  auxDegree : Module.finrank K L = Nat.card (leviWeyl D S)
  data : RegularData (k := k) E.endoscopicChart (E.endoscopicAction.comp twist.d) L

namespace DiagonalModel
attribute [instance] baseField baseFinite upperField upperFinite auxField auxFinite
  extension toAux auxExtension auxTower constants closure tower

variable {r}

private theorem of_twist {k K : Type u} [Field k] [Finite k] [Field K] [Finite K]
    [Algebra k K] [Algebra k F] [Algebra k (SeparableClosure F)] [IsScalarTower k F (SeparableClosure F)]
    (W : DiagonalTwist π k K r) (hc : Nat.card k = residueCardinality F)
    (hr : 1 < r) (hq : r * Nat.card D.I < residueCardinality F)
    (hw : IsUnit (Nat.card D.datum.weylGroup : k)) : Nonempty (E.DiagonalModel π r) := by
  rw [← hc] at hq
  have hq' : Nat.card D.I < Nat.card k :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (NeZero.pos r)) hq
  obtain ⟨L, _, _, _, _, _, hL, ⟨A⟩⟩ := RegularData.exists_extension W.P E.endoscopicChart
    (E.endoscopicAction.comp W.d) hw hq'
  exact ⟨{ k := k, K := K, L := L, card := hc, large := hq, exponent := hr,
           twist := W, auxDegree := hL, data := A }⟩

theorem nonempty (p : ℕ) [Fact p.Prime] [CharP F p]
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hr : 1 < r) (hp : ¬ p ∣ r) (hd : Nat.card Γ ∣ r)
    (hq : r * Nat.card D.I < residueCardinality F) : Nonempty (E.DiagonalModel π r) := by
  obtain ⟨Q, _, _, _, _, ⟨W⟩⟩ := DiagonalTwist.exists_twist π p hp hd
  have : CharP 𝓀[F] p := (algebraMap 𝓀[F] F).charP (algebraMap 𝓀[F] F).injective p
  apply of_twist E π W rfl hr hq
  rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff 𝓀[F] p]

variable {π E} (B : E.DiagonalModel π r)

/-- Prescriptions at the distinguished fibre for this model. -/
abbrev Jet (X : ToralPoint D (SeparableClosure F)) (N : ℕ) := B.twist.Jet B.data X N

theorem jet_nonempty {b : RegularParameter π ρ S} (hb : b.Integral)
    {X : ToralPoint D (SeparableClosure F)} (hx : toralOrbit S X = b.val) (N : ℕ) :
    Nonempty (B.Jet X N) :=
  B.twist.jet_nonempty B.data E.endoscopic_matches hb hx N

end DiagonalModel
end Langlands.Endoscopy.Weighted.RootInduction
