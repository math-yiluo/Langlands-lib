import Langlands.Endoscopy.Weighted.ToralValues
import Langlands.Endoscopy.Weighted.ScalarDiagram
import Langlands.Endoscopy.Weighted.RegularQuotientJet
import Langlands.Endoscopy.Weighted.ParameterJet

/-! # Uniform constancy of the local equation on scalar extensions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard PrimeDescent LocalField Filter
open scoped ValuativeRel

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum}
    {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D}
local notation "Ω" => SeparableClosure F
local notation "ν" => algebraicExtensionAddValuation F Ω

theorem LocalLieFamily.eventually_nearbyDepth {C : LocalLevi π ρ S}
    (U : LocalLieFamily C e) (b : RegularParameter π ρ S) {X : ToralPoint D Ω}
    (hx : toralOrbit S X = b.val) : ∀ᶠ n in atTop, U.NearbyDepth b X n := by
  obtain ⟨N, hN⟩ := U.exists_nearbyDepth b hx (toralRegular_of_toralOrbit b hx)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro m hm
  exact hN (hn.trans hm)

namespace RootInduction.LocalData
variable {E : RootInduction ρ σ S M} {A : InducedDiagram E}
    {L : E.LocalData A π e} {b : RegularParameter π ρ S}
    {X : ToralPoint D (SeparableClosure F)} {n : ℕ}

/-- A single depth for the quotient, the ordinary pair and all induced rows. -/
structure DiagramDepth (L : E.LocalData A π e) (b : RegularParameter π ρ S)
    (X : ToralPoint D Ω) (n : ℕ) : Prop where
  jet : LeviJetDepth S ν X n
  ordinary : L.U.NearbyDepth (E.image b) X n
  induced (i : E.Row) :
    (L.Ui i).NearbyDepth ((A i).restrict.map b) (X.comp (A i).restrict.e.toLinearMap) n

theorem eventually_diagramDepth (L : E.LocalData A π e) (b : RegularParameter π ρ S)
    (hx : toralOrbit S X = b.val) : ∀ᶠ n in atTop, L.DiagramDepth b X n := by
  have hr : ∀ᶠ n in atTop, ∀ i : E.Row,
      (L.Ui i).NearbyDepth ((A i).restrict.map b) (X.comp (A i).restrict.e.toLinearMap) n :=
    eventually_all.mpr fun i => (L.Ui i).eventually_nearbyDepth _ ((A i).restrict.map_rep hx)
  filter_upwards [LeviJetDepth.eventually S (ν) (toralRegular_of_toralOrbit b hx),
    L.U.eventually_nearbyDepth _ (E.projects b X hx), hr] with n hd ho hi
  exact ⟨hd, ho, hi⟩

namespace ScalarDiagram
variable {P : UnramifiedStage F} [Algebra F (SeparableClosure P.K)]
    [IsScalarTower F P.K (SeparableClosure P.K)]
    {hn : Module.finrank F P.K ≡ 1 [MOD Nat.card Γ]}
    (R : L.ScalarDiagram b P (P.parameter hn b))
    {b' : RegularParameter (P.quotient π hn) ρ S}
    {Y : ToralPoint D (SeparableClosure P.K)}
    (hx : toralOrbit S X = b.val) (hd : L.DiagramDepth b X n)
    (hv : ∀ d : ℕ, d ∣ Nat.card D.datum.weylGroup →
      algebraicExtensionAddValuation F (SeparableClosure F) (d : SeparableClosure F) = 0)
    (hy : toralOrbit S Y = b'.val) (h : P.ToralMatch n X Y)

include hx hd hv hy h in
theorem ordinary_eq :
    R.data.U.family.value (E.image (P.parameter hn b)) (R.data.character (P.parameter hn b)) =
      R.data.U.family.value (E.image b') (R.data.character b') :=
  nearby_character_eq hd.ordinary le_rfl hv (fun _ => rfl) R.ordinary hx
    (P.parameter_rep hn hx) hy h (R.data.isCharacter _) (R.data.isCharacter _)

include hx hd hv hy h in
theorem induced_eq (i : E.Row) :
    (R.data.Ui i).family.value ((A i).restrict.map (P.parameter hn b)) (fun _ => 1) =
      (R.data.Ui i).family.value ((A i).restrict.map b') (fun _ => 1) :=
  LocalLieFamily.NearbyDepth.trivial_eq (hd.induced i) le_rfl
    (fun d hdiv => hv d (hdiv.trans (E.weyl_dvd A i)))
    (fun _ => rfl) (R.induced i) ((A i).restrict.map_rep (P.parameter_rep hn hx))
    ((A i).restrict.map_rep hy) (h.restrict (A i).restrict)

include hx hd hv hy h in
theorem equation_iff_of_match : R.data.Equation (P.parameter hn b) ↔ R.data.Equation b' := by
  have hr : (fun i : E.Row =>
      (R.data.Ui i).family.value ((A i).restrict.map (P.parameter hn b)) (fun _ => 1)) =
      fun i => (R.data.Ui i).family.value ((A i).restrict.map b') (fun _ => 1) :=
    funext (R.induced_eq hx hd hv hy h)
  unfold Equation
  rw [R.ordinary_eq hx hd hv hy h, hr]

include hx hd in
theorem equation_iff_of_parameterJet {k : Type*} [Field k] [Finite k] [Algebra k Ω]
    (hw : IsUnit (Nat.card D.datum.weylGroup : Ω)) (hb : b.Integral) (hb' : b'.Integral)
    (hj : P.ParameterJet k (leviJetOrder S n) b b') :
    R.data.Equation (P.parameter hn b) ↔ R.data.Equation b' := by
  obtain ⟨Z, ⟨hz, hm⟩, _⟩ := hj.existsUnique_match hb hb' hx hd.jet.roots hw
  exact R.equation_iff_of_match hx hd (RootJetDepth.weyl_orders k hw) hz hm

end ScalarDiagram
end RootInduction.LocalData
end Langlands.Endoscopy.Weighted
