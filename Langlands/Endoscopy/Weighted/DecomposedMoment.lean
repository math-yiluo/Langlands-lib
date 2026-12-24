import Langlands.Endoscopy.Weighted.DecomposedProduct
import Langlands.Endoscopy.Weighted.TransverseMoment
import Langlands.Endoscopy.Weighted.DiagonalOrders

/-! # A single transverse moment formula for all the auxiliary rows -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection RationalLie LocalField Ngo InvariantCoordinates MvPolynomial
open scoped ValuativeRel
universe u t v' v w a b c
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 16000

variable {K : Type t} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {Γ : Type v} [Group Γ]
  {Δ : Type v'} [Group Δ] [Finite Δ] {δ : UnramifiedQuotient K Δ}
  {D : BasedDatum.{a,b,c}} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}
  {p : ℕ} [hp : Fact p.Prime] [hK : CharP K p]
  {hw : ¬ p ∣ Nat.card D.datum.weylGroup} {f : Δ →* Γ}
  (he : InvariantFrame σ e) (hΔ : ¬ p ∣ Nat.card Δ)
  (hv : TransverseMomentStatement.{t,v',a,b,c,w} δ p)
  {b : RegularParameter δ (ρ.comp f) S} {Z : ToralPoint D (SeparableClosure K)}
  (hz : toralOrbit S Z = b.val) (hb : b.Integral)
  {i : D.I} {x : K} {m : ℂ}

local notation "shell" => ((1 - (residueCardinality K : ℝ)⁻¹ : ℝ) : ℂ)

namespace InducedDatum
variable {R : Node S} (B : InducedDatum ρ R) (P : (B.along f).AtPlace δ e)

include hw he hΔ hz hb in
/-- The restricted root has the same rational value. The normalization
by length is always computed in the local fixed space for this row. -/
theorem moment_of_transverse (E : RootInduction ρ σ S M)
    (hv : TransverseMomentStatement.{t,v',a,b,c,w} δ p)
    (hu : ∀ j ∈ S, algebraicExtensionAddValuation K (SeparableClosure K) (Z (D.datum.root j)) = 0)
    (ht : ToralPoint.Transverse K Z S i)
    (hx : algebraMap K (SeparableClosure K) x = Z (D.datum.root i)) (ho : FML.ord K x = 1)
    (hm : (P.U.localBlock ((B.restrict.along f).map b) (fun _ => 1)).mass = m)
    (k : B.H.I) (hk : (B.index k).val = i) :
    P.U.rootMoment P.normalized.integral.pinning ((B.restrict.along f).map b) (fun _ => 1) k =
      shell * m := by
  rw [← hm]
  refine hv P.U (fun h => hw (h.trans B.quotientChart.weyl_card_dvd)) hΔ
    ((B.invariant (he.twist E)).along f) P.normalized _ _ ((B.restrict.along f).map_rep hz)
    (((B.restrict.along f).integral_iff b).mpr hb) ?_ k (B.restrict_transverse ht k hk) x ?_ ho _
  · intro j hj
    change algebraicExtensionAddValuation K (SeparableClosure K) (Z (B.restrict.e (B.H.datum.root j))) = 0
    rw [B.root]
    exact hu _ ((B.roots j).mp hj)
  · change _ = Z (B.restrict.e (B.H.datum.root k))
    rw [B.root, hk, hx]


end InducedDatum

namespace RootInduction
variable (E : RootInduction ρ σ S M)

include E hz hb in
/-- The order bound on the full and endoscopic products suffices after
pullback along any decomposition homomorphism. -/
theorem auxiliaryOrders_of_bound
    (hs : algebraicExtensionAddValuation K (SeparableClosure K) Z.rootProduct +
      algebraicExtensionAddValuation K (SeparableClosure K) (Z.productOn S) ≤ ((2 : ℝ) : WithTop ℝ)) :
    algebraicExtensionAddValuation K (SeparableClosure K) (Z.productOn Mᶜ) = 0 ∨
      ToralPoint.TransverseOrders K Z M := by
  have hS := RegularParameter.integralRootOrders hb hz E.endoscopic_closed.reflect (Set.Subset.refl S)
  have hM := RegularParameter.integralRootOrders hb hz (PairedChamber.levi_closed E.levi).reflect E.subset
  rcases hS.cases_of_bound hM hs with h | h | h | h
  · exact .inl (by simpa using h.compl)
  · exact .inl (by simpa using h.compl)
  · exact .inl (by simpa using h.compl)
  · exact .inr ⟨by simpa using h.levi, by simpa using h.compl⟩

end RootInduction

namespace RootInduction.LocalData.DecomposedPlace
variable [Finite Γ] {A : InducedDiagram E} {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]
  {L : E.LocalData A π e} {hg : ¬ p ∣ Nat.card Γ} {hc : E.HasChamber}
  (X : L.DecomposedPlace hw hg hc δ f)

include he hΔ hv hz hb in
/-- Only the last order pattern can have a transverse root outside the
Levi. In that case the restriction of every Levi root is a unit. -/
theorem commonMoment_of_mass
    (ho : algebraicExtensionAddValuation K (SeparableClosure K) (Z.productOn Mᶜ) = 0 ∨
      ToralPoint.TransverseOrders K Z M)
    (χ : LeviClasses (X.U.y (E.localImage f b)) → ℂ)
    (hm : X.CommonMass b χ m) (hi : i ∉ M) (ht : ToralPoint.Transverse K Z S i)
    (hx : algebraMap K (SeparableClosure K) x = Z (D.datum.root i)) (hord : FML.ord K x = 1) :
    X.CommonMoment b χ i (shell * m) := by
  have hint := (b.integral_iff hz).mp hb
  rcases ho with h | h
  · have hu : ToralPoint.UnitOutside K Z M := (ToralPoint.unitOutside_iff hint).mpr h
    exact (zero_ne_one ((hu i hi).symm.trans ht.simple)).elim
  have hu := ToralPoint.unit_of_productOn hint h.levi
  have hu' := fun j hj => hu j (E.subset hj)
  refine ⟨?_, fun j => ?_, fun N hn R hr => ?_⟩
  · have hz' := E.localProjects f b Z hz
    rw [← hm.original]
    exact hv X.U hw hΔ (he.along f) X.normalized _ _ hz'
      (((E.localImage f b).integral_iff hz').mpr hint) hu i (ht.mono E.subset hi) x hx hord χ
  · exact (A j).moment_of_transverse (hw := hw) he hΔ hz hb (X.induced j)
      E hv hu' ht hx hord (hm.induced j)
  · exact (L.lowerModel hw hg hc N R hr).datum.moment_of_transverse (hw := hw) he hΔ hz hb
      (X.lower N hn R hr) E hv hu' ht hx hord (hm.lower N hn R hr)

/-- Supply the scalar tests from one common unweighted mass and the local
moment formula, using the inverse-parameter character throughout. -/
def factorOfMass (d : ℕ) (hd : 0 < d) (hm : X.CommonMass b (X.character b) m)
    (he : InvariantFrame σ e) (hΔ : ¬ p ∣ Nat.card Δ)
    (hv : TransverseMomentStatement.{t,v',a,b,c,w} δ p)
    (hz : toralOrbit S Z = b.val) (hb : b.Integral)
    (ho : algebraicExtensionAddValuation K (SeparableClosure K) (Z.productOn Mᶜ) = 0 ∨
      ToralPoint.TransverseOrders K Z M) :
    L.LocalFactor.{u,t,v'} hw hg hc where
  K := K
  Δ := Δ
  δ := δ
  f := f
  d := d
  pos := hd
  X := X
  b := b
  Z := Z
  hz := hz
  hb := hb
  orders := ho
  mass := ⟨m, hm⟩
  moment _ hi ht _ hx hx' :=
    ⟨_, X.commonMoment_of_mass he hΔ hv hz hb ho _ hm hi ht hx hx'⟩

/-- A simple or empty intersection with the reduced discriminant gives
the required orders even if the decomposition map is not onto. -/
def factorOfSimple (d : ℕ) (hd : 0 < d) (hm : X.CommonMass b (X.character b) m)
    (he : InvariantFrame σ e) (hΔ : ¬ p ∣ Nat.card Δ)
    (hv : TransverseMomentStatement.{t,v',a,b,c,w} δ p)
    (hz : toralOrbit S Z = b.val) (hb : b.Integral)
    {k : Type*} [Field k] [Algebra k (SeparableClosure K)]
    (T : ToralGenerators k E.endoscopicDatum) (R : TameResultant k D.datum E.endoscopicDatum)
    {v : Fin (Module.finrank ℤ D.X) → SeparableClosure K}
    (hr : E.endoscopicChart.Represents (point T v) b)
    (hs : algebraicExtensionAddValuation K (SeparableClosure K)
      (aeval v (E.reducedDiscriminant T R)) ≤ 1) :
    L.LocalFactor.{u,t,v'} hw hg hc :=
  X.factorOfMass d hd hm he hΔ hv hz hb (E.auxiliaryOrders_of_bound hz hb (by
    rw [← E.reducedDiscriminant_order T R (hr Z hz)]
    exact (add_le_add hs hs).trans (by norm_num)))

end RootInduction.LocalData.DecomposedPlace
end Langlands.Endoscopy.Weighted
