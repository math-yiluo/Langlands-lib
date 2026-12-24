import Langlands.Endoscopy.Weighted.InducedPlaceWeight

/-! # Normalized auxiliary models over a local decomposition group -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.LocalData
open Nonstandard CentralProjection RationalLie Classical
open scoped ValuativeRel
universe u t v v' w a b c
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 16000

variable {K : Type t} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {Γ : Type v} [Group Γ] [Finite Γ]
  {Δ : Type v'} [Group Δ] [Finite Δ]
  {D : BasedDatum.{a,b,c}} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}
  {A : InducedDiagram E} {p : ℕ} [Fact p.Prime]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]
  (L : E.LocalData A π e) (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ)
  (hc : E.HasChamber) (δ : UnramifiedQuotient K Δ) (f : Δ →* Γ)

/-- Models for a place with action through `f`. The retained system fixes
which rows occur, including the additional rows of the proper Levi identities. -/
structure DecomposedPlace where
  C : LocalLevi δ (σ.comp f) M
  U : LocalLieFamily C e
  normalized : U.Normalized
  induced : ∀ j, ((A j).along f).AtPlace δ e
  lower : ∀ N : L.C.invariantCut.Interval, N ≠ ⊤ → ∀ R,
    ∀ hr : (L.C.invariantCut.cuts E).Admits N R,
      ((L.lowerModel hw hg hc N R hr).datum.along f).AtPlace δ e

theorem decomposedPlace_nonempty [CharP K p] (hΔ : ¬ p ∣ Nat.card Δ) :
    Nonempty (L.DecomposedPlace hw hg hc δ f) := by
  have hd := L.C.leviDirections.along f
  obtain ⟨C, U, hn⟩ := (localModelInputs δ (σ.comp f) M e p).family hw hΔ hd.cut.levi hd
  refine ⟨⟨C, U, hn, fun j => ?_, fun N _ R hr => ?_⟩⟩
  · exact (((A j).along f).atPlace_nonempty δ e p hw hΔ
      ((E.directions A L.C.leviDirections hc j).along f)).some
  · let B := (L.lowerModel hw hg hc N R hr).datum
    exact ((B.along f).atPlace_nonempty δ e p hw hΔ
      ((B.directions L.C.invariantCut hc ((L.C.invariantCut.cuts E).inter hr)).along f)).some

namespace DecomposedPlace
variable {L hw hg hc δ f} (X : L.DecomposedPlace hw hg hc δ f)
  (b : RegularParameter δ (ρ.comp f) S) (χ : LeviClasses (X.U.y (E.localImage f b)) → ℂ)

/-- The ordinary coefficient condition in local charts over the restricted
parameter. The induced systems use coefficient one. -/
def IsCharacter : Prop :=
  ∀ Z : ToralPoint D (SeparableClosure K), toralOrbit S Z = b.val →
    Nonempty (X.U.OrdinaryChart (E.localImage f b) Z) ∧
    ∀ A : X.U.OrdinaryChart (E.localImage f b) Z, A.Evaluates χ E.inverseValue

theorem IsCharacter.unique {χ' : LeviClasses (X.U.y (E.localImage f b)) → ℂ}
    (h : X.IsCharacter b χ) (h' : X.IsCharacter b χ') : χ = χ' := by
  obtain ⟨Z, hz⟩ := toralOrbit_surjective S b.val
  obtain ⟨⟨A⟩, ha⟩ := h Z hz
  exact (ha A).unique ((h' Z hz).2 A)

/-- Equality of the unweighted local integrals with a nonzero scalar. -/
structure CommonMass (m : ℂ) : Prop where
  nonzero : m ≠ 0
  original : (X.U.localBlock (E.localImage f b) χ).mass = m
  induced : ∀ j, ((X.induced j).U.localBlock (((A j).restrict.along f).map b) (fun _ => 1)).mass = m
  lower : ∀ N hn R hr,
    let B := (L.lowerModel hw hg hc N R hr).datum
    ((X.lower N hn R hr).U.localBlock ((B.restrict.along f).map b) (fun _ => 1)).mass = m

/-- The first moment test uses the length in each local system separately. -/
structure CommonMoment (i : D.I) (r : ℂ) : Prop where
  original : X.U.rootMoment X.normalized.integral.pinning (E.localImage f b) χ i = r
  induced : ∀ j k, ((A j).index k).val = i →
    (X.induced j).U.rootMoment (X.induced j).normalized.integral.pinning
      (((A j).restrict.along f).map b) (fun _ => 1) k = r
  lower : ∀ N hn R hr,
    let B := (L.lowerModel hw hg hc N R hr).datum
    let Y := X.lower N hn R hr
    ∀ k, (B.index k).val = i → Y.U.rootMoment Y.normalized.integral.pinning
      ((B.restrict.along f).map b) (fun _ => 1) k = r

/-- The auxiliary factor uses the degree-scaled projected local integrals
on every row. The equalities identify the whole underlying measured blocks. -/
structure Represents (d : ℕ) {he : InvariantFrame σ e} (Y : L.Auxiliary.{u,t,t} hw hg hc he) : Prop where
  original : Y.remove.block = X.U.globalBlock L.C.invariantCut f d (E.localImage f b) χ
  induced : ∀ j, (Y.induced j).block = (X.induced j).U.globalBlock (L.Ci j).invariantCut
    f d (((A j).restrict.along f).map b) (fun _ => 1)
  lower : ∀ N hn R hr,
    let B := L.lowerModel hw hg hc N R hr
    (Y.lower N hn R hr).block = (X.lower N hn R hr).U.globalBlock B.C.invariantCut
      f d ((B.datum.restrict.along f).map b) (fun _ => 1)

variable (d : ℕ) (he : InvariantFrame σ e) {Z : ToralPoint D (SeparableClosure K)}
  (hz : toralOrbit S Z = b.val) {m r : ℂ}

include hz in
theorem comparison_of_leviUnit (hu : ToralPoint.UnitOutside K Z M) (hm : X.CommonMass b χ m) :
    ∃ Y : L.Auxiliary.{u,t,t} hw hg hc he, X.Represents b χ d Y ∧ Nonempty Y.Comparison := by
  obtain ⟨W, hw', hW⟩ := X.U.globalBlock_of_unit L.C.invariantCut f d X.normalized.integral.pinning
    L.C.leviDirections he _ χ (E.localProjects f b Z hz) hu
  rw [hm.original] at hW
  choose I hI hI' using fun j => (A j).globalBlock_of_leviUnit f d (X.induced j).U
    (X.induced j).normalized.integral.pinning (E.directions A L.C.leviDirections hc j)
    he E b (fun _ => 1) hz (E.row_inter j) hu (hm.induced j)
  choose J hJ hJ' using fun N hn R hr =>
    (L.lowerModel hw hg hc N R hr).datum.globalBlock_of_leviUnit f d (X.lower N hn R hr).U
      (X.lower N hn R hr).normalized.integral.pinning
      ((L.lowerModel hw hg hc N R hr).datum.directions L.C.invariantCut hc
        ((L.C.invariantCut.cuts E).inter hr))
      he E b (fun _ => 1) hz ((L.C.invariantCut.cuts E).inter hr) hu (hm.lower N hn R hr)
  let Y : L.Auxiliary.{u,t,t} hw hg hc he := ⟨W, I, J⟩
  exact ⟨Y, ⟨hw', hI, hJ⟩, ⟨Y.comparisonOfConstant m hm.nonzero hW hI' hJ'⟩⟩

include hz in
theorem comparison_of_transverse {i : D.I} (ht : ToralPoint.Transverse K Z S i) (hi : i ∉ M)
    (hm : X.CommonMass b χ m) (hv : X.CommonMoment b χ i r) :
    ∃ Y : L.Auxiliary.{u,t,t} hw hg hc he, X.Represents b χ d Y ∧ Nonempty Y.Comparison := by
  obtain ⟨W, hw', hW⟩ := X.U.globalBlock_of_transverse L.C.invariantCut f d
    X.normalized.integral.pinning L.C.leviDirections he _ χ (E.localProjects f b Z hz)
    (ht.mono E.subset hi)
  change W.Segment _ _ ((d : ℂ) * X.U.rootMoment X.normalized.integral.pinning
    (E.localImage f b) χ i * ‖L.C.invariantCut.corootPoint e i‖) at hW
  rw [hm.original, hv.original] at hW
  choose I hI hI' using fun j => (A j).globalBlock_of_transverse f d (X.induced j).U
    (X.induced j).normalized.integral.pinning (E.directions A L.C.leviDirections hc j)
    he E L.C.invariantCut b (fun _ => 1) hz ht (hm.induced j) (hv.induced j)
  choose J hJ hJ' using fun N hn R hr =>
    (L.lowerModel hw hg hc N R hr).datum.globalBlock_of_transverse f d (X.lower N hn R hr).U
      (X.lower N hn R hr).normalized.integral.pinning
      ((L.lowerModel hw hg hc N R hr).datum.directions L.C.invariantCut hc
        ((L.C.invariantCut.cuts E).inter hr))
      he E L.C.invariantCut b (fun _ => 1) hz ht (hm.lower N hn R hr) (hv.lower N hn R hr)
  let Y : L.Auxiliary.{u,t,t} hw hg hc he := ⟨W, I, J⟩
  exact ⟨Y, ⟨hw', hI, hJ⟩, ⟨Y.comparisonOfSegment
    (i := i) (m := m) (z := (d : ℂ) * r * ‖L.C.invariantCut.corootPoint e i‖)
    ⟨hi, hm.nonzero, hW, hI', hJ'⟩⟩⟩

include hz in
/-- Order zero on the complement or a transverse product gives a comparison
of the specified blocks once the scalar tests are supplied. -/
theorem comparison_of_orders [CharP K p] (hb : b.Integral)
    (ho : LocalField.algebraicExtensionAddValuation K (SeparableClosure K) (Z.productOn Mᶜ) = 0 ∨
      ToralPoint.TransverseOrders K Z M)
    (hm : X.CommonMass b χ m)
    (hv : ∀ i ∉ M, ToralPoint.Transverse K Z S i → ∀ x : K,
      algebraMap K (SeparableClosure K) x = Z (D.datum.root i) → FML.ord K x = 1 →
      ∃ r, X.CommonMoment b χ i r) :
    ∃ Y : L.Auxiliary.{u,t,t} hw hg hc he, X.Represents b χ d Y ∧ Nonempty Y.Comparison := by
  have hint := (b.integral_iff hz).mp hb
  rcases ho with hu | ht
  · exact X.comparison_of_leviUnit b χ d he hz ((ToralPoint.unitOutside_iff hint).mpr hu) hm
  have hz' := E.localProjects f b Z hz
  have hu := RegularParameter.unramified_of_unit_roots p hw
    (fun i hi j hj => (E.levi_reflects i hi j).mpr hj) hz'
    (((E.localImage f b).integral_iff hz').mpr hint) (ToralPoint.unit_of_productOn hint ht.levi)
  obtain ⟨i, hi, h⟩ := ht.exists_transverse hint hu E.subset
  obtain ⟨x, hx, hval⟩ := RegularParameter.transverse_value hz' X.C.invariantCut (h.mono E.subset hi)
  obtain ⟨z, hmoment⟩ := hv i hi h x hx hval
  exact X.comparison_of_transverse b χ d he hz h hi hm hmoment

end DecomposedPlace
end Langlands.Endoscopy.Weighted.RootInduction.LocalData
