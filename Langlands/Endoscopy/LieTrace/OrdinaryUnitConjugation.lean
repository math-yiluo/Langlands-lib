import Langlands.Endoscopy.LieTrace.OrdinaryUnitReduction
import Langlands.Ngo.OrdinarySourceProof

/-! # The two ordinary character conventions on Lie lattice tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

open scoped ComplexConjugate CategoryTheory.MonObj ValuativeRel
open AlgebraicGeometry CategoryTheory MeasureTheory Multiplicative Representation
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.LocalDuality

namespace Langlands.Endoscopy.Weighted.GeometricLie
open StableOrbit

/-- Compare the torus classes used by `lieOrbitWeight` and `classInvariant` after
identifying the Galois actions. The forward inclusions into the ambient groups
must agree. The two transporters may differ by rational left translation and
right translation by an element of the geometric stabilizer. -/
theorem class_of_compatible_transporters
    {Γ G H X Y T U : Type*} [Group Γ] [TopologicalSpace Γ] [Group G] [Group H]
    [MulDistribMulAction Γ G] [MulDistribMulAction Γ H]
    [MulAction Γ X] [MulAction Γ Y] [MulAction G X] [MulAction H Y]
    [SMulDistribClass Γ G X] [SMulDistribClass Γ H Y]
    {x : MulAction.fixedPoints Γ X} {y : MulAction.fixedPoints Γ Y}
    [Group T] [Group U] [MulDistribMulAction Γ T] [MulDistribMulAction Γ U]
    (e : T ≃* isotropy G x) (f : isotropy H y ≃* U)
    (he : ∀ (σ : Γ) a, e.symm (σ • a) = σ • e.symm a)
    (hf : ∀ (σ : Γ) a, f (σ • a) = σ • f a)
    (φ : G ≃* H) (hφ : ∀ (σ : Γ) a, φ (σ • a) = σ • φ a)
    (ψ : T ≃* U) (hψ : ∀ (σ : Γ) a, ψ (σ • a) = σ • ψ a)
    (hi : ∀ a, φ (e a).val = (f.symm (ψ a)).val)
    (hG : ∀ g : G, IsLocallyConstant (fun σ : Γ => σ • g))
    (hH : ∀ g : H, IsLocallyConstant (fun σ : Γ => σ • g))
    (b : Transporter G x) (c : Transporter H y)
    (r : H) (hr : ∀ σ : Γ, σ • r = r) (a : isotropy H y)
    (hc : c.val = r * φ b.val * a.val) :
    mapContinuousH1 ψ.toMonoidHom hψ
      (mapContinuousH1 e.symm.toMonoidHom he (invariant G x hG b)) =
    mapContinuousH1 f.toMonoidHom hf (invariant H y hH c) := by
  apply Subtype.ext
  refine Quotient.sound ⟨f a, fun σ => ?_⟩
  let z := (transporterCocycle G x b).val σ
  change f ((transporterCocycle H y c).val σ) =
    (f a)⁻¹ * ψ (e.symm z) * σ • f a
  have hz := hi (e.symm z)
  rw [MulEquiv.apply_symm_apply] at hz
  rw [← hf, ← map_inv, ← f.apply_symm_apply (ψ (e.symm z)), ← map_mul, ← map_mul]
  apply congrArg f
  apply Subtype.ext
  change c.val⁻¹ * (σ • c.val) = a.val⁻¹ * (f.symm (ψ (e.symm z))).val * (σ • a.val)
  rw [← hz]
  change c.val⁻¹ * (σ • c.val) = a.val⁻¹ * φ (b.val⁻¹ * (σ • b.val)) * (σ • a.val)
  rw [hc, smul_mul', smul_mul', hr, map_mul, map_inv, hφ]
  group

end Langlands.Endoscopy.Weighted.GeometricLie

namespace Langlands.Ngo.OrdinaryPair
open Nonstandard Nonstandard.ReductiveLieOrbit

attribute [local instance] baseField finite field valuation topology localField algebra
  fieldL algebraL galoisL closedL cameral_isAffine cameral_locallyOfFiniteType

private theorem restrict_lift {Γ M : Type*} [Group Γ] [AddCommGroup M]
    {ρ : Representation ℤ Γ M} (ξ : fixedDual ρ) (x : Multiplicative (TorsionCoinvariants ρ))
    (ν : M) (h : Coinvariants.mk ρ ν = x.toAdd.val) :
    torsionRestriction ρ ξ x = ξ.val (ofAdd ν) := by
  change onCoinvariants ρ ξ (ofAdd x.toAdd.val) = _
  rw [← h]
  rfl

section Character
universe u i y
variable {P : OrdinaryPair.{u,i,y}}
private local instance : IsSepClosure P.F P.s.L := ⟨P.s.closedL, inferInstance⟩

/-- Evaluate the source character on a positive cocharacter lift of its cup class,
in any chart transferred from an endoscopic frame. -/
theorem HasCharacter.value_of_lift {χ : TorusH1 P.F P.s.L P.J.group →* ℂˣ}
    (hχ : P.HasCharacter χ) (p : P.Lift)
    (L : P.J.LatticeChart (algebraBaseMap P.F P.s.L)
      (P.ambientFrame p).outer.s (P.ambientFrame p).toLift)
    {δ : TorusH1 P.F P.s.L P.J.group ≃* TorusClasses P.F P.s.L P.J.group}
    (hδ : IsTorusClassMap P.F P.s.L P.J.group δ) (t : TorusH1 P.F P.s.L P.J.group)
    (ν : P.D.Y) (ht : Coinvariants.mk (torusAction P.F P.s.L P.J.group) (L.cochar ν) =
      (δ t).toAdd.val) : χ t = P.d.κ (ofAdd ν) := by
  obtain ⟨_, _, ξ, χ₀, -, hv, hξ, hu, -, -⟩ := ordinarySource P
  have hcoord := (ordinaryParameter P).2.2.1 ξ ((hξ ξ).mpr rfl) p L ν
  have hv' := (hδ ξ t _).mp (restrict_lift ξ (δ t) (L.cochar ν) ht)
  exact (congrArg (fun ψ : TorusH1 P.F P.s.L P.J.group →* ℂˣ => ψ t) ((hu χ).mp hχ)).trans
    (((hv t _).mpr hv').trans hcoord)

/-- A common lift of the two positive class indices gives inverse coefficients.
Only the value on this torsion class needs to be unitary. -/
theorem HasCharacter.compare_chart {χ : TorusH1 P.F P.s.L P.J.group →* ℂˣ}
    (hχ : P.HasCharacter χ) (p : P.Lift)
    (L : P.J.LatticeChart (algebraBaseMap P.F P.s.L)
      (P.ambientFrame p).outer.s (P.ambientFrame p).toLift)
    {δ : TorusH1 P.F P.s.L P.J.group ≃* TorusClasses P.F P.s.L P.J.group}
    (hδ : IsTorusClassMap P.F P.s.L P.J.group δ) (t : TorusH1 P.F P.s.L P.J.group)
    {Γ : Type*} [Group Γ] [Finite Γ] [TopologicalSpace Γ]
    {ρG : Γ →* basedAutomorphisms P.D.datum P.D.base} (d : PointedDatum P.D ρG)
    (hκ : P.d.κ = d.κ)
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π (PointedDatum.ambientAction ρG) Set.univ}
    {e : V ≃ₗ[ℝ] RealCocharacters P.D} {U : LocalLieFamily C e}
    {b : RegularParameter π (PointedDatum.ambientAction ρG) Set.univ}
    {X : ToralPoint P.D (SeparableClosure F)} (A : U.OrdinaryChart b X)
    {w : (U.family.data b).C → ℂ} (hw : A.Evaluates w d.unitCharacter)
    (c : (U.family.data b).C) (ν : P.D.Y)
    (ht : Coinvariants.mk (torusAction P.F P.s.L P.J.group) (L.cochar ν) = (δ t).toAdd.val)
    (hc : Coinvariants.mk (torusAction F (SeparableClosure F) A.T) (A.cocharacters ν) =
      A.index c) : w c = (χ t : ℂ)⁻¹ ∧ conj (w c) = (χ t : ℂ) := by
  have hval := hχ.value_of_lift p L hδ t ν ht
  have hw' : w c = (χ t : ℂ)⁻¹ := by
    obtain ⟨κ, rfl, hk⟩ := hw
    rw [hval, hκ]
    exact (GeometricLie.classWeight_of_lift (F := F) (K := SeparableClosure F) (T := A.T)
      (M := C.M) (x := U.y b) (j := A.j) (hj := A.hj) (A := (U.orbit b).A) (d := A.d)
      κ⁻¹ c (A.cocharacters ν) hc).trans ((hk ν).trans (Units.val_inv_eq_inv_val _))
  let : Finite (TorusH1 P.F P.s.L P.J.group) :=
    (torusDuality P.F P.s.L P.J.group P.J.torus.isTorus).1.1
  have hn : ‖(χ t : ℂ)‖ = 1 := by
    obtain ⟨n, hn, he⟩ := (isOfFinOrder_of_finite t).exists_pow_eq_one
    apply Complex.norm_eq_one_of_pow_eq_one (n := n) _ hn.ne'
    simpa using congrArg (fun a => (χ a : ℂ)) he
  exact ⟨hw', by rw [hw', RCLike.inv_eq_conj hn, starRingEnd_self_apply]⟩

end Character
end Langlands.Ngo.OrdinaryPair

namespace Langlands.Endoscopy.Weighted
open ActionOrbital QuotientIntegration

/-- The unit test takes real values on the left quotient. -/
theorem conj_orbitalIntegral_unitTest {G X : Type*} [Group G] [MulAction G X] (x : X)
    [MeasurableSpace (LeftQuotient (MulAction.stabilizer G x))]
    (ν : Measure (LeftQuotient (MulAction.stabilizer G x))) (U : Set X) :
    conj (orbitalIntegral G x ν (unitTest U)) = orbitalIntegral G x ν (unitTest U) := by
  unfold orbitalIntegral
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with q
  induction q using Quotient.inductionOn with
  | _ g =>
    change conj (unitTest U (g⁻¹ • x)) = unitTest U (g⁻¹ • x)
    by_cases h : g⁻¹ • x ∈ U <;> simp [unitTest, h]

/-- Conjugation commutes with the discriminant-normalized sum for the unit. -/
theorem LieSumData.conj_unweightedValue {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (S : LieSumData F)
    (m : S.Measures) (w : S.C → ℂ) :
    conj (S.unweightedValue m w) = S.unweightedValue m (fun c => conj (w c)) := by
  unfold unweightedValue
  simp only [map_sum, map_mul, Complex.conj_ofReal, conj_orbitalIntegral_unitTest]

end Langlands.Endoscopy.Weighted

namespace Langlands.Ngo.OrdinaryPair

/-- Conjugate the ambient coefficients before matching the classes, then
recover the desired equality by reality of both families of unit integrals. -/
theorem MatchesSums.unweighted_of_conj {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {P : OrdinaryPair}
    {S : LieSumData F} {m : S.Measures} {w : S.C → ℂ} {T : LieSumData F} {l : T.Measures}
    (h : P.MatchesSums S m (fun c => conj (w c)) T l) (hP : P.Comparison) :
    S.unweightedValue m w = T.unweightedValue l (fun _ => 1) := by
  have he := congrArg (conj : ℂ → ℂ) (h.unweighted hP)
  simpa only [LieSumData.conj_unweightedValue, starRingEnd_self_apply, map_one] using he

end Langlands.Ngo.OrdinaryPair

namespace Langlands.Endoscopy.LieTrace
open Nonstandard Langlands.Ngo.PointedDatum
attribute [local instance] Langlands.Ngo.OrdinaryPair.field Langlands.Ngo.OrdinaryPair.valuation
  Langlands.Ngo.OrdinaryPair.topology Langlands.Ngo.OrdinaryPair.localField
attribute [local instance] LocalField.Laurent.valuativeRel

/-- Laurent realization with conjugation of the diagram coefficients at the
comparison with the source. The diagram itself keeps the inverse character. -/
def NgoConjugateUnweightedStatement : Prop :=
  ∀ {Γ : Type} [Group Γ] [Finite Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    {D : BasedDatum.{0,0,0}} {ρG : Γ →* basedAutomorphisms D.datum D.base}
    (d : Langlands.Ngo.PointedDatum D ρG)
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (π : UnramifiedQuotient F Γ) (n : ℕ),
    Module.finrank ℤ D.X ≤ n → WaldspurgerGood n (ringChar (LocalField.ResidueField F)) →
    Langlands.Ngo.GoodCharacteristic (LocalField.ResidueField F) D.base →
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (e : V ≃ₗ[ℝ] RealCocharacters D) (es : Unit → V ≃ₗ[ℝ] RealCocharacters d.H)
      (X : (StandardDiagram.unweighted (ambientAction ρG) Set.univ d.restriction).LocalData
        π e es d.unitCharacter), X.Good →
      ∃ Y : (StandardDiagram.unweighted (ambientAction ρG) Set.univ d.restriction).LocalData
          (ComparisonFields.laurent π).other e es d.unitCharacter,
        Y.Good ∧ ∀ c : IntegralRegularParameter (ComparisonFields.laurent π).other
            d.parameterAction d.rootSet,
          ∃ P : Langlands.Ngo.OrdinaryPair.{0,0,0},
            P.k = LocalField.ResidueField F ∧ P.F = LaurentSeries (LocalField.ResidueField F) ∧
            P.D = D ∧ HEq P.d.κ d.κ ∧ HEq P.s.model Y.C.B ∧ HEq P.t.model (Y.Ci ()).B ∧
            P.MatchesSums (Y.U.family.data (Y.image c.val))
              (Y.U.family.measures (Y.image c.val)) (fun i => conj (Y.character c.val i))
              ((Y.Ui ()).family.data (d.restriction.map c.val))
              ((Y.Ui ()).family.measures (d.restriction.map c.val))

/-- The conjugate realization and the ordinary fundamental lemma suffice for the
Laurent input of the original unweighted diagram. -/
theorem NgoConjugateUnweightedStatement.laurent (hN : NgoConjugateUnweightedStatement)
    (hO : Langlands.Ngo.OrdinaryStatement.{0,0,0})
    {Γ : Type} [Group Γ] [Finite Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    {D : BasedDatum.{0,0,0}} {ρG : Γ →* basedAutomorphisms D.datum D.base}
    (d : Langlands.Ngo.PointedDatum D ρG)
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (π : UnramifiedQuotient F Γ) (n : ℕ)
    (hr : Module.finrank ℤ D.X ≤ n) (hg : WaldspurgerGood n (ringChar (LocalField.ResidueField F)))
    (hgood : Langlands.Ngo.GoodCharacteristic (LocalField.ResidueField F) D.base)
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (e : V ≃ₗ[ℝ] RealCocharacters D) (es : Unit → V ≃ₗ[ℝ] RealCocharacters d.H)
    (X : (StandardDiagram.unweighted (ambientAction ρG) Set.univ d.restriction).LocalData
      π e es d.unitCharacter) (hX : X.Good) :
    StandardDiagram.UnweightedLaurentInput (ambientAction ρG) d.restriction π e es
      d.unitCharacter := by
  obtain ⟨Y, hY, hYc⟩ := hN d π n hr hg hgood e es X hX
  refine ⟨Y, hY, fun c => ?_⟩
  obtain ⟨B, -, -, -, -, -, -, hB⟩ := hYc c
  exact hB.unweighted_of_conj (hO B)

end Langlands.Endoscopy.LieTrace
