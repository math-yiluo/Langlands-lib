import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalActionLocus
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalNormalizedDegree
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalRealizedAction

/-! # The tuple on a normalized Harris lattice realization -/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.AwayFrame.LatticeRealization

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Shimura.PEL Langlands.Scheme.Modules
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    [Dat.ReferenceLattice]
    {P : Prerequisites.{0}} {S : Scheme.{0}} [QuasiSeparatedSpace S]
    {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {X : HarrisKottwitzPrimeLocalTuple Dat P s}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {a : HarrisGeometricPoint S} {η : X.AwayFrame hAway compatibility a}
    {M : η.LatticeRealization} (N : M.NormalizedPolarization)

private theorem transportedAction_determinant (M : η.LatticeRealization) :
    Dat.DeterminantCondition s M.abelian M.transportedAction := by
  intro U I _ e V
  let F := SheafOfModules.overFunctor S.ringCatSheaf U
  let G := primeToPLieFunctor p (HarrisKottwitzPrimeLocalDatum.baseScalars s)
  let c := F.mapIso (G.mapIso M.iso)
  let a₀ := HarrisKottwitzPrimeLocalDatum.baseScalars s
  have hpoly :
      liePSectionDeterminant p a₀ M.abelian M.transportedAction.toRingHom e Dat.basis V =
        liePSectionDeterminant p a₀ X.abelian X.action.toRingHom (e ≪≫ c) Dat.basis V := by
    apply localSectionDeterminant_iso_any_chart e c (e ≪≫ c)
    intro i
    let b := Dat.basis i
    change F.map (G.map (M.transportedAction b).asHom) ≫ F.map (G.map M.iso.hom) =
      F.map (G.map M.iso.hom) ≫ F.map (G.map (X.action b).asHom)
    rw [← F.map_comp, ← F.map_comp, ← G.map_comp, ← G.map_comp]
    exact congrArg (fun f : HomP p M.abelian X.abelian => F.map (lieMapP p a₀ f))
      (M.transportedAction_intertwines b)
  exact hpoly.trans (X.determinant U I (e ≪≫ c) V)

private theorem NormalizedPolarization.rosati :
    M.dualWitness.RosatiCompatible P p Dat.orderInvolution (homToHomP p N.hom)
      M.transportedAction.toRingHom := by
  intro b
  let W := M.dualWitness
  let W' := X.dualWitness
  let loc (B : AbelianScheme S) : PrimeToPCategory p S := CoefficientExtension.of B
  let u := M.iso.hom
  let v : loc (W'.dual P) ⟶ loc (W.dual P) := W.dualP P p W' u
  let x := (M.transportedAction (Dat.orderInvolution b)).asHom
  let y := (X.action (Dat.orderInvolution b)).asHom
  let x' : loc (W.dual P) ⟶ loc (W.dual P) :=
    W.dualP P p W (M.transportedAction b).asHom
  let y' : loc (W'.dual P) ⟶ loc (W'.dual P) :=
    W'.dualP P p W' (X.action b).asHom
  let lam : loc X.abelian ⟶ loc (W'.dual P) := X.polarization
  have h₁ : x ≫ u = u ≫ y := M.transportedAction_intertwines _
  have h₂ : v ≫ x' = y' ≫ v := by
    have he := congrArg (W.dualP P p W') (M.transportedAction_intertwines b)
    rw [DualWitness.dualP_compP P p W W W', DualWitness.dualP_compP P p W W' W'] at he
    exact he
  have h₃ : y ≫ lam = lam ≫ y' := X.rosati b
  have hu :
      compP p _ _ _ x M.transportedPolarization =
        compP p _ _ _ M.transportedPolarization x' := by
    change x ≫ ((u ≫ lam) ≫ v) = ((u ≫ lam) ≫ v) ≫ x'
    calc
      _ = ((x ≫ u) ≫ lam) ≫ v := by simp only [Category.assoc]
      _ = u ≫ (y ≫ lam) ≫ v := by rw [h₁]; simp only [Category.assoc]
      _ = (u ≫ lam) ≫ (y' ≫ v) := by rw [h₃]; simp only [Category.assoc]
      _ = _ := by rw [← h₂]; simp only [Category.assoc]
  change compP p _ _ _ x (homToHomP p N.hom) = compP p _ _ _ (homToHomP p N.hom) x'
  rw [N.hom_localizes]
  simpa only [map_smul, LinearMap.smul_apply] using
    congrArg (N.localScalar.val • ·) hu

/-- The polarization and actual integer-order action of a normalized realization
satisfy the Rosati and determinant conditions. -/
theorem NormalizedPolarization.compatibleIntegerOrderAction
    [IsLocallyNoetherian S] [ConnectedSpace S] :
    Dat.CompatibleIntegerOrderAction s P M.dualWitness N.hom M.integerOrderAction := by
  unfold HarrisKottwitzPrimeLocalDatum.CompatibleIntegerOrderAction
  rw [M.localizedIntegerOrderAction_eq_transportedAction]
  exact ⟨N.rosati, M.transportedAction_determinant⟩

variable [IsLocallyNoetherian S] [ConnectedSpace S]

/-- The normalized tuple carries an actual prime-to-`p` polarization and the
localization of the actual integer-order action. -/
def NormalizedPolarization.tuple : HarrisKottwitzPrimeLocalTuple Dat P s where
  abelian := M.abelian
  projective := M.dualWitness.isLocallyHProjective P N.hom N.isPolarization
  dimension := M.prescribedRelativeDimension
  dualWitness := M.dualWitness
  polarization := homToHomP p N.hom
  isPolarization := M.dualWitness.isPrimeToPPolarization_homToHomP P p N.isPolarization
    N.isPrimeToP (by
      rw [N.hom_localizes]
      exact M.isPrimeToPPolarization_transported.1.unit_smul N.localScalar)
  action := Dat.localizedIntegerOrderAction M.abelian M.integerOrderAction
  rosati := N.compatibleIntegerOrderAction.1
  determinant := N.compatibleIntegerOrderAction.2

/-- The realizing isomorphism identifies the normalized and original tuples in
the prime-to-`p` category. -/
def NormalizedPolarization.tupleIso : PrimeToPIso N.tuple X where
  iso := M.iso
  intertwines b := by
    change compP p _ _ _ ((Dat.localizedIntegerOrderAction M.abelian M.integerOrderAction) b).asHom
      M.iso.hom = compP p _ _ _ M.iso.hom (X.action b).asHom
    rw [M.localizedIntegerOrderAction_eq_transportedAction]
    exact M.transportedAction_intertwines b
  scalar := N.localScalar⁻¹
  polarization_eq := by
    change M.transportedPolarization = (N.localScalar⁻¹ : (PrimeLocalIntegers p)ˣ).val • homToHomP p N.hom
    rw [N.hom_localizes, smul_smul, Units.inv_mul, one_smul]

#print axioms transportedAction_determinant
#print axioms NormalizedPolarization.rosati
#print axioms NormalizedPolarization.compatibleIntegerOrderAction
#print axioms NormalizedPolarization.tuple
#print axioms NormalizedPolarization.tupleIso

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.AwayFrame.LatticeRealization
