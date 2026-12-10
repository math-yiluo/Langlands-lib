import Langlands.Shimura.PEL.HarrisKottwitzTameActionDescent
import Langlands.Shimura.PEL.HarrisKottwitzTameDeterminantDescent
import Langlands.Shimura.PEL.HarrisKottwitzTamePolarizedDescent

/-! # Descent of the prime-local PEL tuple -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.GroupScheme.Descent Langlands.Shimura.PEL
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

private theorem rosatiCompatible_of_intertwines {S : Scheme.{0}} {p : ℕ} [Fact p.Prime]
    (P : Prerequisites.{0}) {O : Type} [Ring O] (star : O → O) {X Y : AbelianScheme S}
    (W : DualWitness X) (V : DualWitness Y) (k : HomP p X Y)
    (α : O →+* EndP p X) (β : O →+* EndP p Y)
    (hk : ∀ b : O, compP p X X Y (α b).asHom k = compP p X Y Y k (β b).asHom)
    (lam : HomP p Y (V.dual P)) (h : V.RosatiCompatible P p star lam β) (r : PrimeLocalIntegers p) :
    W.RosatiCompatible P p star (r • W.pullbackP P p V k lam) α := by
  intro b
  let loc (A : AbelianScheme S) : PrimeToPCategory p S := CoefficientExtension.of A
  let v : loc (V.dual P) ⟶ loc (W.dual P) := W.dualP P p V k
  let x : loc X ⟶ loc X := (α (star b)).asHom
  let y : loc Y ⟶ loc Y := (β (star b)).asHom
  let x' : loc (W.dual P) ⟶ loc (W.dual P) := W.dualP P p W (α b).asHom
  let y' : loc (V.dual P) ⟶ loc (V.dual P) := V.dualP P p V (β b).asHom
  let u : loc X ⟶ loc Y := k
  let l : loc Y ⟶ loc (V.dual P) := lam
  have h₁ : x ≫ u = u ≫ y := hk (star b)
  have h₂ : v ≫ x' = y' ≫ v := by
    have he := congrArg (W.dualP P p V) (hk b)
    rw [DualWitness.dualP_compP P p W W V, DualWitness.dualP_compP P p W V V] at he
    exact he
  have h₃ : y ≫ l = l ≫ y' := h b
  have hu : compP p _ _ _ x (W.pullbackP P p V k lam) =
      compP p _ _ _ (W.pullbackP P p V k lam) x' := by
    change x ≫ ((u ≫ l) ≫ v) = ((u ≫ l) ≫ v) ≫ x'
    calc
      _ = ((x ≫ u) ≫ l) ≫ v := by simp only [Category.assoc]
      _ = u ≫ (y ≫ l) ≫ v := by rw [h₁]; simp only [Category.assoc]
      _ = (u ≫ l) ≫ (y' ≫ v) := by rw [h₃]; simp only [Category.assoc]
      _ = _ := by rw [← h₂]; simp only [Category.assoc]
  simpa only [map_smul, LinearMap.smul_apply] using congrArg (r • ·) hu

private theorem rosatiCompatible_of_etale_baseChange {S B : Scheme.{0}} {p : ℕ} [Fact p.Prime]
    (P : Prerequisites.{0}) (q : S ⟶ B) [Etale q] [Surjective q] {O : Type} [Ring O]
    (star : O → O) {X : AbelianScheme B} (V : DualWitness X) (lam : HomP p X (V.dual P))
    (α : O →+* EndP p X)
    (h : (V.pullback P q).RosatiCompatible P p star (V.pullbackPMap P p q (V.pullback P q) lam)
      ((baseChangeEndP p q X).toRingHom.comp α)) : V.RosatiCompatible P p star lam α := by
  intro b
  let W := V.pullback P q
  let X' := (baseChange q).obj X
  let D' := (baseChange q).obj (V.dual P)
  let Jhom : HomP p D' (W.dual P) := homToHomP p (V.baseChangeIso P q W).hom
  let J := (CoefficientExtension.inclusion (PrimeLocalIntegers p)).mapIso (V.baseChangeIso P q W)
  refine eq_of_baseChangeHomP_eq q ((cancel_mono J.hom).mp ?_)
  have hb : compP p _ _ _ (baseChangeHomP p q (α (star b)).asHom) (V.pullbackPMap P p q W lam) =
    compP p _ _ _ (V.pullbackPMap P p q W lam)
      (W.dualP P p W (baseChangeHomP p q (α b).asHom)) := h b
  change compP p X' D' (W.dual P)
      (baseChangeHomP p q (compP p X X (V.dual P) (α (star b)).asHom lam)) Jhom =
    compP p X' D' (W.dual P)
      (baseChangeHomP p q (compP p X (V.dual P) (V.dual P) lam (V.dualP P p V (α b).asHom))) Jhom
  dsimp only [X', D', Jhom]
  rw [baseChangeHomP_compP, baseChangeHomP_compP, compP_assoc, compP_assoc,
    V.dualP_baseChange P p V q W W (α b).asHom,
    ← compP_assoc p (baseChangeHomP p q lam)]
  exact hb

namespace TameInvariantModel

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}} {B S : Scheme.{0}} [IsLocallyNoetherian S]
    {s : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {u : B ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {W : TameLevel D p}
    {x : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility W}
    {q : S ⟶ B} (hq : q ≫ u = s)
    (M : TameInvariantModel x) (hcov : x.ConnectedOverlapCompatible hq)
    (hW : TameLevelSufficientlySmall D p W)

private theorem comparisonIso_polarization (pol : M.RayPolarization) {A₀ : AbelianScheme B}
    (V : DualWitness A₀) (lam : A₀ ⟶ V.dual P) (e : (baseChange q).obj A₀ ≅ M.abelian)
    (he : DualWitness.transportMap P e (V.pullback P q) pol.dualWitness pol.hom =
      V.pullbackMap P q (V.pullback P q) lam) :
    V.pullbackPMap P p q (V.pullback P q) (homToHomP p lam) =
      (pol.scalar : PrimeLocalIntegers p) • (V.pullback P q).pullbackP P p x.tuple.dualWitness
        (M.comparisonIso e).hom x.tuple.polarization := by
  let V' := V.pullback P q
  calc
    _ = homToHomP p (V.pullbackMap P q V' lam) := by
      simp only [homToHomP_apply, DualWitness.pullbackPMap_tmul]
      rfl
    _ = homToHomP p (DualWitness.transportMap P e V' pol.dualWitness pol.hom) :=
      (congrArg (homToHomP p) he).symm
    _ = V'.pullbackP P p pol.dualWitness (homToHomP p e.hom) (homToHomP p pol.hom) := by
      simp only [DualWitness.transportMap, DualWitness.pullbackP, DualWitness.dualP_homToHomP,
        compP_homToHomP, Category.assoc]
    _ = _ := by
      rw [pol.hom_localizes, DualWitness.pullbackP_smul, ← DualWitness.pullbackP_compP]
      rfl

variable [ConnectedSpace S] [IsLocallyNoetherian B] [Etale q] [Surjective q]

include hW in
/-- The descended polarized abelian scheme and order action form a prime-local PEL tuple.
The comparison with the given tuple on the cover identifies the connected overlap
isomorphisms with the canonical comparisons of the pullback. -/
theorem exists_tupleDescent (pol : M.RayPolarization) :
    ∃ (Y : HarrisKottwitzPrimeLocalTuple Dat P u) (k : PrimeToPIso (Y.pullbackOver q hq) x.tuple),
      ∀ (T : Scheme.{0}) [IsLocallyNoetherian T] [ConnectedSpace T]
        (a b : T ⟶ S) (hab : a ≫ q = b ≫ q),
        compP p _ _ _ (baseChangeHomP p a k.iso.hom) (overlapHom hq hcov a b hab) =
        compP p _ _ _ (homToHomP p (baseChangeSquareIso q q a b hab Y.abelian).hom)
          (baseChangeHomP p b k.iso.hom) := by
  obtain ⟨A₀, V, lam, e, hdim, hlam, hp, he, hpol⟩ := M.exists_polarizedDescent hq hcov hW pol
  obtain ⟨α, ha⟩ := M.exists_descendedOrderAction hq hcov hW e he
  let W' := V.pullback P q
  let α' := (baseChangeEndP p q A₀).comp α
  let k := M.comparisonIso e
  have hk (b : Dat.order) : compP p _ _ _ (α' b).asHom k.hom =
      compP p _ _ _ k.hom (x.tuple.action b).asHom := by
    rw [show α' = M.coverOrderAction e from ha]
    exact M.coverOrderAction_intertwines e b
  have hpolCover := M.comparisonIso_polarization pol V lam e hpol
  have hdet : Dat.DeterminantCondition u A₀ α := by
    apply Dat.determinantCondition_of_etale_baseChange q
    rw [hq]
    exact Dat.determinantCondition_of_intertwines k hk x.tuple.determinant
  have hros : V.RosatiCompatible P p Dat.orderInvolution (homToHomP p lam) α.toRingHom := by
    apply rosatiCompatible_of_etale_baseChange P q
    change W'.RosatiCompatible P p Dat.orderInvolution
      (V.pullbackPMap P p q W' (homToHomP p lam)) α'.toRingHom
    rw [hpolCover]
    exact rosatiCompatible_of_intertwines P Dat.orderInvolution W' x.tuple.dualWitness k.hom
      α'.toRingHom x.tuple.action.toRingHom hk x.tuple.polarization x.tuple.rosati pol.scalar.val
  let Y : HarrisKottwitzPrimeLocalTuple Dat P u :=
    { abelian := A₀
      projective := V.isLocallyHProjective P lam hlam
      dimension := hdim
      dualWitness := V
      polarization := homToHomP p lam
      isPolarization := hp
      action := α
      rosati := hros
      determinant := hdet }
  let i : PrimeToPIso (Y.pullbackOver q hq) x.tuple :=
    { iso := k
      intertwines := hk
      scalar := pol.scalar⁻¹
      polarization_eq := by
        change _ = (↑pol.scalar⁻¹ : PrimeLocalIntegers p) •
          V.pullbackPMap P p q W' (homToHomP p lam)
        rw [hpolCover, smul_smul, Units.inv_mul, one_smul] }
  exact ⟨Y, i, fun T _ _ a b hab => M.comparisonIso_onTest hq hcov hW e he a b hab⟩

end TameInvariantModel

#print axioms rosatiCompatible_of_intertwines
#print axioms rosatiCompatible_of_etale_baseChange
#print axioms TameInvariantModel.comparisonIso_polarization
#print axioms TameInvariantModel.exists_tupleDescent

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
