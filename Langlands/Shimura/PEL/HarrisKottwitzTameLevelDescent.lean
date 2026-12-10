import Langlands.AlgebraicGeometry.FiniteEtale.CoverPathLift
import Langlands.AbelianScheme.PolarizedFiniteLevel.EtaleLocality
import Langlands.AbelianScheme.Tate.ChartComparison
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalIsoFrames
import Langlands.Shimura.PEL.HarrisKottwitzPrimeToLevelPresheaf

/-! # Tame level descent from geometric lifts -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.Shimura.PEL
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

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
    {P : Prerequisites.{0}} {B S : Scheme.{0}} [IsLocallyNoetherian S] [IsLocallyNoetherian B]
    {s : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {u : B ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {W : TameLevel D p} {Y : HarrisKottwitzPrimeLocalTuple Dat P u}
    {q : S ⟶ B} {hq : q ≫ u = s}
    (ξ : (Y.pullbackOver q hq).AwayLevel hAway compatibility W)

local notation "R" => Global.PrimeToFiniteAdeles p
local notation "fib" a:max => fiberFunctor (HarrisGeometricPoint.hom a) (HarrisGeometricPoint.finiteFibers a)
local notation "orders" => (fun m : ℕ => Nat.Coprime m p)

namespace AwayLevel

/-- The orbit on the base Tate module obtained by comparison at a geometric point of the cover. -/
def pushedOrbit (a : HarrisGeometricPoint S) : TameOrbit W (Y.AwayTate (a.comp q)) :=
  TameOrbit.postcomp (Y.awayTateComparison q hq a) (ξ.orbit a)

private theorem pushedOrbit_represented (a : HarrisGeometricPoint S) :
    ∃ e : Y.AwayFrame hAway compatibility (a.comp q), ξ.pushedOrbit a = TameOrbit.mk W (fun x => e.1 x) := by
  let X := Y.pullbackOver q hq
  let := scalarExtensionAlgebraModule A A R
  let := Tate.primeToFiniteAdeleAlgebraModule X.abelian (Over.mk a.hom) hAway X.rationalAction
  let := Tate.primeToFiniteAdeleAlgebraModule Y.abelian (Over.mk (a.comp q).hom) hAway Y.rationalAction
  let := GroupScheme.Tate.primeToFiniteAdeleModule Y.abelian.toGrp (Over.mk (a.comp q).hom) hAway
  let := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((Over.mk (a.comp q).hom).left, ⊤) hAway
  let f := Y.awayTateComparison q hq a
  obtain ⟨e, he⟩ := ξ.represented a
  refine ⟨⟨e.1.trans (Y.awayTensorComparison q hq a hAway), ?_⟩, ?_⟩
  · obtain ⟨l, hl⟩ := e.2
    refine ⟨l, fun x y => ?_⟩
    exact (Y.awayWeil_pullback q hq a (e.1 x) (e.1 y)).symm.trans (hl x y)
  · rw [pushedOrbit, he, TameOrbit.postcomp_mk]
    rfl

omit [IsLocallyNoetherian B] in
private theorem pushedOrbit_transport {a b : HarrisGeometricPoint S} (γ : fib a ≅ fib b) :
    TameOrbit.postcomp (Y.awayPath (pathPushforward q (a.comp q).finiteFibers (b.comp q).finiteFibers γ))
      (ξ.pushedOrbit a) = ξ.pushedOrbit b := by
  let X := Y.pullbackOver q hq
  let c := Y.awayTateComparison q hq a
  let d := Y.awayTateComparison q hq b
  let δ := pathPushforward q (a.comp q).finiteFibers (b.comp q).finiteFibers γ
  have he : Y.awayPath δ ∘ c = d ∘ X.awayPath γ := by
    funext v
    exact (Tate.rationalBaseChange_transport q (a.comp q).finiteFibers (b.comp q).finiteFibers
      torsionFiniteEtale Y.abelian orders (awayIndex_isUnit u) (awayIndex_isUnit s) γ v).symm
  change TameOrbit.postcomp (Y.awayPath δ) (TameOrbit.postcomp c (ξ.orbit a)) =
    TameOrbit.postcomp d (ξ.orbit b)
  rw [TameOrbit.postcomp_comp, he, ← TameOrbit.postcomp_comp, ξ.transport]

variable [IsFinite q] [Etale q]

/-- The point on the source of a finite étale cover determined by a geometric lift. -/
def geometricLift (a : HarrisGeometricPoint B) (z : Fiber a.hom (cover q)) : HarrisGeometricPoint S :=
  ⟨a.Ω, z.left⟩

omit [IsLocallyNoetherian S] [IsLocallyNoetherian B] in
@[simp] theorem geometricLift_comp (a : HarrisGeometricPoint B) (z : Fiber a.hom (cover q)) :
    (geometricLift a z).comp q = a := by
  rcases a with ⟨Ω, a⟩
  exact congrArg (fun f => (⟨Ω, f⟩ : HarrisGeometricPoint B)) (Over.w z)

/-- Evaluate the level of the cover on the base Tate module via a chosen geometric lift. -/
def orbitAtLift (a : HarrisGeometricPoint B) (z : Fiber a.hom (cover q)) : TameOrbit W (Y.AwayTate a) :=
  geometricLift_comp a z ▸ ξ.pushedOrbit (geometricLift a z)

omit [IsLocallyNoetherian B] in
@[simp] theorem orbitAtLift_comp (a : HarrisGeometricPoint S) :
    ξ.orbitAtLift (a.comp q) (Over.homMk a.hom rfl) = ξ.pushedOrbit a := by
  rcases a with ⟨Ω, a⟩
  rfl

omit [IsLocallyNoetherian B] in
/-- Equality of test maps acts on the orbit at a lift by the canonical Tate comparison. -/
theorem orbitAtLift_eq_postcomp (a : HarrisGeometricPoint B) (v : Fiber a.hom (cover q)) :
    ξ.orbitAtLift a v = TameOrbit.postcomp (Tate.rationalTestEq Y.abelian orders (Over.w v))
      (ξ.pushedOrbit (geometricLift a v)) := by
  obtain ⟨f, hf, rfl⟩ : ∃ f : Spec (.of a.Ω) ⟶ S, ∃ hf : f ≫ q = a.hom,
      Over.homMk f hf = v := ⟨v.left, Over.w v, Over.OverMorphism.ext rfl⟩
  rcases a with ⟨Ω, a⟩
  change Spec (.of Ω) ⟶ S at f
  change f ≫ q = a at hf
  subst a
  let a' : HarrisGeometricPoint S := ⟨Ω, f⟩
  change ξ.orbitAtLift (a'.comp q) (Over.homMk a'.hom rfl) =
    TameOrbit.postcomp id (ξ.pushedOrbit a')
  rw [orbitAtLift_comp, TameOrbit.postcomp_id]

private theorem orbitAtLift_represented (a : HarrisGeometricPoint B) (z : Fiber a.hom (cover q)) :
    ∃ e : Y.AwayFrame hAway compatibility a, ξ.orbitAtLift a z = TameOrbit.mk W (fun x => e.1 x) := by
  obtain ⟨f, hf, rfl⟩ : ∃ f : Spec (.of a.Ω) ⟶ S, ∃ hf : f ≫ q = a.hom,
      Over.homMk f hf = z := ⟨z.left, Over.w z, Over.OverMorphism.ext rfl⟩
  rcases a with ⟨Ω, a⟩
  change Spec (.of Ω) ⟶ S at f
  change f ≫ q = a at hf
  subst a
  let a' : HarrisGeometricPoint S := ⟨Ω, f⟩
  have he := ξ.pushedOrbit_represented a'
  rw [← ξ.orbitAtLift_comp a'] at he
  exact he

omit [IsLocallyNoetherian B] in
private theorem orbitAtLift_transport {a b : HarrisGeometricPoint B} (γ : fib a ≅ fib b)
    (v : Fiber a.hom (cover q)) (w : Fiber b.hom (cover q))
    (hw : γ.hom.app (cover q) v = w) :
    TameOrbit.postcomp (Y.awayPath γ) (ξ.orbitAtLift a v) = ξ.orbitAtLift b w := by
  obtain ⟨f, hf, rfl⟩ : ∃ f : Spec (.of a.Ω) ⟶ S, ∃ hf : f ≫ q = a.hom,
      Over.homMk f hf = v := ⟨v.left, Over.w v, Over.OverMorphism.ext rfl⟩
  obtain ⟨g, hg, rfl⟩ : ∃ g : Spec (.of b.Ω) ⟶ S, ∃ hg : g ≫ q = b.hom,
      Over.homMk g hg = w := ⟨w.left, Over.w w, Over.OverMorphism.ext rfl⟩
  rcases a with ⟨Ω, a⟩
  rcases b with ⟨Ω', b⟩
  change Spec (.of Ω) ⟶ S at f
  change Spec (.of Ω') ⟶ S at g
  change f ≫ q = a at hf
  change g ≫ q = b at hg
  subst a b
  let a' : HarrisGeometricPoint S := ⟨Ω, f⟩
  let b' : HarrisGeometricPoint S := ⟨Ω', g⟩
  let v := Over.homMk (U := Over.mk (f ≫ q)) (V := (cover q).obj) f rfl
  let w := Over.homMk (U := Over.mk (g ≫ q)) (V := (cover q).obj) g rfl
  let γ' : fib a' ≅ fib b' := coverPathLift γ (cover q) v w hw a'.finiteFibers b'.finiteFibers
  have hγ : pathPushforward q (a'.comp q).finiteFibers (b'.comp q).finiteFibers γ' = γ :=
    coverPathLift_pushforward γ (cover q) v w hw a'.finiteFibers b'.finiteFibers
  change TameOrbit.postcomp (Y.awayPath γ) (ξ.orbitAtLift (a'.comp q) v) =
    ξ.orbitAtLift (b'.comp q) w
  rw [orbitAtLift_comp, orbitAtLift_comp, ← hγ]
  exact ξ.pushedOrbit_transport γ'

variable [Surjective q]

omit [IsLocallyNoetherian S] [IsLocallyNoetherian B] in
private theorem nonempty_fiber (a : HarrisGeometricPoint B) : Nonempty (Fiber a.hom (cover q)) := by
  obtain ⟨v, hv⟩ := exists_lift_of_etale_surjective q a.Ω a.hom
  exact ⟨Over.homMk v hv⟩

/-- A level on a finite étale surjective cover descends when its orbit on the base
Tate module is independent of the chosen geometric lift. -/
def descend (hξ : ∀ (a : HarrisGeometricPoint B) (v w : Fiber a.hom (cover q)),
    ξ.orbitAtLift a v = ξ.orbitAtLift a w) : Y.AwayLevel hAway compatibility W where
  orbit a := ξ.orbitAtLift a (Classical.choice (nonempty_fiber a))
  represented a := ξ.orbitAtLift_represented a (Classical.choice (nonempty_fiber a))
  transport {a b} γ := by
    let v := Classical.choice (nonempty_fiber (q := q) a)
    let w := γ.hom.app (cover q) v
    exact (ξ.orbitAtLift_transport γ v w rfl).trans (hξ b w (Classical.choice (nonempty_fiber b)))

/-- On the cover the descended level recovers the original level. -/
theorem pullback_descend (hξ : ∀ (a : HarrisGeometricPoint B) (v w : Fiber a.hom (cover q)),
    ξ.orbitAtLift a v = ξ.orbitAtLift a w) : (ξ.descend hξ).pullbackOver q hq = ξ := by
  apply AwayLevel.ext_orbit
  intro a
  let f := Y.awayTateComparison q hq a
  have he : (ξ.descend hξ).orbit (a.comp q) = ξ.pushedOrbit a :=
    (hξ (a.comp q) _ (Over.homMk a.hom rfl)).trans (ξ.orbitAtLift_comp a)
  change TameOrbit.postcomp f.symm ((ξ.descend hξ).orbit (a.comp q)) = ξ.orbit a
  have hf : (f.symm : _ → _) ∘ f = id := funext f.symm_apply_apply
  rw [he, pushedOrbit, TameOrbit.postcomp_comp, hf, TameOrbit.postcomp_id]

#print axioms pushedOrbit_represented
#print axioms pushedOrbit_transport
#print axioms geometricLift_comp
#print axioms orbitAtLift_comp
#print axioms orbitAtLift_eq_postcomp
#print axioms orbitAtLift_represented
#print axioms orbitAtLift_transport
#print axioms nonempty_fiber
#print axioms descend
#print axioms pullback_descend

end AwayLevel

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
