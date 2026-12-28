import Langlands.Endoscopy.Weighted.DiagramAmbientPairs

/-! # Ambient endoscopic root formula independent of the diagram -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GaloisPointComparison Nonstandard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

attribute [local instance] twistedLeviTopology

universe v w z

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {iM : D.G ⟶ G} {T : TwistedLeviModel A U iM}
  {H : Type z} [Group H] [TopologicalSpace H] {r : rationalPoints G →* H} {j : Y → H}
  {Q : DiagramUnramified O ε} {P : CentralizerPoint T r j}

local notation "Ω" => SeparableClosure F
local notation "β" => algebraBaseMap F (SeparableClosure F)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

namespace DiagramOriginalPinning
open DiagramOriginalDirection
open scoped Classical
attribute [local instance] affineEndo finiteEndo finiteAmbient

variable (E : DiagramOriginalPinning T)
local notation "U₀" => CategoryTheory.Functor.obj (𝕋) D.U

/-- Equality with a double after restriction to the invariant cocharacters. -/
def Twice (a b : E.datum.I) : Prop :=
  ∀ x, diagramTwist (D := E.datum) E.θ x = x →
    E.datum.datum.root' a x = 2 * E.datum.datum.root' b x

/-- A norm on the reference quotient, specified by its pullback. -/
def NormCharacter (a : E.datum.I) (χ : characterLattice (U₀)) : Prop :=
  ∀ x, latticePairing _ χ (diagramPush D.ξ (E.coord x)) =
    diagramRootSum (D := E.datum) E.θ (Function.minimalPeriod E.θ.indexEquiv a) a x

structure ReferenceOrbit where
  a : E.datum.I
  indivisible : ¬ ∃ b, E.Twice a b
  χ : characterLattice (U₀)
  norm : E.NormCharacter a χ

variable {E} (o : E.ReferenceOrbit) (s : E.datum.Y →+ Additive ℂˣ)

def ReferenceOrbit.dual : ℂˣ :=
  (s (diagramNorm (D := E.datum) E.θ (Function.minimalPeriod E.θ.indexEquiv o.a)
    (E.datum.datum.coroot o.a))).toMul

/-- The possible endoscopic roots on one indivisible direction. -/
def ReferenceOrbit.Occurs (χ : characterLattice (U₀)) : Prop :=
  let mult := ∃ b, E.Twice b o.a
  (χ = o.χ ∧ ((¬mult ∧ o.dual s = 1) ∨ (mult ∧ o.dual s = -1))) ∨
    (mult ∧ o.dual s = 1 ∧ χ = 2 • o.χ)

def ReferenceOrbit.coroot : cocharacterLattice (U₀) :=
  (if o.dual s = 1 then 1 else 2 : ℕ) • diagramPush D.ξ (E.coord (E.datum.datum.coroot o.a))

variable (E) in
/-- The ambient endoscopic root and coroot formula, using the two reference tori only. -/
def ReferenceEndoscopy (s : E.datum.Y →+ Additive ℂˣ) : Prop :=
  {p | ∃ o : E.ReferenceOrbit, o.Occurs s p.1 ∧ p.2 = o.coroot s} = referencePairs D

variable (V : DiagramOriginalDirection Q P) (E)
private abbrev initBase (Q : DiagramUnramified O ε) := (firstPin Q).base
local notation "C₀" => E.refCoords Q (initBase Q)
local notation "X₀" => V.initialLattice E
local notation "M₀" => DiagramPinned.datum (sourcePinned Q (initBase Q))
local notation "B₀" => CategoryTheory.Functor.obj (𝕋) Q.pair.B

theorem twice_iff (a b : E.datum.I) : E.Twice a b ↔
    ∀ y, diagramRestriction (X₀).toral a y = 2 * diagramRestriction (X₀).toral b y := by
  constructor
  · exact fun h y => h ((X₀).g y) (((X₀).fixed _).mp ⟨y, rfl⟩)
  · intro h x hx
    obtain ⟨y, rfl⟩ := ((X₀).fixed x).mpr hx
    exact h y

theorem projection_eq (x : E.datum.Y) :
    cocharacterLattice.congr Q.pair.d ((C₀).projection x) = diagramPush D.ξ (E.coord x) :=
  (C₀).target.apply_symm_apply _

theorem norm_iff (a : E.datum.I) (χ : characterLattice (B₀)) :
    E.NormCharacter a (characterLattice.congr Q.pair.d χ) ↔
      IsDiagramNorm (X₀).toralMaps a χ := by
  apply forall_congr'
  intro x
  rw [← E.projection_eq (Q := Q), latticePairing_congr]
  change _ ↔ (firstPin Q).rootDatum.toLinearMap χ ((C₀).projection x) = _
  rw [(firstPin Q).isRootDatum.1]
  rfl

def referenceOrbit (u : DiagramRootOrbit (X₀).toral) : E.ReferenceOrbit where
  a := u.α
  indivisible h := u.indivisible (by
    obtain ⟨b, hb⟩ := h
    exact ⟨b, (twice_iff E V _ _).mp hb⟩)
  χ := characterLattice.congr Q.pair.d u.χ
  norm := (norm_iff E V _ _).mpr u.norm

theorem referenceOrbit_surjective : Function.Surjective (referenceOrbit E V) := by
  rintro ⟨a, ha, χ, hχ⟩
  obtain ⟨ψ, rfl⟩ := (characterLattice.congr Q.pair.d).surjective χ
  refine ⟨⟨a, ?_, ψ, (norm_iff E V a ψ).mp hχ, fun _ => (X₀).toral.double_period (X₀).based⟩, rfl⟩
  rintro ⟨b, hb⟩
  exact ha ⟨b, (twice_iff E V a b).mpr hb⟩

private theorem transport_smul {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (n : ℕ) (x : A) : e (n • x) = n • e x :=
  map_nsmul e n x

theorem occurs_iff (u : DiagramRootOrbit (X₀).toral) (χ : characterLattice (B₀)) :
    (referenceOrbit E V u).Occurs s (characterLattice.congr Q.pair.d χ) ↔
      u.First (0 : (M₀).X →+ Additive ℂˣ) s χ := by
  have hm : (∃ b, E.Twice b (referenceOrbit E V u).a) ↔ u.Multipliable :=
    exists_congr fun b => twice_iff E V b u.α
  have hd : (referenceOrbit E V u).dual s = u.dualNorm s := rfl
  have hc : (referenceOrbit E V u).χ = characterLattice.congr Q.pair.d u.χ := rfl
  unfold ReferenceOrbit.Occurs DiagramRootOrbit.First
  dsimp only
  rw [hm, hd, hc, ← transport_smul (characterLattice.congr Q.pair.d),
    (characterLattice.congr Q.pair.d).injective.eq_iff,
    (characterLattice.congr Q.pair.d).injective.eq_iff]
  simp

theorem reference_coroot (u : DiagramRootOrbit (X₀).toral) :
    (referenceOrbit E V u).coroot s = cocharacterLattice.congr Q.pair.d
      ((if u.dualNorm s = 1 then 1 else 2 : ℕ) • (X₀).π (E.datum.datum.coroot u.α)) := by
  rw [transport_smul (cocharacterLattice.congr Q.pair.d)]
  exact congrArg (fun y => (if u.dualNorm s = 1 then 1 else 2 : ℕ) • y)
    (E.projection_eq (Q := Q) (E.datum.datum.coroot u.α)).symm

variable {E s}

theorem ReferenceEndoscopy.ambient (h : E.ReferenceEndoscopy s) : V.AmbientPairs E s := by
  unfold DiagramOriginalDirection.AmbientPairs
  rw [← h]
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨χ, y⟩, ⟨u, hu, hy⟩, rfl⟩
    change y = _ at hy
    subst y
    exact ⟨_, (occurs_iff E s V u χ).mpr hu, (reference_coroot E s V u).symm⟩
  · rintro ⟨χ, y⟩ ⟨u, hu, hy⟩
    obtain ⟨v, rfl⟩ := referenceOrbit_surjective E V u
    obtain ⟨ψ, rfl⟩ := (characterLattice.congr Q.pair.d).surjective χ
    exact ⟨⟨ψ, _⟩, ⟨v, (occurs_iff E s V v ψ).mp hu, rfl⟩,
      Prod.ext rfl ((reference_coroot E s V v).symm.trans hy.symm)⟩

end DiagramOriginalPinning
end Langlands.Endoscopy.Weighted
