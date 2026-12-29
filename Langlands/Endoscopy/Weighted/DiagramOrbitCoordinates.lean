import Langlands.Endoscopy.Weighted.DiagramReferencePairs
import Langlands.Endoscopy.Weighted.DiagramRootChart

/-! # Transport of the reference endoscopic roots to a Lie diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GaloisPointComparison Nonstandard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3200
attribute [local instance] twistedLeviTopology

namespace DiagramOriginalPinning
open DiagramOriginalDirection
attribute [local instance] affineEndo finiteEndo finiteAmbient
  DiagramOriginalDirection.affineH DiagramOriginalDirection.finiteH

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {m : D.G ⟶ G} {T : TwistedLeviModel B U m}
  {R M L A N H J : BasedDatum.{0,0,0}} {Z : DiagramTorusMaps R M L A N}
  {P : DiagramRootTable Z} {C : DiagramAmbient P H J}
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "U₀" => CategoryTheory.Functor.obj (𝕋) D.U

/-- Coordinates on the original and quotient tori. Only the original root datum,
the twist and the quotient pairing are compared. -/
structure OrbitCoordinates (E : DiagramOriginalPinning T) (Z : DiagramTorusMaps R M L A N) where
  e : RootPairing.Equiv R.datum E.datum.datum
  twist : ∀ y, e.coweightEquiv.symm (diagramTwist (D := R) Z.θ y) =
    diagramTwist (D := E.datum) E.θ (e.coweightEquiv.symm y)
  d : M.X ≃+ characterLattice (U₀)
  projection : ∀ χ y, latticePairing _ (d χ) (diagramPush D.ξ (E.coord (e.coweightEquiv.symm y))) =
    M.datum.toLinearMap χ (Z.π y)

namespace OrbitCoordinates
variable {E : DiagramOriginalPinning T} (W : E.OrbitCoordinates Z)

private theorem coroot {R₁ R₂ : BasedDatum.{0,0,0}} (e : RootPairing.Equiv R₁.datum R₂.datum)
    (a : R₁.I) : e.coweightEquiv.symm (R₁.datum.coroot a) = R₂.datum.coroot (e.indexEquiv a) := by
  rw [LinearEquiv.symm_apply_eq, RootPairing.Equiv.coweightEquiv_apply,
    RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply]

theorem period (a : R.I) : Function.minimalPeriod E.θ.indexEquiv (W.e.indexEquiv a) =
    Function.minimalPeriod Z.θ.indexEquiv a := by
  have h : Function.Semiconj W.e.indexEquiv Z.θ.indexEquiv E.θ.indexEquiv := by
    intro i
    apply E.datum.datum.coroot.injective
    exact (coroot W.e _).symm.trans
      ((congrArg W.e.coweightEquiv.symm (coroot (R₁ := R) (R₂ := R) Z.θ i).symm).trans
        ((W.twist _).trans
          ((congrArg (diagramTwist (D := E.datum) E.θ) (coroot W.e i)).trans
            (coroot (R₁ := E.datum) (R₂ := E.datum) E.θ (W.e.indexEquiv i)))))
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  constructor
  · intro hn
    apply W.e.indexEquiv.injective
    exact ((h.iterate_right n) a).trans hn
  · exact fun hn => hn.map h

theorem power (n : ℕ) (y : R.Y) : W.e.coweightEquiv.symm ((diagramTwist (D := R) Z.θ ^ n) y) =
    (diagramTwist (D := E.datum) E.θ ^ n) (W.e.coweightEquiv.symm y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, W.twist, ih]

theorem norm (a : R.I) (χ : M.X) :
    E.NormCharacter (W.e.indexEquiv a) (W.d χ) ↔ IsDiagramNorm Z a χ := by
  unfold NormCharacter IsDiagramNorm
  rw [W.e.coweightEquiv.symm.surjective.forall, W.period]
  refine forall_congr' fun x => ?_
  rw [W.projection]
  apply iff_of_eq
  congr 1
  unfold diagramRootSum
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← W.power]
  exact W.e.root'_coweightEquiv a _

theorem twice (C : DiagramAmbient P H J) (a b : R.I) :
    E.Twice (W.e.indexEquiv a) (W.e.indexEquiv b) ↔
      ∀ y, diagramRestriction C a y = 2 * diagramRestriction C b y := by
  unfold Twice
  rw [W.e.coweightEquiv.symm.surjective.forall]
  simp only [← W.twist, W.e.coweightEquiv.symm.injective.eq_iff, W.e.root'_coweightEquiv]
  constructor
  · exact fun h y => h (C.g y) ((C.fixed _).mp ⟨y, rfl⟩)
  · intro h x hx
    obtain ⟨y, rfl⟩ := (C.fixed x).mpr hx
    exact h y

def orbit (u : DiagramRootOrbit C) : E.ReferenceOrbit where
  a := W.e.indexEquiv u.α
  indivisible h := u.indivisible (by
    obtain ⟨b, hb⟩ := h
    obtain ⟨i, rfl⟩ := W.e.indexEquiv.surjective b
    exact ⟨i, (W.twice C _ _).mp hb⟩)
  χ := W.d u.χ
  norm := (W.norm _ _).mpr u.norm

theorem onto (C : DiagramAmbient P H J)
    (hp : ∀ a, ¬DiagramHasHalfRoot C a → ∀ b,
      (∀ y, diagramRestriction C b y = 2 * diagramRestriction C a y) →
      Function.minimalPeriod Z.θ.indexEquiv a = 2 * Function.minimalPeriod Z.θ.indexEquiv b) :
    Function.Surjective (W.orbit (C := C)) := by
  rintro ⟨a, ha, χ, hχ⟩
  obtain ⟨i, rfl⟩ := W.e.indexEquiv.surjective a
  obtain ⟨ψ, rfl⟩ := W.d.surjective χ
  have hi : ¬DiagramHasHalfRoot C i := by
    rintro ⟨b, hb⟩
    exact ha ⟨_, (W.twice C i b).mpr hb⟩
  exact ⟨⟨i, hi, ψ, (W.norm i ψ).mp hχ, hp i hi⟩, rfl⟩

/-- Agreement of the two parameters on the norms of absolute coroots. -/
def Parameters (s : E.datum.Y →+ Additive ℂˣ) (t : R.Y →+ Additive ℂˣ) : Prop :=
  ∀ i, let y := diagramNorm (D := R) Z.θ (Function.minimalPeriod Z.θ.indexEquiv i) (R.datum.coroot i)
       s (W.e.coweightEquiv.symm y) = t y

variable {s : E.datum.Y →+ Additive ℂˣ} {t : R.Y →+ Additive ℂˣ}

theorem dual (hs : W.Parameters s t) (u : DiagramRootOrbit C) :
    (W.orbit u).dual s = u.dualNorm t := by
  unfold ReferenceOrbit.dual DiagramRootOrbit.dualNorm
  change (s (diagramNorm (D := E.datum) E.θ (Function.minimalPeriod E.θ.indexEquiv (W.e.indexEquiv u.α))
    (E.datum.datum.coroot (W.e.indexEquiv u.α)))).toMul = _
  rw [W.period, ← coroot W.e, ← hs u.α]
  unfold diagramNorm
  rw [map_sum W.e.coweightEquiv.symm]
  simp only [W.power]

private theorem smul_two {Y Y' : Type} [AddCommGroup Y] [AddCommGroup Y']
    (e : Y ≃+ Y') (y : Y) : e (2 • y) = 2 • e y := map_nsmul e 2 y

theorem occurs (hs : W.Parameters s t) (u : DiagramRootOrbit C) (χ : M.X) :
    (W.orbit u).Occurs s (W.d χ) ↔ u.First (0 : M.X →+ Additive ℂˣ) t χ := by
  have hm : (∃ b, E.Twice b (W.orbit u).a) ↔ u.Multipliable := by
    rw [W.e.indexEquiv.surjective.exists]
    exact exists_congr fun b => W.twice C b u.α
  have hc : (W.orbit u).χ = W.d u.χ := rfl
  unfold ReferenceOrbit.Occurs DiagramRootOrbit.First
  dsimp only
  rw [hm, W.dual hs, hc, ← smul_two W.d, W.d.injective.eq_iff, W.d.injective.eq_iff]
  simp

variable {K : Type} [Field K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} (Q : DiagramRootChart C K S)

include Q in
theorem ambient (he : E.ReferenceEndoscopy s) (hs : W.Parameters s t) (χ : M.X) :
    W.d χ ∈ Set.range (referencePin D).rootDatum.root ↔
      ∃ u : DiagramRootOrbit C, u.First (0 : M.X →+ Additive ℂˣ) t χ := by
  constructor
  · rintro ⟨j, hj⟩
    have hj' : (W.d χ, (referencePin D).rootDatum.coroot j) ∈ referencePairs D :=
      ⟨j, Prod.ext hj rfl⟩
    rw [← he] at hj'
    obtain ⟨v, hv, _⟩ := hj'
    obtain ⟨u, rfl⟩ := W.onto C Q.period v
    exact ⟨u, (W.occurs hs u χ).mp hv⟩
  · rintro ⟨u, hu⟩
    have hj : (W.d χ, (W.orbit u).coroot s) ∈ referencePairs D := by
      rw [← he]
      exact ⟨_, (W.occurs hs u χ).mpr hu, rfl⟩
    obtain ⟨j, hj⟩ := hj
    exact ⟨j, congrArg Prod.fst hj⟩

private theorem cut (hb : Z.θ.indexEquiv '' R.simple = R.simple)
    (ε : M.X →+ Additive Kˣ) (u : DiagramRootOrbit C) (χ : M.X) :
    u.First ε t χ ↔ u.First (0 : M.X →+ Additive ℂˣ) t χ ∧ (ε χ).toMul = 1 := by
  let V : DiagramFixedLattice R M J :=
    ⟨Z.θ, hb, Z.n, Z.π, Z.quotient, C.g, C.inj_g, C.fixed⟩
  let v : DiagramRootOrbit V.toral := ⟨u.α, u.indivisible, u.χ, u.norm, u.period⟩
  exact V.first_cut ε t v χ

include Q in
/-- Recover all first roots from the ordinary centralizer cut on the
reference torus, including doubled characters in the multipliable case. -/
theorem firstRoots (he : E.ReferenceEndoscopy s) (hs : W.Parameters s t)
    (hb : Z.θ.indexEquiv '' R.simple = R.simple) (ε : M.X →+ Additive Kˣ)
    (hc : ∀ χ, χ ∈ Set.range M.datum.root ↔
      W.d χ ∈ Set.range (referencePin D).rootDatum.root ∧ (ε χ).toMul = 1) :
    HasDiagramFirstRoots C ε t := by
  ext χ
  rw [hc, W.ambient Q he hs]
  constructor
  · rintro ⟨⟨u, hu⟩, h⟩
    exact ⟨u, (cut hb ε u χ).mpr ⟨hu, h⟩⟩
  · rintro ⟨u, hu⟩
    have h := (cut hb ε u χ).mp hu
    exact ⟨⟨u, h.1⟩, h.2⟩

end OrbitCoordinates
end DiagramOriginalPinning
end Langlands.Endoscopy.Weighted
