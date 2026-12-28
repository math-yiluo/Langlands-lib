import Langlands.Endoscopy.LieTrace.OrdinaryClassMeasures
import Langlands.Endoscopy.LieTrace.OrdinaryUnitReduction
import Langlands.Endoscopy.Nonstandard.FullLeviClassPoints
import Langlands.Endoscopy.Weighted.LeviLieClassesProof
import Langlands.GroupScheme.Rational.LeviCentralizerCharacterizationProof

/-! # Rational classes of a local Lie family in the ambient group -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MulAction
open Langlands.GroupScheme Langlands.Endoscopy
open scoped CategoryTheory.MonObj ValuativeRel NNReal

namespace Langlands.Endoscopy.Weighted.LocalLieFamily

open RationalLie LieKernel LieTrace HarmonicAnalysis Nonstandard
open scoped GroupScheme.Lie.FieldLie RationalLie GeometricLie LieKernel.Instances

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type} [Group Γ] [Finite Γ] {D : BasedDatum.{0,0,0}}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
    (U : LocalLieFamily C e) (b : RegularParameter π ρ S)

local notation "Ω" => SeparableClosure F

/-- The rational base point in the ambient Lie algebra. -/
def ambientBase : Space C.G := Lie.targetMapLinear C.i F (U.y b)

/-- The rational class points in the ambient Lie algebra, with the index
and transporters from the local family. -/
def ambientPoint : LeviClasses (U.y b) → Space C.G :=
  GeometricLie.point Ω C.M C.i (U.y b) (U.orbit b).A

variable [CharZero F] (K : Type) [Field K] [Algebra F K] [IsAlgClosure F K]

/-- For an ambient regular base point the class points meet every rational
orbit of the ambient stable class exactly once. -/
theorem ambient_representatives (hr : Regular C.G (U.ambientBase b)) :
    LieOrbitRepresentatives (rationalPoints C.G) (stable C.G K (U.ambientBase b))
      (U.ambientPoint b) := by
  let p := C.parabolics.chart 0
  obtain ⟨A, a, _, ha, hi, -, -⟩ := (leviCentralizerCharacterization F C.G C.redG C.M C.i).mp
    ⟨p.P, p.p, p.l, p.parabolic, p.levi, p.inclusion⟩
  let φ : Ω ≃ₐ[F] K := IsAlgClosure.equiv F Ω K
  have heq : stable C.G K (U.ambientBase b) = {z | LieConjugateOver Ω (U.ambientBase b) z} := by
    ext z
    change LieConjugateOver K (U.ambientBase b) z ↔ LieConjugateOver Ω (U.ambientBase b) z
    exact ⟨FullLevi.lieConjugateOver_map φ.symm.toAlgHom,
      FullLevi.lieConjugateOver_map φ.toAlgHom⟩
  rw [heq]
  have hrep := FullLevi.representatives_point (K := Ω) (G := C.M) (U.y b) (U.orbit b).A
  have h := (leviLieClasses (K := Ω) C.redG a ha C.i hi (U.y b) hr.2).2.2.2 _ _ hrep
  have hp : (fun l => Lie.targetMapLinear C.i F
      (GeometricLie.point Ω C.M (𝟙 C.M) (U.y b) (U.orbit b).A l)) = U.ambientPoint b := by
    funext l
    rw [FullLevi.point_id, ambientPoint, GeometricLie.point_eq]
  rw [hp] at h
  exact h

omit [CharZero F] [IsAlgClosure F K] in
theorem ambientBase_mem_stable : U.ambientBase b ∈ stable C.G K (U.ambientBase b) := by
  refine ⟨1, ?_⟩
  exact one_smul (GeometricLie.Points K C.G) _

variable {ψ : UnitaryAdditiveCharacter F} {P : Kernel C.G ψ} {r : ℝ≥0} {Z : Set (Space C.G)}

attribute [local instance] relativeMeasurable relativeBorel

/-- Compare the family's unit integrals with those of any ordinary transversal
of the same stable class. The factor is the common compact mass. -/
theorem matchesClasses_of_stable (hZ : Z = stable C.G K (U.ambientBase b))
    (hp : CompactMassOn P Z r) (hm : U.Standard)
    (hdg : P.dg.val (C.B.integralPoints : Set (rationalPoints C.G)) = 1)
    (f : SchwartzBruhat (Space C.G)) (hf : f.val = (hyperspecialLattice C.B).indicator 1)
    (w : (U.family.data b).C → ℂ) (a : Space C.G → ℂ)
    (hw : ∀ c, ∀ x ∈ Z, U.ambientPoint b c ∈ MulAction.orbit (rationalPoints C.G) x → w c = a x) :
    Nonempty (Orbits C.G Z) ∧ ∀ L : Orbits C.G Z,
      (U.family.data b).MatchesClasses (U.family.measures b) w r (a ∘ L.point)
        (fun i => P.J (L.point i) f) := by
  have := (U.orbit b).finite
  have hr := (hp (U.ambientBase b) (hZ.symm ▸ U.ambientBase_mem_stable b K)).choose
  have hrep : LieOrbitRepresentatives (rationalPoints C.G) Z (U.ambientPoint b) := by
    rw [hZ]
    exact U.ambient_representatives b K hr
  refine ⟨nonempty_orbits_of_reps hrep, ?_⟩
  let pr := LeviHeight.project C.P C.L ρ e U.height
  let Y := fun c => C.parabolics.vertices pr _ ((U.orbit b).inside c)
  exact hp.matchesClasses C.B hdg f hf hrep (U.orbit b).closed volume Y
    (U.measures b) (hm b) w a hw

end Langlands.Endoscopy.Weighted.LocalLieFamily

namespace Langlands.Endoscopy.LieTrace

open LieKernel HarmonicAnalysis Weighted Weighted.RationalLie Nonstandard LocalDuality
open Langlands.Ngo.PointedDatum
open scoped GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K]
  {A : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] [Finite Γ] [TopologicalSpace Γ]
  {ρG : Γ →* basedAutomorphisms A.datum A.base} {d : Langlands.Ngo.PointedDatum A ρG}
  {π : UnramifiedQuotient F Γ} {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters A} {es : Unit → V ≃ₗ[ℝ] RealCocharacters d.H}
  (X : (StandardDiagram.unweighted (ambientAction ρG) Set.univ d.restriction).LocalData
    π e es d.unitCharacter)

local notation "G₀" => X.C.G
local notation "H₀" => LocalLevi.G (X.Ci ())

/-- Conditions on the actual stable loci and the ordinary class character,
independent of orbital integrals or choices of Haar measures. -/
def OrdinaryClassParameters (K : Type) [Field K] [Algebra F K] (D : OrdinaryData G₀ H₀) : Prop :=
  ∀ y ∈ D.rows, ∃ c : RegularParameter π d.parameterAction d.rootSet,
    y ∈ stable H₀ K ((X.Ui ()).ambientBase (d.restriction.map c)) ∧
    (∀ z ∈ stable H₀ K y, ∀ x, D.image z x ↔ x ∈ stable G₀ K (X.U.ambientBase (X.image c))) ∧
    ∀ i x, D.image y x → X.U.ambientPoint (X.image c) i ∈ orbit (rationalPoints G₀) x →
      X.character c i = D.Δ y x

/-- Passage from geometric parameter and character comparison to both
systems of normalized orbital integrals with one positive scalar. -/
theorem ordinaryRows_of_classParameters [CharZero F] [IsAlgClosure F K]
    {C : OrdinaryContext K G₀ G₀ H₀} {D : OrdinaryData G₀ H₀}
    (hX : X.Good) (hparam : OrdinaryClassParameters X K D)
    {ψ : UnitaryAdditiveCharacter F} (P : Kernel G₀ ψ) (Q : Kernel H₀ ψ)
    (hP : P.dg.val (X.C.B.integralPoints : Set (rationalPoints G₀)) = 1)
    (hQ : Q.dg.val ((X.Ci ()).B.integralPoints : Set (rationalPoints H₀)) = 1)
    (hPQ : ∀ y x, D.image y x → OrdinaryMeasuresCorrespond C P Q y x)
    (f : SchwartzBruhat (Space G₀)) (h : SchwartzBruhat (Space H₀))
    (hf : f.val = (hyperspecialLattice X.C.B).indicator 1)
    (hh : h.val = (hyperspecialLattice (X.Ci ()).B).indicator 1) :
    OrdinaryRows (K := K) D P Q f h d X := by
  intro y hy
  obtain ⟨c, hc, hst, hw⟩ := hparam y hy
  let b := d.restriction.map c
  have hT : stable H₀ K y = stable H₀ K ((X.Ui ()).ambientBase b) := by
    ext z
    have hy' : LieConjugateOver K ((X.Ui ()).ambientBase b) y := hc
    exact ⟨FullLevi.lieConjugateOver_trans hy',
      FullLevi.lieConjugateOver_trans (FullLevi.lieConjugateOver_symm hy')⟩
  have hyy : y ∈ stable H₀ K y := hT.symm ▸ hc
  have hS : {x | D.image y x} = stable G₀ K (X.U.ambientBase (X.image c)) :=
    Set.ext fun x => hst y hyy x
  have hn : {x | D.image y x}.Nonempty := by
    rw [hS]
    exact ⟨_, X.U.ambientBase_mem_stable (X.image c) K⟩
  obtain ⟨r, hr, hp, hq⟩ := common_compactMassOn hn (show (stable H₀ K y).Nonempty from ⟨y, hyy⟩)
    (fun z hz x hx => hPQ z x ((hst z hz x).mpr ((hst y hyy x).mp hx)))
  obtain ⟨hL, hL'⟩ := X.U.matchesClasses_of_stable (X.image c) K hS hp hX.1.standard
    hP f hf (X.character c) (D.Δ y) hw
  obtain ⟨hR, hR'⟩ := (X.Ui ()).matchesClasses_of_stable b K hT hq (hX.2 ()).standard
    hQ h hh (fun _ => 1) (fun _ => 1) (fun _ _ _ _ => rfl)
  exact ⟨hL, hR, c, (r : ℝ), hr, hL', hR'⟩

end Langlands.Endoscopy.LieTrace
