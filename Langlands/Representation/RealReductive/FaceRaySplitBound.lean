import Langlands.Representation.RealReductive.FaceRayBoundSubmodule
import Langlands.Representation.RealReductive.FaceRaySplitCharacter
import Langlands.Representation.RealReductive.FaceRayZeroLeviExpansion
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Baire.Lemmas

/-! # Neutral polynomial bounds under split differentiation -/

noncomputable section

open Filter Module Polynomial
open scoped InnerProductSpace Topology

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

open private affineRayPolynomial_zero_left from
  Langlands.Representation.RealReductive.FaceRayZeroLeviExpansion

universe u v w i

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R}

local instance splitBoundNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance splitBoundNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸

private theorem dense_separating_rays {B : Set P.ComplexDual} (hB : B.Finite) :
    Dense {H : P.splitPart | Set.InjOn (fun ν : P.ComplexDual => ν H) B} := by
  let pairs := {p : P.ComplexDual × P.ComplexDual | p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≠ p.2}
  have hpairs : pairs.Finite := (hB.prod hB).subset fun _ h => ⟨h.1, h.2.1⟩
  let U (p : P.ComplexDual × P.ComplexDual) := {H : P.splitPart | p.1 H ≠ p.2 H}
  have hopen (p : P.ComplexDual × P.ComplexDual) : IsOpen (U p) :=
    isOpen_ne_fun p.1.toContinuousLinearMap.continuous p.2.toContinuousLinearMap.continuous
  have hdense (p : P.ComplexDual × P.ComplexDual) (hp : p ∈ pairs) : Dense (U p) := by
    let L : P.splitPart →ₗ[ℝ] ℂ := p.1 - p.2
    have he : U p = (L.ker : Set P.splitPart)ᶜ := by
      ext H
      change (p.1 H ≠ p.2 H) ↔ ¬ H ∈ L.ker
      rw [LinearMap.mem_ker, show L H = p.1 H - p.2 H from rfl, sub_eq_zero]
    rw [he, ← interior_eq_empty_iff_dense_compl]
    by_contra hn
    have htop : L.ker = ⊤ := L.ker.eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr hn)
    apply hp.2.2
    apply DFunLike.ext
    intro H
    have hv : H ∈ L.ker := htop.symm ▸ Submodule.mem_top
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
  refine ((hpairs.image U).dense_sInter ?_ ?_).mono ?_
  · rintro _ ⟨p, _, rfl⟩
    exact hopen p
  · rintro _ ⟨p, hp, rfl⟩
    exact hdense p hp
  · intro H hH ν hν μ hμ he
    by_contra hn
    exact (Set.mem_sInter.mp hH _ ⟨(ν, μ), ⟨hν, hμ, hn⟩, rfl⟩) he

private theorem continuous_rayPolynomial_coeff {A : Type i} (E : CoefficientExpansion P A)
    (ν : P.ComplexDual) (a : A) (d : ℕ) :
    Continuous fun H : P.splitPart => (E.rayPolynomial ν a H).coeff d := by
  simp_rw [E.coeff_rayPolynomial]
  exact (MvPolynomial.continuous_eval _).comp (continuous_pi fun j =>
    Complex.continuous_ofReal.comp ((continuous_apply j).comp
      (Module.finBasis ℝ P.splitPart).equivFunL.continuous))

private theorem hasDerivAt_normalizedAffineFaceCoefficient_left
    (π : HilbertRepresentation.{v, w} G) (x : π.Space)
    (y : harishChandraSpace R π.toFrechet) (k₁ : R.maximalCompact) (m : P.zeroLeviSubgroup)
    (X H : P.splitPart) (r s : ℝ) :
    HasDerivAt
      (fun z : ℝ => normalizedAffineFaceValue (fun g => ⟪x, π.action g y.val⟫_ℂ)
        (k₁, m, 1) (z • X) H r)
      (normalizedAffineFaceValue (fun g =>
        ⟪x, π.action g (harishChandraRealDerivative R π.toFrechet (P.splitLieMap X) y).val⟫_ℂ)
        (k₁, m, 1) (s • X) H r) s := by
  have hcomm (T : P.splitPart) : (m : G) * (P.splitPartExp T : G) =
      (P.splitPartExp T : G) * (m : G) :=
    congrArg Subtype.val (P.commute_splitPartExp ⟨m, m.property.1⟩ T).eq
  simpa only [normalizedAffineFaceValue, Subgroup.coe_one, mul_one, add_comm _ (r • H),
    mul_assoc, hcomm, ParabolicPair.splitLieMap] using
    (splitLineCoefficientDerivative P π ((k₁ : G) * (m : G)) (r • H) X x y s).const_mul
      (Complex.exp (↑(P.rho H * r) : ℂ))

/-- Split differentiation preserves the neutral degree and top support at
the identity right compact factor. It acts on each highest coefficient
by the value of the exponent minus the half sum of roots. -/
def FaceRaySplitBoundStatement (P₀ : ParabolicPair R) : Prop :=
  ∀ (hmin : P₀.IsMinimal) {H₀ : P₀.splitPart} (hH₀ : H₀ ∈ P₀.closedPositiveChamber),
    let P := P₀.chamberPointParabolic hmin H₀
    let h := P₀.chamberPointStandardFace hmin hH₀
    ∀ (π : HilbertRepresentation.{v, w} G),
    let V := harishChandraSpace R π.toFrechet
    ∀ (x : V),
      let f (y : V) (g : G) := @inner ℂ π.Space _ x.val (π.action g y.val)
      ∀ (E : ∀ y, CompatibleFaceExpansion h (f y)) (d : ℕ) (frequencies : Set P.ComplexDual),
        let I := Set.range fun p : R.maximalCompact × P.zeroLeviSubgroup => (p.1, p.2, 1)
        ∀ (y : V) (X : P.splitPart), (E y).face.HasNeutralPolynomialBound I d frequencies →
          let z := harishChandraRealDerivative R π.toFrechet (P.splitLieMap X) y
          (E z).face.HasNeutralPolynomialBound I d frequencies ∧
          ∀ H ∈ P.openPositiveChamber, ∀ ν : P.ComplexDual, (ν H).re = 0 →
            ∀ a ∈ I, ((E z).face.rayPolynomial ν a H).coeff d =
              (ν X - (P.rho X : ℂ)) * ((E y).face.rayPolynomial ν a H).coeff d

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
theorem faceRaySplitBound : FaceRaySplitBoundStatement.{u, v, w} P₀ := by
  intro hmin H₀ hH₀ P h π V x f E d frequencies I y X hy z
  let Y (j : Bool) : V := Bool.rec y z j
  let C (j : Bool) := E (Y j)
  have hreg : P.regularElement ∈ P.openPositiveChamber := fun _ hα => hα.2
  let B := ⋃ j, (C j).face.neutralExponents P.regularElement
  have hB : B.Finite := Set.finite_iUnion fun j => (C j).finite_neutralExponents hreg
  have hsub (j : Bool) {H : P.splitPart} (hH : H ∈ P.openPositiveChamber) :
      (C j).face.neutralExponents H ⊆ B := by
    rw [(C j).face.neutralExponents_eq_of_nonpos (C j).faceNonpos hH hreg]
    exact Set.subset_iUnion (fun j => (C j).face.neutralExponents P.regularElement) j
  have hRe (ν : P.ComplexDual) (hν : ν ∈ B) (H : P.splitPart) : (ν H).re = 0 := by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hν
    exact P.realPart_eq_zero_of_mem_openPositiveChamber ((C j).faceNonpos ν hj.1) hreg hj.2 H
  have hcompare (H : P.splitPart) (hH : H ∈ P.openPositiveChamber)
      (hsep : Set.InjOn (fun ν : P.ComplexDual => ν H) B)
      (k₁ : R.maximalCompact) (m : P.zeroLeviSubgroup) :
      (∀ ν ∈ (E z).face.neutralExponents H, ((E z).face.rayPolynomial ν (k₁, m, 1) H).natDegree ≤ d) ∧
      ∀ ν ∈ B, ((E z).face.rayPolynomial ν (k₁, m, 1) H).coeff d =
        (ν X - (P.rho X : ℂ)) * ((E y).face.rayPolynomial ν (k₁, m, 1) H).coeff d := by
    have hdeg (ν : P.ComplexDual) (hν : ν ∈ (C false).face.neutralExponents H) :
        ((C false).face.polynomial ν (k₁, m, 1)).totalDegree ≤ d :=
      (hy ν ((C false).face.neutralExponents_eq_of_nonpos (C false).faceNonpos hH hreg ▸ hν)
        _ ⟨(k₁, m), rfl⟩).1
    obtain ⟨hb, hc⟩ := faceRaySplitCharacter (fun j => (C j).face) (fun j => f (Y j))
      (fun j => (C j).isFaceExpansion) (fun j => (C j).faceFinite) H hH hB
      (fun ν hν => hRe ν hν H) hsep (fun j ν hν => (C j).faceNonpos ν hν.1 H hH)
      (fun j => hsub j hH) (k₁, m, 1) X
      (fun r s => hasDerivAt_normalizedAffineFaceCoefficient_left π x.val y k₁ m X H r s)
      (fun r => continuous_normalizedAffineFaceCoefficient π x.val z.val (k₁, m, 1) X H r) d hdeg
    refine ⟨?_, ?_⟩
    · intro ν hν
      simpa only [zero_smul, affineRayPolynomial_zero_left, C, Y] using hb 0 ν hν
    · intro ν hν
      simpa only [affineRayPolynomial_zero_left, C, Y] using hc ⟨ν, hν⟩
  refine ⟨?_, ?_⟩
  · apply ((E z).face.hasNeutralPolynomialBound_iff_separatedRays (E z).faceNonpos
      I d frequencies hB).mpr
    rintro H hH hsep ν hν _ ⟨⟨k₁, m⟩, rfl⟩
    have hcomp := hcompare H hH hsep k₁ m
    refine ⟨hcomp.1 ν hν, fun hn => ?_⟩
    rw [hcomp.2 ν (hsub true hH hν)]
    have hzero : ((E y).face.rayPolynomial ν (k₁, m, 1) H).coeff d = 0 := by
      by_cases hv : ν ∈ (E y).face.exponents
      · exact (((E y).face.hasNeutralPolynomialBound_iff_separatedRays (E y).faceNonpos
          I d frequencies hB).mp hy H hH hsep ν ⟨hv, hν.2⟩ _ ⟨(k₁, m), rfl⟩).2 hn
      · rw [(E y).face.rayPolynomial_eq_zero_of_notMem_exponents hv, coeff_zero]
    rw [hzero, mul_zero]
  · rintro H hH ν hν _ ⟨⟨k₁, m⟩, rfl⟩
    by_cases hmem : ν ∈ B
    · let S := {T : P.splitPart | Set.InjOn (fun μ : P.ComplexDual => μ T) B}
      have hd : Dense S := dense_separating_rays hB
      have hclosure : P.openPositiveChamber ⊆ closure (P.openPositiveChamber ∩ S) := by
        simpa only [hd.closure_eq, Set.inter_univ] using
          P.isOpen_openPositiveChamber.inter_closure (t := S)
      have heq : Set.EqOn (fun T => ((E z).face.rayPolynomial ν (k₁, m, 1) T).coeff d)
          (fun T => (ν X - (P.rho X : ℂ)) * ((E y).face.rayPolynomial ν (k₁, m, 1) T).coeff d)
          (P.openPositiveChamber ∩ S) :=
        fun T hT => (hcompare T hT.1 hT.2 k₁ m).2 ν hmem
      exact heq.of_subset_closure (continuous_rayPolynomial_coeff _ _ _ _).continuousOn
        ((continuous_rayPolynomial_coeff _ _ _ _).const_mul _).continuousOn Set.inter_subset_left hclosure hH
    · have hnot (j : Bool) : ν ∉ (C j).face.exponents := fun hv => hmem (hsub j hH ⟨hv, hν⟩)
      rw [(E z).face.rayPolynomial_eq_zero_of_notMem_exponents (hnot true),
        (E y).face.rayPolynomial_eq_zero_of_notMem_exponents (hnot false), coeff_zero, mul_zero]

end Langlands.RealReductive.CoefficientExpansion
