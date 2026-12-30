import Langlands.Endoscopy.Weighted.FacetIntegralOrigin
import Langlands.Endoscopy.Weighted.TameFrameExistenceProof
import Langlands.Endoscopy.Weighted.TameGradingProof
import Langlands.Endoscopy.Weighted.TameQuotientProof

/-! # Hyperspecial tests on the stabilizer quotients of an integral Lie family -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.TestPinning

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open LocalGalois.Separable Plancherel ActionOrbital MulAction QuotientIntegration
open scoped CategoryTheory.MonObj RationalLie Classical

universe i x y r u g w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {Γ : Type g} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}
  {C : LocalLevi π ρ S} {a : TestPinning C}
  {W : Words (Set.univ : Set D.I)} {t : Transport (Set.univ : Set D.I) k}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {N : ℕ}

namespace Origin

variable (O : a.Origin P W t) (U : LocalLieFamily C e) (b : RegularParameter π ρ S)
  (c : (U.family.data b).C)

/-- The test on the original stabilizer quotient for one class of the family. -/
def familyTest (φ : t.grade 0 0 → ℂ) :
    LeftQuotient (stabilizer (U.family.data b).G ((U.family.data b).point c)) → ℂ :=
  orbitFunction (U.family.data b).G ((U.family.data b).point c) (O.real.inflate O.f O.zero.1 φ)

/-- Evaluate by the original integral lattice and its reduction. -/
theorem familyTest_mk (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.Integral) (φ : t.grade 0 0 → ℂ) (g : rationalPoints C.G) :
    O.familyTest U b c φ (Quotient.mk _ g) =
      let X := g⁻¹ • (show RationalLie.Space C.G from (U.family.data b).point c)
      if hX : X ∈ RationalLie.lattice C.B then
        φ (integralReduction hp hr hC O.real O.f ⟨X, hX⟩) else 0 := by
  let X := g⁻¹ • (show RationalLie.Space C.G from (U.family.data b).point c)
  change O.real.inflate O.f O.zero.1 φ X =
    if hX : X ∈ RationalLie.lattice C.B then
      φ (integralReduction hp hr hC O.real O.f ⟨X, hX⟩) else 0
  have hx : X ∈ O.f.lattice 0 0 ↔ X ∈ RationalLie.lattice C.B := Set.ext_iff.mp O.lattice X
  by_cases h : X ∈ RationalLie.lattice C.B
  · rw [Chart.Realizes.inflate, dite_eq_left (hx.mpr h), dite_eq_left h]
    rfl
  · rw [Chart.Realizes.inflate, dite_eq_right (mt hx.mp h), dite_eq_right h]

/-- The constant grade test gives precisely the real unit test, viewed in ℂ. -/
theorem familyTest_unit :
    O.familyTest U b c (fun _ => 1) =
      Complex.ofReal ∘ orbitFunction (U.family.data b).G ((U.family.data b).point c)
        ((U.family.data b).U.indicator (fun _ => (1 : ℝ))) := by
  unfold familyTest
  rw [O.indicator]
  funext q
  refine Quotient.inductionOn q fun g => ?_
  let X := g⁻¹ • (U.family.data b).point c
  change (U.family.data b).U.indicator (fun _ => (1 : ℂ)) X =
    Complex.ofReal ((U.family.data b).U.indicator (fun _ => (1 : ℝ)) X)
  by_cases h : X ∈ (U.family.data b).U <;> simp [h]

end Origin

/-- Starting with an integral family and the residue cardinality, construct
an origin using its own ambient pinning and a single grid for all parameters. -/
theorem familyOrigin {U : LocalLieFamily C e} (hU : U.Integral)
    (hcard : LocalField.residueCardinality F = Nat.card k)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N) :
    ∃ (A : FieldFrame k F) (B : TameFrame A) (P : TameGrading B)
      (W : Words (Set.univ : Set D.I)) (t : Transport (Set.univ : Set D.I) k)
      (O : (original C hU.pinning).Origin P W t) (n : ℕ),
      0 < n ∧ ¬ ringChar k ∣ n ∧ t.Grid n ∧ O.f.Gridded n ∧ Finite (t.grade 0 0) ∧
      ∀ (b : RegularParameter π ρ S) (c : (U.family.data b).C),
        O.familyTest U b c (fun _ => 1) =
          Complex.ofReal ∘ orbitFunction (U.family.data b).G ((U.family.data b).point c)
            ((U.family.data b).U.indicator (fun _ => (1 : ℝ))) := by
  obtain ⟨A⟩ := nonempty_fieldFrame_iff.mpr hcard
  obtain ⟨B⟩ := tameFrameExistence A
  obtain ⟨P⟩ := tameGrading B
  obtain ⟨π₀, ⟨_, _, hπ⟩, _⟩ :=
    (tameQuotient B (Γ := Γ)).1 π.proj π.surj π.open_ker π.inertia
  let a := original C hU.pinning
  obtain ⟨W, t, O, _, _, _, hf, n, hn, ht, hg, hg', _⟩ := pairedOrigins a a P P hp hr
    hU.pinning hU.pinning (Equiv.refl _) (fun _ => rfl) hπ hπ
  exact ⟨A, B, P, W, t, O, n, hn, ht, hg, hg', hf, O.familyTest_unit U⟩

end Langlands.Endoscopy.Weighted.Facet.TestPinning
