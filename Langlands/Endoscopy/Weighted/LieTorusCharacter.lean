import Langlands.Endoscopy.LocalDuality.TorusDualityProof

/-! # The Lie transfer character of a centralizer torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open LocalDuality TwistedConjugacy ClassFieldTheory.Local GaloisCohomology.Local Tate
open Representation Multiplicative groupCohomology
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.MonoidalCategory

universe u

variable (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
  (s : fixedDual (torusAction F K T))

/-- Inverse of the torus pairing, for a transporter taking the base point to the
point of evaluation as in Kottwitz's equation (5.1). -/
def lieTorusCharacter (hT : IsTorus T.toGrp) (s : fixedDual (torusAction F K T)) :
    TorusH1 F K T →* ℂˣ :=
  ((torusDuality F K T hT).1.2.2.2.exists.choose (component (torusAction F K T) s))⁻¹

theorem lieTorusCharacter_eq_iff (y : TorusH1 F K T) (v : ℂˣ) :
    lieTorusCharacter F K T hT s y = v ↔ HasTorusValue F K T s y v⁻¹ := by
  rw [← (torusDuality F K T hT).1.2.2.2.exists.choose_spec s y v⁻¹]
  exact inv_eq_iff_eq_inv

variable (E : Type u) [Field E] [Algebra F E] [Algebra E K] [IsScalarTower F E K]
  [FiniteDimensional F E] [IsGalois F E]

/-- Evaluate the Lie character directly on the inflated norm-zero cochain
constructed from a local fundamental class and a cocharacter of trace zero. -/
theorem lieTorusCharacter_normZero (hE : IsSplitTorus (baseChanged F E T).toGrp)
    [Fintype (E ≃ₐ[F] E)] (a : cocycles₂ (unitsRepresentation F E))
    (ha : IsFiniteFundamentalClass F E K (H2π _ a)) (x : latticeRepresentation F E T)
    (hx : (∑ g : E ≃ₐ[F] E, (latticeRepresentation F E T).ρ g x) = 0)
    (c : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K)))
    (hc : IsLocallyConstant c.val)
    (he : ∀ σ : K ≃ₐ[F] K, c.val σ = GaloisPoint.relativeExtend F E K T.toGrp
      (coefficientEvaluation F E T (normZeroCochain (unitsRepresentation F E)
        (latticeRepresentation F E T) a x (σ.restrictNormal E))).toMul) :
    lieTorusCharacter F K T hT s (lcClass c hc) =
      (s.val (ofAdd (cocharacterLattice.towerExtension F E K T x)))⁻¹ := by
  let A := unitsRepresentation F E
  let D := latticeRepresentation F E T
  have : Module.Free IntegralScalar.{u} D := latticeRepresentation_free F E T hE
  have : Module.Finite IntegralScalar.{u} D :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F E T hE
  have hclass := localTateClass finiteInvariantStatement F E K _ ha
  obtain ⟨_, e, he', _⟩ := finiteTensor freeTensorCup normZeroCocycle (E ≃ₐ[F] E) A D _ hclass
  obtain ⟨p, hp, _⟩ := torusSplitting F E K T hT hE
  let q := cocharacterLattice.towerExtension F E K T
  let χ : fixedDual (integralAction D) :=
    ⟨s.val.comp q.toMultiplicative, by
      intro g ν
      have surj : Function.Surjective (fun σ : K ≃ₐ[F] K => σ.restrictNormal E) :=
        AlgEquiv.restrictNormalHom_surjective K
      obtain ⟨σ, rfl⟩ := surj g
      change s.val (ofAdd (q ((integralAction D) (σ.restrictNormal E) ν))) = s.val (ofAdd (q ν))
      have eq := cocharacterLattice.towerExtension_galois F E K T hE (σ.restrictNormal E) σ
        (fun u => (σ.restrictNormal_commutes E u).symm) ν
      exact (congrArg (fun y => s.val (ofAdd y)) eq).trans (s.property σ _)⟩
  have ht : Coinvariants.mk (integralAction D) x ∈ Submodule.torsion ℤ _ := by
    apply (Submodule.mem_torsion_iff _).mpr
    refine ⟨⟨(Fintype.card (E ≃ₐ[F] E) : ℤ), mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, ?_⟩
    change (Fintype.card (E ≃ₐ[F] E) : ℤ) • Coinvariants.mk (integralAction D) x = 0
    have h := congrArg (Coinvariants.mk (integralAction D)) hx
    have hf (g : E ≃ₐ[F] E) : Coinvariants.mk (integralAction D) ((latticeRepresentation F E T).ρ g x) =
        Coinvariants.mk (integralAction D) x := Coinvariants.mk_self_apply _ g x
    simpa only [map_sum, hf, Finset.sum_const, Finset.card_univ, map_zero, natCast_zsmul] using h
  let ξ : TorsionCoinvariants (integralAction D) := ⟨_, ht⟩
  obtain ⟨z, hz, hz'⟩ := (he' a rfl ξ x rfl).2
  obtain ⟨⟨b, hb⟩, hcup⟩ := exponentialCup normZeroCocycle (E ≃ₐ[F] E) A D χ
  rw [lieTorusCharacter_eq_iff, inv_inv]
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hE, p, hp, χ, (fun _ => rfl), b, hb, z, ?_, ?_⟩
  · obtain ⟨c', hc', hσ, hp'⟩ := hp z
    have hcc : c' = c := by
      apply Subtype.ext
      funext σ
      rw [hσ, he]
      exact congrArg (fun w => GaloisPoint.relativeExtend F E K T.toGrp
        (coefficientEvaluation F E T w).toMul) (congrFun hz (σ.restrictNormal E))
    subst c'
    exact hp'
  · have ha' : finiteInvariant F E K (H2π A a) =
        rationalClass (1 / (Fintype.card (E ≃ₐ[F] E) : ℚ)) := by
      rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
      exact ha
    exact hcup (finiteInvariant F E K) a ha' e (he' a rfl) b hb ξ z hz'

end Langlands.Endoscopy.Weighted
