import Langlands.Endoscopy.Rigid.FundamentalTorusStatement
import Langlands.Endoscopy.Rigid.FundamentalTorusNonarchimedean
import Langlands.Endoscopy.Rigid.FundamentalTorusQuadratic
import Langlands.Endoscopy.Rigid.ArchimedeanGalois
import Langlands.Endoscopy.Rigid.ReductiveQuotientProof
import Langlands.Endoscopy.Rigid.DerivedCentreStructure
import Langlands.Endoscopy.Rigid.IsocrystalFactorCocycle
import Langlands.GroupScheme.CentralIsogeny.TorusLift
import Langlands.GroupScheme.Torus.FiniteHomMaximalTorusReflectionProof

/-! # Surjectivity of first cohomology from a maximal torus of a central quotient -/

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open LocalDuality ArchimedeanGalois
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- Lift a prescribed maximal torus of the quotient, keeping the original central subgroup. -/
theorem ReductiveObject.IsValid.exists_torus_over [CharZero F] {X : ReductiveObject F}
    (hX : X.IsValid K) {B : CommGroupScheme (Spec (CommRingCat.of F))}
    {j : B.toGrp ⟶ X.Gbar} (hj : IsMaximalTorus j) :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ X.G)
      (z : X.Z ⟶ S.toGrp) (r : S ⟶ B), IsMaximalTorus i ∧ z ≫ i = X.z ∧
      i ≫ X.q = CommGroupScheme.groupHom r ≫ j ∧
      (TorusObject.mk X.Z S B z r).IsValid K := by
  have := hX.reductive.isAffineHom
  have hq := hX.isCentralIsogeny
  obtain ⟨S, i, p, hS, hi, hp, hs⟩ := hq.exists_isogeny_torus_lift B j hj.1 hj.2.1
  let r : S ⟶ B := Additive.ofMul p
  have hmax := finiteHomMaximalTorusReflection F _ _ hX.reductive hX.reductive_bar X.q
    hq.isFinite S B i j r hS hi hj hp.2.2 hs
  obtain ⟨z, hz⟩ := hX.central.exists_hom_factor_maximalTorus hX.reductive i hmax
  refine ⟨S, i, z, r, hmax, hz, hs, hS, hj.1, ?_, hX.finite, ?_, ?_⟩
  · have : Mono (z.hom.hom ≫ i.hom.hom) := by
      rw [← Grp.comp_hom_hom, hz]
      exact hX.mono
    exact mono_of_mono z.hom.hom i.hom.hom
  · have := IsAlgClosure.isAlgClosed (R := F) (K := K)
    have : IsFinite p.hom.hom.left := hp.1
    have : Surjective p.hom.hom.left := hp.2.2
    exact affinePointsTarget_surjective_of_isAlgClosed K p
  · intro t
    have : Mono i.hom.hom.left := hi.mono
    have : Mono i.hom.hom := Over.mono_of_mono_left _
    have : Mono j.hom.hom.left := hj.2.1.mono
    have : Mono j.hom.hom := Over.mono_of_mono_left _
    change affinePointsTarget _ p (CommAlgCat.of F K) t = 1 ↔ t ∈ pointSubgroup K z
    have hk := hX.ker (affinePointsTarget _ i (CommAlgCat.of F K) t)
    rw [affinePointsTarget_apply, affinePointsTarget_apply, Category.assoc,
      ← Grp.comp_hom_hom, hs, Grp.comp_hom_hom, ← Category.assoc] at hk
    rw [affinePointsTarget_apply, ← cancel_mono j.hom.hom, MonObj.one_comp, hk]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, (cancel_mono i.hom.hom).mp ?_⟩
      rw [affinePointsTarget_apply, Category.assoc, ← Grp.comp_hom_hom, hz]
      exact ha
    · rintro ⟨a, rfl⟩
      refine ⟨a, ?_⟩
      rw [affinePointsTarget_apply, affinePointsTarget_apply, Category.assoc,
        ← Grp.comp_hom_hom, hz]

/-- Choose one maximal torus for all classes over the given local field. -/
theorem exists_maximalTorus_surjective_schemeH1Map
    (hF : (∃ (v : ValuativeRel F) (t : TopologicalSpace F),
      @IsNonarchimedeanLocalField F _ v t ∧ CharZero F) ∨
      Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G) :
    ∃ (B : CommGroupScheme (Spec (CommRingCat.of F))) (j : B.toGrp ⟶ G),
      IsMaximalTorus j ∧ Function.Surjective (schemeH1Map F K j) := by
  rcases hF with ⟨v, t, hv, _⟩ | he | he
  · obtain ⟨a, ha⟩ := exists_ellipticChoice_of_reductive F K G hG
    exact ⟨a.torus, a.inclusion, a.isMaximal, surjective_schemeH1Map_of_elliptic F K G hG a ha⟩
  · let e := Classical.choice he
    have : CharZero F := e.toRingHom.charZero
    have : IsAlgClosed K := isAlgClosed_of_real e
    have hdeg : Module.finrank F K = 2 := by
      have hcomm : (algebraMap ℝ ℂ).comp e.toRingHom =
          (complexEquiv (K := K) e).toRingHom.comp (algebraMap F K) :=
        RingHom.ext fun x => (toComplex_algebraMap e x).symm
      exact (Algebra.finrank_eq_of_equiv_equiv e _ hcomm).trans Complex.finrank_real_complex
    have : FiniteDimensional F K := FiniteDimensional.of_finrank_pos (by rw [hdeg]; decide)
    have hGK := connectedReductiveFieldExtensionStatement F K G hG
    obtain ⟨B, j, hj⟩ := exists_quadraticOppositeBorelTorus hdeg hG hGK.isQuasiSplit_of_isAlgClosed
    exact ⟨B, j, hj.2.1, hj.surjective_schemeH1Map hG⟩
  · let e := Classical.choice he
    let a := AlgebraicFundamentalGroup.chosenChoice F G hG
    refine ⟨a.torus, a.inclusion, a.isMaximal, ?_⟩
    rintro ⟨x, c, _, rfl⟩
    let d : TwistedConjugacy.Cocycle (K ≃ₐ[F] K)
      (affinePoints a.torus.toGrp (CommAlgCat.of F K)) := ⟨fun _ => 1, by simp⟩
    refine ⟨lcClass d (IsLocallyConstant.const 1), Subtype.ext (Quotient.sound ⟨1, ?_⟩)⟩
    intro σ
    have h1 : c.val 1 = 1 := by
      apply mul_left_cancel (a := c.val 1)
      simpa only [one_mul, one_smul, mul_one] using (c.property 1 1).symm
    change c.val σ = (1 : G.affinePoints (CommAlgCat.of F K))⁻¹ *
      affinePointsTarget a.torus.toGrp a.inclusion (CommAlgCat.of F K) 1 * σ • 1
    rw [eq_one_of_complex e σ, h1, map_one, inv_one, one_smul, one_mul, one_mul]

/-- Kottwitz's surjectivity in the existence form for a finite central quotient. -/
theorem fundamentalTorusH1Surjective : FundamentalTorusH1SurjectiveStatement.{u} := by
  intro F K _ _ _ _ hF X hX
  have : CharZero F := by
    rcases hF with ⟨_, _, _, h⟩ | he | he
    · exact h
    · exact (Classical.choice he).toRingHom.charZero
    · exact (Classical.choice he).toRingHom.charZero
  obtain ⟨B, j, hj, hsurj⟩ := exists_maximalTorus_surjective_schemeH1Map (K := K) hF hX.reductive_bar
  obtain ⟨S, i, z, r, hi, hz, hs, hT⟩ := hX.exists_torus_over hj
  exact ⟨⟨X.Z, S, B, z, r⟩, hT, i, j, 𝟙 X.Z, hz.trans (Category.id_comp X.z).symm,
    hs.symm, hi, inferInstanceAs (IsIso (𝟙 X.Z)), hsurj⟩

end Langlands.Endoscopy.Rigid
