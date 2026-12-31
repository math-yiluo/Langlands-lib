import Langlands.Endoscopy.TwistedTransferFactor.FactorLaws
import Langlands.Endoscopy.TwistedTransferFactor.OrbitChangeProof
import Langlands.Endoscopy.TwistedTransferFactor.CovarianceProof
import Langlands.Endoscopy.TwistedTransferFactor.RawProof

/-! # From comparisons of the factors to stable and rational variation

With `TransferFactor.Toral.IsTorusCorrespondence` in the geometric datum, the rational
calculation applies the normalized orbit change. The result therefore uses the same two
characters as the multiplier of that datum.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer HarmonicAnalysis

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {F : Type u} [Field F]

private theorem SameOrbitTerm.value {x y : RootTerm F} (h : SameOrbitTerm x y) :
    x.value = y.value := by
  obtain ⟨e, ht, hs, hn, ha, hχ⟩ := h
  unfold RootTerm.value
  rw [hχ]
  apply congrArg y.χ
  apply Units.ext
  change e (rootArgument x.typeTwo x.dualNorm x.norm x.a) =
    rootArgument y.typeTwo y.dualNorm y.norm y.a
  simp only [ht, hs, rootArgument, apply_ite e, map_one, map_sub, map_add, map_div₀,
    map_pow, hn, ha]

private theorem conj_self (G : GroupScheme (Spec (CommRingCat.of F))) (α : G ≅ G)
    (p : rationalPoints G) : (rationalTwist α).conj 1 p = p := by
  rw [TwistedSpace.conj, inv_one, (rationalTwist α).one_left, (rationalTwist α).right_one]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J}
  {N : NormData α θ} {E : Auxiliary θ φ} {M : GeometricDatum N E}
  {X : M.Terms} {A : ∀ y : N.Pairs E, M.SourceData y.val.2}

omit [CharZero F] in
private theorem third_diagonal (ht : X.relativeTerms.data.Transitive) (y : N.Pairs E) :
    (X.cycles y y).pairing.pair (X.cycles y y).geometric (X.cycles y y).dual = 1 := by
  have he : (X.cycles y y).deltaImp = 1 := mul_left_cancel ((ht y y y).trans (mul_one _).symm)
  exact inv_eq_one.mp he

private theorem relative_change (h : X.AlongOrbits A) (n : Convention)
    (ht : X.relativeTerms.data.Transitive) (y x : N.Pairs E) c
    (hc : geometricConjugate φ (E.includeCenter c * y.val.1.val) x.val.1.val)
    (z) (hz : (A y).B.IsInv x.val.2 z) :
    X.relativeTerms.relative n x y = (M.lambda n c)⁻¹ * n.thirdMultiplier ((A y).value z) := by
  have k := ((sourceInvariant (A y).B).1 _).mpr ⟨z, hz⟩
  obtain ⟨hi, ⟨e, he⟩, z', hz', hcomp⟩ := h y x c hc k
  have hI : X.relativeTerms.splitting x = X.relativeTerms.splitting y := hi
  have hII : X.relativeTerms.II x = X.relativeTerms.II y :=
    Fintype.prod_equiv e _ _ fun i => (he i).value
  have ho := orbitChange (A y)
  have hIII : X.relativeTerms.III x y = (A y).value z * M.lambda .prime c := by
    have h' := ho.2.1 _ _ hz' _ _ _ hcomp
    rw [third_diagonal ht y, one_mul, ho.1 _ _ _ hz' hz] at h'
    exact h'
  rw [← ho.2.2.1]
  cases n <;> simp only [RelativeTerms.relative, hI, hII, hIII, div_self', one_mul, mul_one,
    inv_one, Convention.thirdMultiplier]

private theorem rational_ratio (h : X.AlongOrbits A) (n : Convention) (hn : ∀ y, (A y).Normalized)
    (ht : X.relativeTerms.data.Transitive) : RatioLaw N E X.relativeTerms n (M.multiplier n) := by
  intro y x c g hc hg
  obtain ⟨z, hz⟩ := ((sourceInvariant (A y).B).1 _).mp (rational_geometric α g y.val.2)
  have hz' : (A y).B.IsInv x.val.2 z := hg ▸ hz
  exact (relative_change h n ht y x c hc z hz').trans
    ((orbitChange (A y)).2.2.2 (hn y) g z hz n c)

private theorem stabilizer {p : rationalPoints G} {B : M.SourceData p}
    (hn : B.Normalized) (n : Convention) (h : rationalPoints G)
    (hh : (rationalTwist α).conj h p = p) : M.omega n h = 1 := by
  obtain ⟨z, hz⟩ := ((sourceInvariant B.B).1 _).mp (rational_geometric α h p)
  have hz' : B.B.IsInv ((rationalTwist α).conj 1 p) z := by simpa only [conj_self, hh] using hz
  have ho := (orbitChange B).2.2.2 hn
  have e := (ho h z hz n 1).symm.trans (ho 1 z hz' n 1)
  exact (mul_left_cancel e).trans (map_one _)

theorem factorLaws : FactorLawsStatement.{u} := by
  intro F _ _ _ _ _ G H J _ _ _ _ α θ φ N E M X A h n
  let R := X.relativeTerms
  have cov := covariance N E M.reductive M.finiteOrder R n
  have trans := (raw N E M.reductive M.finiteOrder R n).2.2.2.1
  refine ⟨relative_change h n, ?_, ?_⟩
  · intro Δ hΔ
    have ht := trans.mpr ⟨Δ, hΔ⟩
    have both (y : N.Pairs E) (ε : Regular φ) (q : Regular α) c
        (hc : geometricConjugate φ (E.includeCenter c * y.val.1.val) ε.val)
        (z) (hz : (A y).B.IsInv q.val z) : Δ ε q =
          ((M.lambda n c)⁻¹ * n.thirdMultiplier ((A y).value z) : ℂˣ).val *
            Δ y.val.1 (sourcePoint N E y) := by
      have k := ((sourceInvariant (A y).B).1 _).mpr ⟨z, hz⟩
      apply ((cov.2 Δ hΔ).1 y.val.1 ε (sourcePoint N E y) q c
        ((M.lambda n c)⁻¹ * n.thirdMultiplier ((A y).value z)) hc k).mpr
      intro _ hq
      exact relative_change h n ht y ⟨(ε, q.val), hq⟩ c hc z hz
    refine ⟨both, ?_⟩
    intro y q z hz
    have hc : geometricConjugate φ (E.includeCenter 1 * y.val.1.val) y.val.1.val := by
      rw [map_one, one_mul]
      simpa only [conj_self] using rational_geometric φ 1 y.val.1.val
    simpa only [map_one, inv_one, one_mul] using both y y.val.1 q 1 hc z hz
  · intro hn
    refine ⟨fun Δ hΔ => ((cov.2 Δ hΔ).2 _).mpr (rational_ratio h n hn (trans.mpr ⟨Δ, hΔ⟩)),
      ?_, fun y => stabilizer (hn y) n⟩
    intro _ _ _ D S hd hs b hb
    apply (cov.1 D S b hb).mpr
    rw [hd, hs]
    exact rational_ratio h n hn (((absolute R).2.2.1 n).mpr ⟨b, hb⟩)

end Langlands.Endoscopy.TwistedTransferFactor
