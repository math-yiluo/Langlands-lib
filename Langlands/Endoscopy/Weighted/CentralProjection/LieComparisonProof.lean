import Langlands.Endoscopy.Weighted.CentralProjection.LieComparison
import Langlands.Endoscopy.Weighted.CentralProjection.ClassSumProof
import Langlands.Endoscopy.Weighted.CentralProjection.IwasawaVerticesProof
import Langlands.Endoscopy.Weighted.CentralProjection.StableClassesProof
import Langlands.Endoscopy.Weighted.CentralProjection.LieFactorsProof

/-! # Specializing the weighted partition to Lie class sums -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralProjection

open MeasureTheory MulAction ActionOrbital QuotientIntegration
open scoped CategoryTheory.MonObj

universe u v w a b g h l x r l' x' r' t

set_option maxHeartbeats 1800000 in
theorem lieComparison : LieComparisonStatement.{u,v,w,a,b,g,h,l,x,r,l',x',r',t} := by
  intro F _ _ _ _ Γ _ P _ A B _ _ _ _ _ _ _ _ _ C E _ j _ z d W hc hm p₀ U U' hu hcu htest
  let f := fun b => z + d b
  let M := C.family.incl.range
  let := Fintype.ofFinite C.model.Classes
  let := Fintype.ofFinite E.model.Classes
  obtain ⟨hx, hreg, hproj⟩ := stableClasses.{v,g,a,l,x,h,b,l',x',t} C.model
  obtain ⟨hf, hxy⟩ := hproj E.model f W.projection
  have hy : ClassRepresentatives (M.comap j) E.model.locus E.model.point := by
    rw [show M.comap j = _ from W.preimage]
    exact (stableClasses.{v,h,b,l',x',0,0,0,0,0} E.model).1
  have he (k : E.G) (y : B) : f (k • y) = j k • f y := by
    obtain ⟨e, he⟩ := W.adjoint (j k)
    unfold f
    rw [← he, map_add, he, he, W.fixed, W.action]
  have ht := hreg W.regular
  obtain ⟨⟨D⟩, hpart⟩ := classPartition j M W.generates f hf he C.model.locus E.model.locus
    hxy C.model.point E.model.point hx hy ht
  let hs (c) := (hpart D c).choose
  let haar (c) (s : Fiber D.p c) := (hm c s.val (D.a s.val) (D.eqn_fiber s) (hs c s)).some
  have hv (c) := iwasawaVertices.{u,g,h,w,r,r'} C.family p₀ C.dm C.π
    (stabilizer C.G (C.model.point c)) (ht c)
  have hvs (s : E.model.Classes) : stabilizer E.G (E.model.point s) ≤ E.family.incl.range := by
    refine le_trans ?_ W.preimage.le
    intro k hk
    have H := (hs (D.p s) ⟨s, rfl⟩ k).mp hk
    have hmem := ht _ H
    have hleft := (D.a s).property
    change j k ∈ M
    have H' := M.mul_mem (M.inv_mem hleft) (M.mul_mem hmem hleft)
    simpa [mul_assoc] using H'
  have htrans (s : E.model.Classes) (k : E.G) :
      ∃ t : C.V, ∀ p, C.vertices p₀ (D.p s) (Quotient.mk _ (D.a s * j k)) p =
        t + W.realMap (E.vertices p₀ s (Quotient.mk _ k) p) := by
    refine ⟨0, fun p => ?_⟩
    rw [zero_add]
    exact (hv _).2.2.2 E.family j W.levi W.compatible E.π W.realMap W.height
      _ (hvs s) _ (D.a s).property k p
  have hint (c : C.model.Classes) :
      Integrable (arthurIntegrand C.dm (C.vertices p₀ c)
        (orbitFunction C.G (C.model.point c) (unitTest U))) (C.ν c) := by
    obtain ⟨s, _⟩ := ((hpart D c).choose_spec (Quotient.mk _ 1)).exists
    have := (haar c s).rt
    have := (haar c s).compatible.regular
    have := leftQuotient_locallyCompactSpace (stabilizer C.G (C.model.point c))
    exact lieFactors.{g,a,0,w,r}.2 C.G (C.model.point c) (hc c) (C.ν c) C.dm (C.vertices p₀ c)
      C.family.K (hv c).2.2.1 U hu hcu
  have hd : Function.Injective d := fun _ _ h => hf (congrArg (z + ·) h)
  have hdisc (s : E.model.Classes) :
      lieDiscriminantFactor F (C.model.point (D.p s)) = lieDiscriminantFactor F (E.model.point s) := by
    obtain ⟨e, he⟩ := W.adjoint (D.a s).val⁻¹
    unfold lieDiscriminantFactor
    rw [lieFactors.{u,a,b,0,0}.1 F d hd W.spans z W.central e _ (E.model.point s)
      ((he _).trans (D.eqn s))]
  have H := classSum j W.continuous M W.generates f hf he C.model.locus E.model.locus hxy
    C.model.point E.model.point hx hy ht D C.ν E.ν haar C.dm E.dm W.realMap W.measure
    (C.vertices p₀) (E.vertices p₀) htrans U U' htest hint
    (fun c => (lieDiscriminantFactor F (C.model.point c) : ℂ))
  simpa only [LieSide.value, lieClassSum, one_mul, weightedLieIntegral, hdisc] using H

end Langlands.Endoscopy.Weighted.CentralProjection
