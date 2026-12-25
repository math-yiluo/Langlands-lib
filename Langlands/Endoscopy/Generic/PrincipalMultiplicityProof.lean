import Langlands.Endoscopy.Generic.PrincipalMultiplicity
import Langlands.Endoscopy.Generic.PacketMultiplicityProof
import Langlands.Endoscopy.Generic.PrincipalRegularProof
import Langlands.Endoscopy.Generic.OuterExpansionProof
import Langlands.Endoscopy.Tempered.GermDilationProof
import Langlands.Endoscopy.Tempered.OrbitalSeparationProof
import Langlands.Endoscopy.Tempered.RegularCoefficientProof

/-! # Principal transfer on the entire packet -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter Whittaker Tempered ECR
open scoped _root_.Topology

universe u v w i g r o t a h x k l j m n p q

private theorem chart_unique {Y G : Type*} [TopologicalSpace Y] [TopologicalSpace G]
    {e : OpenPartialHomeomorph Y G} {φ : SchwartzBruhat Y} {b b' : SchwartzBruhat G}
    (h : InChart e φ b) (h' : InChart e φ b') : b = b' := by
  ext x
  by_cases hx : x ∈ e.target
  · simpa only [e.right_inv hx] using
      (h.2.2 _ (e.map_target hx)).trans (h'.2.2 _ (e.map_target hx)).symm
  · have hz : b x = 0 := Classical.byContradiction fun hne => hx (h.2.1 hne)
    have hz' : b' x = 0 := Classical.byContradiction fun hne => hx (h'.2.1 hne)
    exact hz.trans hz'.symm

set_option maxHeartbeats 800000 in
theorem principalMultiplicity : PrincipalMultiplicityStatement.{u,v,w,i,g,r,o,t,a,h,x,k,l,j,m,n,p,q} := by
  intro C S P packet L H _ X _ O _ A D c d z Δ F _ _ _ _ _ ψ G _ _ _ _ _ _ _ _ _ μ _ _ _
    I _ ρ J _ M _ b f s B π R T B₀ hf ho hs hB hproj hR hE hD hA hadj htr hnorm j
  have he : Expands μ ρ (M.expansion s B) := by
    obtain ⟨B', hB', _, hr, hg, he⟩ := germDilation ψ M.symm M.nondeg M.dY μ ρ M.D M.e s
      M.zero M.one hs M.reg M.lower M.germ
    refine ⟨hr, hg, fun i y => ?_⟩
    filter_upwards [hB.1 y, hB' y, he i y] with n hn hn' h
    exact (congrArg (Character.distribution μ (ρ.rep i) (ρ.adm i)) (chart_unique hn hn')).trans h
  have hlim : (B₀.projected π).HasLimit T (fun j => ∑ i, M.D.coeff i j) := by
    intro y
    rcases hproj with heq | ⟨a, τ, heq, hc⟩
    · rw [heq]
      simpa only [CharacterFamily.weighted, one_smul, one_mul] using!
        regularLimit μ ρ (fun _ => 1) (M.expansion s B) he y
    · simp only [RegularChart.projected, heq]
      have he' := (outerExpansion μ ρ (M.expansion s B) a τ he hc).1
      simpa only [CharacterFamily.weighted, one_smul, one_mul] using!
        regularLimit μ ρ (fun _ => 1) _ he' y
  obtain ⟨_, meas, opens, orbitμ, finite, disjoint, nz, integral⟩ := ho
  have hreg : LinearIndependent ℂ (B₀.projected π).regular :=
    orbitalSeparation ψ M.symm M.nondeg M.dY G M.x orbitμ M.D.regular disjoint nz integral
  have ht := (principalRegular packet L R D T A (B₀.projected π) c (fun j => ∑ i, M.D.coeff i j)
    d z Δ hR hE hD hlim hA hreg hadj htr j).2 hnorm
  refine ⟨ht, fun U χ hl => ?_⟩
  obtain ⟨_, _, h⟩ := packetMultiplicity M f j U χ hf hl
  exact h ht

end Langlands.Endoscopy.Generic
