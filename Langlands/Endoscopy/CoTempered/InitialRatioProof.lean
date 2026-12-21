import Langlands.Endoscopy.CoTempered.InitialLambdaProof
import Langlands.Endoscopy.CoTempered.InitialRatio
import Langlands.Endoscopy.CoTempered.InitialTensorProof
import Langlands.Endoscopy.CoTempered.InitialMonodromyProof
import Langlands.Endoscopy.CoTempered.InitialLambda

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Filter
open scoped _root_.Topology

universe u w

theorem initialRatio_of_tensor (hT : InitialTensorStatement.{u,u,w})
    (hL : InitialLambdaStatement.{u,w}) :
    InitialRatioStatement.{u,w} := by
  intro W _ X φ₀ H hp hφ
  obtain ⟨g, hg⟩ := hL X.F X.E _ _ H.ρ φ₀ (initialPositive φ₀) hp
    (Finset.filter_subset _ _) H.arthur H.standard
  let G : ComplexGL (X.h.val * X.a.val * X.b.val * X.n) := tensorGL (1,g)
  have hG (w) : G * artinLambda X.F X.E X.numerator w =
      artinLambda X.F X.E X.denominator w * G := by
    have hu : (1 : ComplexGL (X.h.val * X.a.val * X.b.val)) *
        artinLambda X.F X.E (associatedArtinRep X.conjugateGL) w =
        artinLambda X.F X.E (associatedArtinRep X.conjugateGL) w * 1 := by simp
    exact tensorGL_intertwine hu (hg w)
  have hN := (hT X.F X.E _ (associatedArtinRep X.ψ₀) H.τ H.ρ X.b H.first H.second H.gl).2
    φ₀ H.arthur
  have hD := (hT X.F X.E _ X.φπ₀ H.τ H.ρ X.b H.first H.second H.gl).1 _ H.standard
  have hq : 1 < (residueCardinality X.F X.E : ℝ) :=
    (fieldData X.F X.E).one_lt_residueCardinality_real
  have hz := (initialMonodromy φ₀ (initialPositive φ₀) _ H.spectrum X.b hq hp
    (Finset.filter_subset _ _) hφ).2
  filter_upwards [hz] with s hs
  rw [StarFactors.ratio, normalizedGamma_div.{u,u} X.F X.E X.numerator X.denominator X.ψE X.μ G hG,
    StarFactors.numerator, StarFactors.denominator, hN, hD]
  exact hs.2

theorem initialRatio : InitialRatioStatement.{u,w} :=
  initialRatio_of_tensor initialTensor initialLambda

end Langlands.Endoscopy.CoTempered
