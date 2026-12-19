import Langlands.GroupScheme.Rational.SplitTorusRootNegationStatement
import Langlands.GroupScheme.Rational.RelativeRootNegationProof
import Langlands.GroupScheme.Rational.SplitTorusImageDominant
import Langlands.GroupScheme.Torus.WeightRestriction

/-! # Negation stability of the roots of an arbitrary split torus: proof -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- The actual relative roots of a closed split subtorus of a connected reductive
group are stable under negation. -/
theorem neg_mem_relativeRoots_of_isSplitSubtorus {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} (hG : IsConnectedReductive G)
    {T : CommGroupScheme (Spec (CommRingCat.of k))} {i : T.toGrp ⟶ G}
    (hi : IsSplitSubtorus i) :
    haveI := hG.isAffineHom
    ∀ α ∈ relativeRoots i, -α ∈ relativeRoots i := by
  have := hG.isAffineHom
  have := hG.smooth
  obtain ⟨M, j, hj, f, hf⟩ :=
    exists_maximalTorus_extension_of_finiteType G i hi.1.isTorus hi.2
  obtain ⟨K, _, _, hMK⟩ := hj.1
  let b := algebraBaseMap k K
  let G_K := (GroupScheme.baseChange b).obj G
  let M_K := (CommGroupScheme.baseChange b).obj M
  have hGK : IsConnectedReductive G_K := connectedReductiveFieldExtensionStatement k K G hG
  have := hGK.isAffineHom
  have hjK : IsMaximalTorus (T := M_K) ((GroupScheme.baseChange b).map j) :=
    (maximalTorusBaseChange k K G M j hj.1 hj.2.1).mp hj
  have hneg : ∀ α ∈ roots (f ≫ j), -α ∈ roots (f ≫ j) :=
    roots_negation_of_splittingField_restriction hi.1 hMK (Additive.ofMul f) j
      (fun _ hβ => neg_mem_roots_of_split_maximalTorus hGK hMK _ hjK hβ)
  change ∀ α ∈ roots i, -α ∈ roots i
  rwa [hf] at hneg

/-- Over every field, the actual relative roots of any homomorphism from a split
torus into a connected reductive group are stable under negation: factor it through
its image, a closed split subtorus, and restrict the roots of the image. -/
theorem splitTorusRootNegation : SplitTorusRootNegationStatement.{u} := by
  intro k _ G hG T hT i
  have := hG.isAffineHom
  have := hG.smooth
  let d := hT.dominantFactorization i
  have himage := neg_mem_relativeRoots_of_isSplitSubtorus hG d.isSplitSubtorus
  intro α hα
  change α ∈ roots i at hα
  change -α ∈ roots i
  rw [← d.factor_comp] at hα ⊢
  exact neg_mem_roots_comp d.isSplitSubtorus.1 hT (Additive.ofMul d.factor) d.inclusion
    himage hα

end Langlands.GroupScheme
