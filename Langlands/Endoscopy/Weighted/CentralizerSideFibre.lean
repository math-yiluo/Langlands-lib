import Langlands.Endoscopy.Weighted.CentralizerReflection
import Langlands.GroupScheme.Lie.WeightFibreCharacter
import Langlands.GroupScheme.Rational.CentralizerRootSupport
import Langlands.GroupScheme.Dynamic.BaseRepresentabilityProof
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.RepresentedSubgroup

/-! # Weight-fibre sums of a wall cocharacter are orthogonal to the wall direction -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace TensorProduct

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w

namespace RootRealization

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}
  (Rr : RootRealization i R) {A : CommGroupScheme (Spec (CommRingCat.of F))}

/-- **Weight-fibre sums at a wall cocharacter are orthogonal to the wall direction.** Let `S`
and `S'` be chambers of the Levi space `𝔞` of a subtorus `f : A → A₀`, adjacent along `v`, and
let `q` be a cocharacter of `A` whose vector is orthogonal to `v`. Let `d` be a vector of the
realized subspace computing the character `∑_{(q ∘ f) ∘ α = β} dim 𝔤_α · α` of `A₀`. This is
the restriction to `A₀` of the determinant of the centralizer of `q ∘ f` acting on the
`β`-weight space of `q ∘ f`. Then `d` is orthogonal to `v`. -/
theorem inner_eq_zero_of_wall (hG : IsConnectedReductive G) (hR : Rr.RealizesReflections)
    (f : A ⟶ A₀) (hlevi : IsLeviSpace R (Rr.subtorusSpace f)) {S S' : Finset E}
    (hS : S ∈ parabolics R (Rr.subtorusSpace f))
    {v : Rr.subtorusSpace f} (hv : IsAdjacentAlong R (Rr.subtorusSpace f) S S' v)
    (q : cocharacterLattice A) (hqv : ⟪(v : E), Rr.vector (q ≫ f)⟫ = 0)
    (β : characterLattice (Gm (Spec (CommRingCat.of F)))) {d : E} (hdsp : d ∈ Rr.space)
    (hd : ∀ ν : cocharacterLattice A₀, ⟪d, Rr.vector ν⟫ =
      (latticePairing A₀ (∑ᶠ (α : characterLattice A₀) (_ : (q ≫ f) ≫ α = β),
        (Module.finrank F (weightSpace i α) : ℤ) • α) ν : ℝ)) :
    ⟪d, (v : E)⟫ = 0 := by
  classical
  have : Smooth G.X.hom := hG.smooth
  -- The centralizer `Z` of `μ = q ∘ f ∘ i`, with `A₀ → Z` lifting `i`.
  obtain ⟨Z, iZ, hZcl, -, hZ⟩ :=
    (dynamicBaseRepresentability _ G (CommGroupScheme.groupHom (q ≫ f) ≫ i)).2.2
  have : IsClosedImmersion iZ.hom.hom.left := hZcl
  have : IsAffineHom Z.X.hom := by
    rw [← iZ.hom.hom.w]
    infer_instance
  have hle : SubgroupFunctor.range i ≤
      Dynamic.centralizer (CommGroupScheme.groupHom (q ≫ f) ≫ i) :=
    range_le_centralizer_groupHom_comp i (q ≫ f)
  let s : A₀.toGrp ⟶ Z := hZ.liftOfLE i hle
  have hs : s ≫ iZ = i := SubgroupFunctor.IsRepresentedBy.liftOfLE_comp hZ i hle
  -- `q ∘ f` is central in `Z`; `d` computes the weight-fibre character of `Z` at `β`.
  have hcen : IsCentral (CommGroupScheme.groupHom (q ≫ f) ≫ s) :=
    (isCentral_comp_iff_le_dynamicCentralizer hZ s hs (q ≫ f)).2 le_rfl
  have hres := weightFibreCharacter_restrict iZ (CommGroupScheme.groupHom (q ≫ f) ≫ s)
    isSplitTorus_gm hcen β A₀ s (q ≫ f) Rr.split rfl
  rw [hs] at hres
  have hdψ : ∀ ν : cocharacterLattice A₀, ⟪d, Rr.vector ν⟫ =
      (latticePairing A₀ (restrictCharacter s (weightFibreCharacter iZ
        (CommGroupScheme.groupHom (q ≫ f) ≫ s) isSplitTorus_gm hcen β)) ν : ℝ) := by
    intro ν
    rw [hd ν, ← hres]
    rfl
  -- Every root orthogonal to the vector of `q ∘ f` is orthogonal to `d`.
  have hkey : ∀ α ∈ R, ⟪Rr.vector (q ≫ f), α⟫ = 0 → ⟪d, α⟫ = 0 := by
    intro α hα hαq
    by_cases hαs : α ∈ Rr.space
    · exact Rr.inner_eq_zero_of_centralizerCharacter hR hα hαs hαq hZ s hs _ hdψ
    · have hpad : α ∈ Rr.pad := ((Rr.roots α).1 hα).resolve_right (fun h => hαs h.1)
      have hperp : α ∈ Rr.spaceᗮ := Rr.padSpan ▸ Submodule.subset_span hpad
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal hdsp hperp ▸ real_inner_comm d α
  -- `v` is the restriction of a root `α₀ ∈ S` orthogonal to the vector of `q ∘ f`.
  obtain ⟨α₀, hα₀S, hα₀v⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hv.1).1
  have hα₀ : α₀ ∈ R := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hα₀S
  have hmem : α₀ - (restrictedRoot (Rr.subtorusSpace f) α₀ : E) ∈ (Rr.subtorusSpace f)ᗮ :=
    (Rr.subtorusSpace f).sub_starProjection_mem_orthogonal α₀
  have h0 := Submodule.inner_right_of_mem_orthogonal (Rr.vector_mem_subtorusSpace f q) hmem
  rw [hα₀v, inner_sub_right, sub_eq_zero] at h0
  have hα₀q : ⟪Rr.vector (q ≫ f), α₀⟫ = 0 := by
    rw [h0, real_inner_comm, hqv]
  -- Pass from `v` to `α₀` through the Levi space.
  have hproj := inner_restrictedRoot_of_isLeviSpace hlevi (d := d)
    (fun α hα hαa => hkey α hα (by
      rw [real_inner_comm]
      exact hαa _ (Rr.vector_mem_subtorusSpace f q))) α₀
  rw [← hα₀v, hproj]
  exact hkey α₀ hα₀ hα₀q

end RootRealization

end Langlands.Endoscopy.Weighted
