import Langlands.Endoscopy.Weighted.PrimeToFixed
import Langlands.GroupScheme.FiniteOrderFixedReductiveStatement
import Langlands.GroupScheme.FiniteOrderFixedComponentStatement
import Langlands.GroupScheme.IdentityComponent.Transport
import Langlands.GroupScheme.RelativeIdentityComponent.OpenSubgroup
import Langlands.GroupScheme.Lie.SubgroupTangent
import Langlands.GroupScheme.Lie.SmoothDifferential
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.RelativeLevi.OppositeBorelLocalConstruction
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.AlgebraicGeometry.PointTopology.RationalSchemePoints
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Langlands.LocalField.CharZeroPadicRealization

/-! # The connected fixed group from reductivity and component-group torsion -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology Filter
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology

universe u

section Helpers

variable {k : Type u} [Field k]

private theorem rationalPoints_map_comp_apply'
    {H₁ H₂ H₃ : GroupScheme (Spec (CommRingCat.of k))}
    (f : H₁ ⟶ H₂) (g : H₂ ⟶ H₃) (x : rationalPoints H₁) :
    rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

/-- A homomorphism from a connected group scheme onto an open subgroup of a smooth affine
group scheme over a field is also a closed immersion: its range is the connected component
of the identity point. -/
theorem isClosedImmersion_of_isOpenImmersion_of_connectedSpace
    {D C : GroupScheme (Spec (CommRingCat.of k))} [ConnectedSpace D.X.left]
    [Smooth C.X.hom] [IsAffineHom C.X.hom]
    (j : D ⟶ C) [IsOpenImmersion j.hom.hom.left] : IsClosedImmersion j.hom.hom.left := by
  have hr : Set.range j.hom.hom.left = IdentityComponent.identitySet C :=
    subset_antisymm
      (IdentityComponent.range_subset_identitySet C j.hom.hom η[D.X] (IsMonHom.one_hom _))
      (RelativeIdentityComponent.identitySet_subset_range_of_open j)
  exact IsClosedImmersion.of_isPreimmersion _
    (hr ▸ (IdentityComponent.isClopen_identitySet C).isClosed)

/-- The tangent map of a power of an automorphism is the power of its tangent map. -/
theorem targetMapLinear_aut_pow {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (α : Aut G) (n : ℕ) :
    Lie.targetMapLinear (α ^ n).asIso.hom k = (Lie.targetMapLinear α.asIso.hom k) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Aut.one_asIso, Iso.refl_hom]
    apply LinearMap.ext
    intro x
    apply Additive.toMul.injective
    apply Subtype.ext
    change x.toMul.val ≫ (𝟙 G : G ⟶ G).hom.hom = x.toMul.val
    simp
  | succ n ih =>
    rw [pow_succ, Aut.mul_asIso, Iso.trans_hom, Lie.targetMapLinear_comp, ih, pow_succ,
      Module.End.mul_eq_comp]

/-- The tangent space of the fixed subgroup of an endomorphism `f` is the fixed subspace of
the tangent map of `f`. -/
theorem lie_endomorphismFixedSubgroup {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (f : G ⟶ G) :
    (endomorphismFixedSubgroup f).lie k = LinearMap.ker (1 - Lie.targetMapLinear f k) := by
  ext x
  rw [SubgroupFunctor.mem_lie, mem_endomorphismFixedSubgroup, LinearMap.mem_ker,
    LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  constructor
  · intro h
    apply Additive.toMul.injective
    apply Subtype.ext
    exact h.symm
  · intro h
    exact (congrArg (fun z => (Additive.toMul z).val) h).symm

end Helpers

/-- **Reduction of the connected fixed group statement.** Reductivity of the identity component
of the fixed points of a finite-order automorphism, together with the absence of prime-to-order
torsion in its component group, implies the full statement on the connected fixed group: its
existence, reductivity, closed rational points, tangent space and topologically unipotent
lifts. -/
theorem primeToFixed_of (h1 : FiniteOrderFixedReductiveStatement.{u})
    (h2 : FiniteOrderFixedComponentStatement.{u}) : PrimeToFixedStatement.{u} := by
  intro F _ _ _ _ _ G hG _hbound α m hm hpm hαm
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  have hmF : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  constructor
  · -- Existence: the identity component of a closed representative of the fixed subgroup.
    obtain ⟨C, c, hrep, hcl⟩ := endomorphismFixedSubgroup_isClosedRepresentable α.asIso.hom
    obtain ⟨hC, -⟩ := h1 F G hG α m hmF hαm C c hrep hcl
    let : Smooth C.X.hom := hC
    let : IsClosedImmersion c.hom.hom.left := hcl
    let : IsAffineHom C.X.hom := by
      have h : IsAffineHom (c.hom.hom.left ≫ G.X.hom) := inferInstance
      simpa only [Over.w] using h
    exact ⟨identityComponent C, identityComponentι C ≫ c, inferInstance, C, c,
      identityComponentι C, hrep, inferInstance, rfl⟩
  · rintro D i ⟨hconn, C, c, j, hrep, hopen, rfl⟩
    have hcl : IsClosedSubgroup c :=
      hrep.isClosedSubgroup_of_isClosedRepresentable
        (endomorphismFixedSubgroup_isClosedRepresentable α.asIso.hom)
    obtain ⟨hC, hred⟩ := h1 F G hG α m hmF hαm C c hrep hcl
    let : Smooth C.X.hom := hC
    let : IsClosedImmersion c.hom.hom.left := hcl
    let : IsAffineHom C.X.hom := by
      have h : IsAffineHom (c.hom.hom.left ≫ G.X.hom) := inferInstance
      simpa only [Over.w] using h
    let : IsAffine C.X.left := isAffine_of_isAffineHom C.X.hom
    let : IsClosedImmersion j.hom.hom.left :=
      isClosedImmersion_of_isOpenImmersion_of_connectedSpace j
    let e : D ≅ identityComponent C := IdentityComponent.isoOfIsOpenImmersion C j
    have hcli : IsClosedSubgroup (j ≫ c) :=
      IsClosedSubgroup.comp (show IsClosedImmersion j.hom.hom.left from inferInstance) hcl
    have hD : IsConnectedReductive D := hred.of_iso e
    refine ⟨hcli, hD, ?_⟩
    let : IsAffineHom D.X.hom := hD.isAffineHom
    let : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
    let : TopologicalSpace (rationalPoints D) := rationalPointTopology F D.X
    let : TopologicalSpace (rationalPoints C) := rationalPointTopology F C.X
    let : IsClosedImmersion (j ≫ c).hom.hom.left := hcli
    have : IsOpenUnits F := inferInstance
    have hcα : c ≫ α.asIso.hom = c :=
      (range_le_endomorphismFixedSubgroup_iff α.asIso.hom c).mp hrep.2.le
    -- Rational points of the open subgroup `D` form an open subgroup of those of `C`.
    have hjopen : IsOpenEmbedding (rationalPoints.map j) := by
      have h := isOpenEmbedding_rationalSchemePointMap F j.hom.hom
      rw [← rationalPointTopology_eq_rationalSchemeTopology F D.X,
        ← rationalPointTopology_eq_rationalSchemeTopology F C.X] at h
      exact h
    have hcemb : IsClosedEmbedding (rationalPoints.map c) :=
      isClosedEmbedding_rationalPointMap F c.hom.hom
    have hiemb : IsClosedEmbedding (rationalPoints.map (j ≫ c)) :=
      isClosedEmbedding_rationalPointMap F (j ≫ c).hom.hom
    -- The rational points of `D` are those of the identity component of `C`.
    have hrange : (rationalPoints.map j).range =
        (rationalPoints.map (identityComponentι C)).range := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        refine ⟨rationalPoints.map e.hom y, ?_⟩
        rw [← rationalPoints_map_comp_apply',
          IdentityComponent.isoOfIsOpenImmersion_hom_identityComponentι]
      · rintro ⟨y, rfl⟩
        refine ⟨rationalPoints.map e.inv y, ?_⟩
        rw [← rationalPoints_map_comp_apply', IdentityComponent.isoOfIsOpenImmersion_inv_comp]
    -- Descent through `p`-th powers.
    have hp : (residueChar F).Prime := CharZeroLocalField.residueChar_prime F
    have hdesc : ∀ (n : ℕ) (x : rationalPoints C),
        x ^ (residueChar F ^ n) ∈ (rationalPoints.map j).range →
        x ∈ (rationalPoints.map j).range := by
      intro n
      induction n with
      | zero => intro x hx; simpa using hx
      | succ n ih =>
        intro x hx
        apply ih
        rw [hrange] at hx ⊢
        rw [pow_succ, pow_mul] at hx
        exact h2 F G hG α m hαm C c hrep hcl hC (residueChar F) hp hpm _ hx
    intro σ jm
    refine ⟨hiemb, ?_, ?_, ?_⟩
    · -- The tangent map of `α` has order dividing `m`.
      change Lie.targetMapLinear α.asIso.hom F ^ m = 1
      rw [← targetMapLinear_aut_pow, hαm, Aut.one_asIso, Iso.refl_hom]
      apply LinearMap.ext
      intro x
      apply Additive.toMul.injective
      apply Subtype.ext
      change x.toMul.val ≫ (𝟙 G : G ⟶ G).hom.hom = x.toMul.val
      simp
    · -- The tangent space of `D` is the fixed subspace.
      change LinearMap.range (Lie.targetMapLinear (j ≫ c) F) =
        LinearMap.ker (1 - Lie.targetMapLinear α.asIso.hom F)
      rw [← lie_endomorphismFixedSubgroup, SubgroupFunctor.lie_eq_range _ F c hrep,
        Lie.targetMapLinear_comp, LinearMap.range_comp,
        LinearMap.range_eq_top.mpr (Lie.targetMapLinear_surjective_of_smooth j F inferInstance),
        Submodule.map_top]
    · -- Topologically unipotent fixed points lift to `D`.
      intro g hg
      constructor
      · intro hfix
        have hmem : g ∈ (rationalPoints.map c).range := by
          rw [← SubgroupFunctor.rationalPoints_eq_range hrep]
          exact (mem_endomorphismFixedSubgroup α.asIso.hom g).mpr hfix
        obtain ⟨g', rfl⟩ := hmem
        have hg' : IsTopUnipotent (residueChar F) g' := by
          unfold IsTopUnipotent at hg ⊢
          rw [hcemb.isEmbedding.tendsto_nhds_iff]
          simpa [Function.comp_def, map_pow, map_one] using hg
        have hev : ∀ᶠ n in atTop, g' ^ (residueChar F ^ n) ∈ (rationalPoints.map j).range :=
          hg' (hjopen.isOpen_range.mem_nhds ⟨1, map_one _⟩)
        obtain ⟨n, hn⟩ := hev.exists
        obtain ⟨u, rfl⟩ := hdesc n g' hn
        refine ⟨u, ?_, (rationalPoints_map_comp_apply' j c u)⟩
        unfold IsTopUnipotent at hg ⊢
        rw [hiemb.isEmbedding.tendsto_nhds_iff]
        simpa [Function.comp_def, map_pow, map_one, rationalPoints_map_comp_apply'] using hg
      · rintro ⟨u, -, rfl⟩
        change rationalPoints.map α.asIso.hom (rationalPoints.map (j ≫ c) u) =
          rationalPoints.map (j ≫ c) u
        rw [← rationalPoints_map_comp_apply', Category.assoc, hcα]

end Langlands.Endoscopy.Weighted
