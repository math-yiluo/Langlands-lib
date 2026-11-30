import Langlands.Global.InfiniteAdelicCompactComponentCoverageStatement
import Langlands.Global.InfiniteAdelicMaximalCompactConjugacy
import Langlands.Group.InternalPolarFactors
import Langlands.GroupScheme.Rational.RealPointComponentsFinite

/-! # Maximal compact subgroups meet every connected component of `G(F_∞)`: proof

A maximal compact subgroup `K` of a group with a closed matrix realization whose image is
polynomially defined and closed under adjoints is conjugate to the unitary inverse image
`U`. Every element is `k * a` with `k ∈ U` and `a` mapped to a positive definite matrix,
and the real powers of that matrix give a path from `1` to `a`; hence every element lies
in the connected component of a point of `U`, and after conjugation of a point of `K`.
This applies at each infinite place, and the product over the infinite places gives the
statement for `G(F_∞)`. -/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.CompactIwasawa

/-- A maximal compact subgroup of a group with a closed matrix realization whose image is
polynomially defined and closed under adjoints is conjugate to the unitary inverse image. -/
private theorem exists_conj_eq_unitarySubgroup
    {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [Group X] [TopologicalSpace X]
    [SeparatelyContinuousMul X] {d : ℕ} (ρ : X →* Matrix.GeneralLinearGroup (Fin d) 𝕜)
    (hρ : Topology.IsClosedEmbedding ρ)
    (hpoly : Langlands.Group.AlgebraicMatrixPowers.IsPolynomiallyDefined ρ.range)
    (hstar : ∀ g ∈ ρ.range, star g ∈ ρ.range)
    (K : Subgroup X) (hK : IsMaximalCompact K) :
    ∃ a : X, K.map (MulAut.conj a⁻¹).toMonoidHom =
      Langlands.Group.MatrixPolarCompact.unitarySubgroup ρ := by
  have hcompact : IsCompact (K.map ρ : Set (Matrix.GeneralLinearGroup (Fin d) 𝕜)) := by
    rw [Subgroup.coe_map]
    exact hK.1.image hρ.continuous
  obtain ⟨m, ⟨a, rfl⟩, hm⟩ := Langlands.Group.PolynomialStarCompactConjugacy.exists_conj_unitary
    ρ.range (K.map ρ) hρ.isClosed_range hpoly hstar hcompact (by
      rintro _ ⟨g, _, rfl⟩
      exact ⟨g, rfl⟩)
  let e : X ≃ₜ* X := {
    toMulEquiv := MulAut.conj a⁻¹
    continuous_toFun := IsTopologicalGroup.continuous_conj a⁻¹
    continuous_invFun := by
      change Continuous (fun x => (MulAut.conj a⁻¹).symm x)
      simp only [MulAut.conj_symm_apply, inv_inv]
      exact IsTopologicalGroup.continuous_conj a }
  have hmax := hK.map e
  refine ⟨a, (hmax.2 _ (Langlands.Group.MatrixPolarCompact.isCompact_unitarySubgroup ρ hρ)
    ?_).symm⟩
  rintro _ ⟨g, hg, rfl⟩
  apply (Langlands.Group.MatrixPolarCompact.mem_unitarySubgroup ρ _).mpr
  change (ρ (a⁻¹ * g * (a⁻¹)⁻¹)).val ∈ Matrix.unitaryGroup (Fin d) 𝕜
  simpa only [map_mul, map_inv, inv_inv] using hm (ρ g) ⟨g, hg, rfl⟩

/-- In a group with a closed matrix realization whose image is polynomially defined and
closed under adjoints, every maximal compact subgroup meets every connected component. -/
theorem IsMaximalCompact.exists_mem_connectedComponent_of_polynomialStar
    {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [Group X] [TopologicalSpace X]
    [SeparatelyContinuousMul X] {d : ℕ} (ρ : X →* Matrix.GeneralLinearGroup (Fin d) 𝕜)
    (hρ : Topology.IsClosedEmbedding ρ)
    (hpoly : Langlands.Group.AlgebraicMatrixPowers.IsPolynomiallyDefined ρ.range)
    (hstar : ∀ g ∈ ρ.range, star g ∈ ρ.range)
    {K : Subgroup X} (hK : IsMaximalCompact K) (g : X) :
    ∃ k ∈ K, g ∈ connectedComponent k := by
  obtain ⟨a, ha⟩ := exists_conj_eq_unitarySubgroup ρ hρ hpoly hstar K hK
  obtain ⟨k₀, p, hk₀, hp, hkp⟩ :=
    Langlands.Group.InternalPolarFactors.exists_unitary_posDef_factors_of_range
      ρ hρ.injective hpoly hstar (a⁻¹ * g * a)
  have hmem : ∀ t : ℝ, Langlands.Group.AlgebraicPolar.positivePower (ρ p) hp t ∈ ρ.range :=
    fun t => Langlands.Group.AlgebraicPolar.positivePower_mem ρ.range hpoly (ρ p) hp ⟨p, rfl⟩ t
  choose h hh using hmem
  have hhc : Continuous h := by
    rw [hρ.isEmbedding.continuous_iff]
    convert Langlands.Group.AlgebraicPolar.continuous_positivePower (ρ p) hp using 1
    funext t
    exact hh t
  have h0 : h 0 = 1 := hρ.injective (by
    rw [hh, map_one]
    exact Langlands.Group.AlgebraicPolar.positivePower_zero (ρ p) hp)
  have h1 : h 1 = p := hρ.injective (by
    rw [hh]
    exact Langlands.Group.AlgebraicPolar.positivePower_one (ρ p) hp)
  rw [← ha] at hk₀
  obtain ⟨k, hkK, hk⟩ := hk₀
  refine ⟨k, hkK, ?_⟩
  let f : ℝ → X := fun t => a * (k₀ * h t) * a⁻¹
  have hfc : Continuous f :=
    (IsTopologicalGroup.continuous_conj a).comp ((continuous_const_mul k₀).comp hhc)
  have hf0 : f 0 = k := by
    simp only [f, h0, mul_one, ← hk]
    change a * (a⁻¹ * k * a⁻¹⁻¹) * a⁻¹ = k
    group
  have hf1 : f 1 = g := by
    simp only [f, h1, ← hkp]
    group
  exact (isPreconnected_range hfc).subset_connectedComponent ⟨0, hf0⟩ ⟨1, hf1⟩

end Langlands.CompactIwasawa

namespace Langlands.Global.InfinitePlaceGroupPoints

open Langlands.GroupScheme Langlands.CompactIwasawa

/-- At an infinite place `v`, every maximal compact subgroup of `G(F_v)` meets every
connected component of `G(F_v)`, for a connected reductive group `G` over a number
field `F`. -/
theorem exists_mem_connectedComponent_of_isMaximalCompact
    (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (v : InfinitePlace F)
    (hG : IsConnectedReductive G) (K : Subgroup (InfinitePlaceGroupPoints F G v))
    (hK : IsMaximalCompact K) (g : InfinitePlaceGroupPoints F G v) :
    ∃ k ∈ K, g ∈ connectedComponent k := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsTopologicalGroup (InfinitePlaceGroupPoints F G v) :=
    G.affinePointsIsTopologicalGroup (CommAlgCat.of F v.Completion)
  let Gv := completionBaseChange F G v
  have hGv : IsConnectedReductive Gv := isConnectedReductive_completionBaseChange F G hG v
  let : IsAffineHom Gv.X.hom := hGv.isAffineHom
  let : IsAffine Gv.X.left := isAffine_of_isAffineHom Gv.X.hom
  let : IsRCLikeNormedField v.Completion := v.completion_isRCLikeNormedField
  let : RCLike v.Completion := IsRCLikeNormedField.rclike v.Completion
  let e := completionBaseChangeHomeomorph F G v
  obtain ⟨d, ρ, hclosed, hstar⟩ :=
    SelfAdjointRealization.connectedReductiveSelfAdjointRealizationStatement v.Completion Gv hGv
  let : IsClosedImmersion ρ.hom.hom.left := hclosed
  let S := CommAlgCat.of v.Completion v.Completion
  let : TopologicalSpace (Gv.affinePoints S) := Gv.affinePointsTopologicalSpace S
  let ρ' := (ρ.affineMatrix S).comp e.toMonoidHom
  have hρ : Topology.IsClosedEmbedding ρ' :=
    (ρ.isClosedEmbedding_affineMatrix S hclosed).comp e.toHomeomorph.isClosedEmbedding
  have hrange : ρ'.range = (ρ.affineMatrix S).range := by
    ext g
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e.symm x, congrArg (ρ.affineMatrix S) (e.apply_symm_apply x)⟩
  have hpoly : Langlands.Group.AlgebraicMatrixPowers.IsPolynomiallyDefined ρ'.range :=
    hrange.symm ▸ ρ.affineMatrix_range_isPolynomiallyDefined v.Completion
  have hstar' : ∀ g ∈ ρ'.range, star g ∈ ρ'.range := hrange.symm ▸ hstar
  exact hK.exists_mem_connectedComponent_of_polynomialStar ρ' hρ hpoly hstar' g

end Langlands.Global.InfinitePlaceGroupPoints

namespace Langlands.Global

open Langlands.GroupScheme Langlands.CompactIwasawa

/-- For a connected reductive group `G` over a number field `F`, every maximal compact
subgroup of `G(F_∞)` meets every connected component of `G(F_∞)`. -/
theorem infiniteAdelicCompactComponentCoverage :
    InfiniteAdelicCompactComponentCoverageStatement.{u} := by
  intro F _ _ G hG K hK g
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let e := InfiniteAdelicGroupPoints.completions F G
  let H := K.map e.toMonoidHom
  have hH : IsMaximalCompact H := hK.map e
  choose k hk hgk using fun w : InfinitePlace F =>
    InfinitePlaceGroupPoints.exists_mem_connectedComponent_of_isMaximalCompact F G w hG _
      (hH.map_eval w) (e g w)
  have hkH : k ∈ H := by
    rw [hH.eq_pi_map_eval, Subgroup.mem_pi]
    exact fun w _ => hk w
  obtain ⟨k', hk'K, hk'⟩ := hkH
  refine ⟨k', hk'K, ?_⟩
  have hpi : e g ∈ connectedComponent (e k') := by
    rw [show e k' = k from hk']
    exact (isPreconnected_univ_pi fun w => isPreconnected_connectedComponent).subset_connectedComponent
      (fun w _ => mem_connectedComponent) (fun w _ => hgk w)
  have hc : Continuous (e.symm : _ → InfiniteAdelicGroupPoints F G) := e.symm.continuous
  have himage := hc.image_connectedComponent_subset (e k') ⟨e g, hpi, rfl⟩
  rwa [e.symm_apply_apply, e.symm_apply_apply] at himage

end Langlands.Global
