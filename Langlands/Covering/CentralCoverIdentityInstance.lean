import Langlands.Covering.CentralCoverEisensteinStatements
import Langlands.Global.AdelicIntertwiningContinuationStatement
import Langlands.Analysis.Meromorphic.FiniteDimensionalValues
import Langlands.Topology.LocallyConstant.CoveringTrace

/-! # The linear statements as the identity-covering instances

The identity `G(𝔸) → G(𝔸)` is a finite central covering, with the inclusions of `G(F)` and
of `U(𝔸)` as lifts. For it, the Eisenstein series and the intertwining operators of the
covering are the linear ones by definition, and the parabolic subgroup `ι_U(U(𝔸)) σ(M(F))` of
the covering is `U(𝔸) M(F)`; these identifications are `eisensteinSeries_id`,
`intertwiningOperator_id` and `parabolicCoverSubgroup_subtype` in
`Langlands.Covering.CentralCoverEisensteinSeries`. This module proves that the identity is a
finite central covering with these lifts and that the finite-level subgroups of the identity
covering are the open subgroups of `G(𝔸_f)`.

The covering definitions of smoothness and `𝔷`-finiteness use archimedean slices near each
point, and the covering Fréchet spaces use derivatives of such slices at the identity; the
linear definitions use the global archimedean slices. The comparison of these definitions for
the identity covering is stated as `IdentityCoverSmoothnessStatement` and
`IdentityCoverFrechetStatement`. From these two comparisons every linear statement of
Bernstein–Lapid, Theorem 2.3 (1), (3), (4), (6), is derived from its covering form. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology Filter
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
  Langlands.Analysis.Meromorphic
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)

section Identity

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

omit [IsAffine G.X.left] in
/-- The identity of `G(𝔸)` is a finite central covering. -/
theorem isFiniteCentralCovering_id :
    IsFiniteCentralCovering (MonoidHom.id (AdelicGroupPoints F G)) where
  surjective := Function.surjective_id
  isCoveringMap := Langlands.LocallyConstantCovering.isCoveringMap_id
  finite_ker := by
    rw [MonoidHom.ker_id, Subgroup.coe_bot]
    exact Set.finite_singleton 1
  ker_le_center := by
    rw [MonoidHom.ker_id]
    exact bot_le

omit [IsAffine G.X.left] in
/-- The inclusion of `G(F)` is a lift of `G(F)` to the identity covering. -/
theorem isRationalLift_subtype :
    IsRationalLift (MonoidHom.id (AdelicGroupPoints F G)) (rationalSubgroup F G).subtype :=
  fun _ => rfl

omit [IsAffine G.X.left] in
/-- The inclusion of a subgroup of `G(𝔸)` is a lift of it to the identity covering. -/
theorem isUnipotentLift_subtype (Nu : Subgroup (AdelicGroupPoints F G)) :
    IsUnipotentLift (MonoidHom.id (AdelicGroupPoints F G)) (rationalSubgroup F G).subtype Nu
      Nu.subtype :=
  ⟨continuous_subtype_val, fun _ => rfl, fun _ _ => rfl⟩

omit [IsAffine G.X.left] in
/-- The left `σ(G(F))`-invariance of the identity covering is left `G(F)`-invariance. -/
theorem range_rationalSubgroup_subtype :
    (rationalSubgroup F G).subtype.range = rationalSubgroup F G :=
  Subgroup.range_subtype _

/-- The image of an open subgroup of `G(𝔸_f)` is a finite-level subgroup of the identity
covering. -/
theorem isFiniteLevelSubgroup_map_ofFinite {L : Subgroup (FiniteAdelicGroupPoints F G)}
    (hL : IsOpen (L : Set (FiniteAdelicGroupPoints F G))) :
    IsFiniteLevelSubgroup (MonoidHom.id (AdelicGroupPoints F G))
      (L.map (ofFinite F G).toMonoidHom) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨b, -, rfl⟩
    exact infinite_ofFinite F G b
  · refine ⟨(finite F G) ⁻¹' L, ?_, fun y hy hy1 => ⟨finite F G y, hy, ?_⟩⟩
    · apply (map_continuous (finite F G)).continuousAt.preimage_mem_nhds
      rw [map_one]
      exact hL.mem_nhds L.one_mem
    · change ofFinite F G (finite F G y) = y
      rw [ofFinite_eq_pair, ← pair_projections F G y]
      simp only [MonoidHom.id_apply] at hy1
      rw [hy1, finite_pair]

/-- The finite-level subgroups of the identity covering come from open subgroups of
`G(𝔸_f)`: the preimage under `G(𝔸_f) → G(𝔸)` is open. -/
theorem isOpen_comap_ofFinite {L : Subgroup (AdelicGroupPoints F G)}
    (hL : IsFiniteLevelSubgroup (MonoidHom.id (AdelicGroupPoints F G)) L) :
    IsOpen ((L.comap (ofFinite F G).toMonoidHom : Subgroup (FiniteAdelicGroupPoints F G)) :
      Set (FiniteAdelicGroupPoints F G)) := by
  obtain ⟨V, hV, hVL⟩ := hL.2
  have h1 : (ofFinite F G) ⁻¹' V ∈ 𝓝 (1 : FiniteAdelicGroupPoints F G) := by
    apply (map_continuous (ofFinite F G)).continuousAt.preimage_mem_nhds
    rw [map_one]
    exact hV
  exact Subgroup.isOpen_of_mem_nhds _
    (Filter.mem_of_superset h1 fun b hb => hVL _ hb (infinite_ofFinite F G b))

/-- Finiteness under the preimage of `Kinf` in the identity covering is finiteness under
`Kinf`. -/
theorem isInfiniteSubgroupFinite_id_iff (Kinf : Subgroup (InfiniteAdelicGroupPoints F G))
    (φ : AdelicGroupPoints F G → ℂ) :
    IsInfiniteSubgroupFinite (MonoidHom.id (AdelicGroupPoints F G)) Kinf φ ↔
      Langlands.Automorphic.GroupSchemeFunctions.IsInfiniteSubgroupFiniteFunction F G Kinf φ := by
  have hrange : (Set.range fun k : infiniteSubgroupPreimage (MonoidHom.id _) Kinf =>
      fun e : AdelicGroupPoints F G => φ (e * k)) =
      Set.range fun k : Kinf => fun g : AdelicGroupPoints F G => φ (g * ofInfinite F G k) := by
    ext ψ
    constructor
    · rintro ⟨⟨y, k, hk, hky⟩, rfl⟩
      refine ⟨⟨k, hk⟩, ?_⟩
      simp only [MonoidHom.id_apply] at hky
      funext g
      change φ (g * ofInfinite F G k) = φ (g * y)
      rw [← hky]
      rfl
    · rintro ⟨k, rfl⟩
      exact ⟨⟨ofInfinite F G k, k, k.2, rfl⟩, rfl⟩
  unfold IsInfiniteSubgroupFinite
    Langlands.Automorphic.GroupSchemeFunctions.IsInfiniteSubgroupFiniteFunction
  rw [hrange]

end Identity

/-- Comparison of smoothness and `𝔷`-finiteness for the identity covering
(Mœglin–Waldspurger I.2.5, I.2.17): a function on `G(𝔸)` is smooth and `𝔷`-finite in the sense
of the coverings (plot-smooth archimedean slices near every point, killed at the identity by an
ideal of finite codimension of the center) if and only if it is smooth and `𝔷`-finite in the
linear sense (plot-smooth global archimedean slices, killed by such an ideal). -/
def IdentityCoverSmoothnessStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ : AdelicGroupPoints F G → ℂ),
    IsSmoothFunction (MonoidHom.id (AdelicGroupPoints F G)) φ ∧
        IsCenterFinite hsmooth hcalc (MonoidHom.id (AdelicGroupPoints F G)) φ ↔
      Langlands.Automorphic.GroupSchemeFunctions.IsAdelicSmoothFunction F G φ ∧
        Langlands.Automorphic.GroupSchemeFunctions.IsCenterFiniteFunction F G hsmooth hcalc φ

/-- Comparison of the Fréchet spaces of uniform moderate growth for the identity covering
(Bernstein–Lapid §7.1): for a finite-level subgroup `L` of `G(𝔸)`, the covering space of
left `G(F)`-invariant, right `L`-invariant functions with growth exponent `R` is isomorphic, as
a topological vector space and compatibly with the underlying functions, to the linear space
for the open subgroup `L ∩ G(𝔸_f)` of `G(𝔸_f)`. -/
def IdentityCoverFrechetStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)
    (hrho : IsClosedSubgroup rho) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (R : ℝ)
    (L : Subgroup (AdelicGroupPoints F G)),
    IsFiniteLevelSubgroup (MonoidHom.id (AdelicGroupPoints F G)) L →
    ∃ Φ : UniformGrowthFrechetSpace hsmooth hcalc rho (MonoidHom.id (AdelicGroupPoints F G))
        (rationalSubgroup F G).subtype hN hrho R L ≃L[ℂ]
      Langlands.Automorphic.GroupSchemeFunctions.UniformGrowthFrechetSpace F G rho hsmooth hcalc
        hN hrho R (L.comap (ofFinite F G).toMonoidHom),
      ∀ f, Langlands.Automorphic.GroupSchemeFunctions.UniformGrowthFrechetSpace.toFun F G rho
          hsmooth hcalc hN hrho R _ (Φ f) =
        UniformGrowthFrechetSpace.toFun hsmooth hcalc rho _ _ hN hrho R L f

/-- The two comparisons of covering and linear definitions for the identity covering. -/
def IdentityCoverComparisonStatement : Prop :=
  IdentityCoverSmoothnessStatement.{u} ∧ IdentityCoverFrechetStatement.{u}

section Identity

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

/-- Given the comparison of smoothness and `𝔷`-finiteness, the automorphic functions for the
identity covering are the linear automorphic functions. -/
theorem isCoverAutomorphicFunctionOn_id_iff (hS : IdentityCoverSmoothnessStatement.{u}) {d : ℕ}
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (Γ : Subgroup (AdelicGroupPoints F G))
    (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) {N : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (φ : AdelicGroupPoints F G → ℂ) :
    IsCoverAutomorphicFunctionOn hsmooth hcalc (MonoidHom.id (AdelicGroupPoints F G)) Γ Kinf rho
        φ ↔
      Langlands.Automorphic.GroupSchemeFunctions.IsAutomorphicFunctionOn F G hsmooth hcalc Γ Kinf
        rho φ := by
  have hs := hS F G hsmooth hcalc φ
  have hk := isInfiniteSubgroupFinite_id_iff Kinf φ
  constructor
  · rintro ⟨hΓ, hsm, hK, hz, hg⟩
    obtain ⟨hsm', hz'⟩ := hs.1 ⟨hsm, hz⟩
    exact ⟨hΓ, hsm', hk.1 hK, hz', hg⟩
  · rintro ⟨hΓ, hsm, hK, hz, hg⟩
    obtain ⟨hsm', hz'⟩ := hs.2 ⟨hsm, hz⟩
    exact ⟨hΓ, hsm', hk.2 hK, hz', hg⟩

end Identity

/-- The linear meromorphic continuation of Eisenstein series
(`EisensteinMeromorphicContinuationStatement`) is the identity-covering instance of
`CoverEisensteinMeromorphicContinuationStatement`. -/
theorem eisensteinMeromorphicContinuationStatement_of_cover
    (hS : IdentityCoverSmoothnessStatement.{u}) (hF : IdentityCoverFrechetStatement.{u})
    (h : CoverEisensteinMeromorphicContinuationStatement.{u, u}) :
    EisensteinMeromorphicContinuationStatement.{u} := by
  intro F _ _ G P M U A _ _ _ p _ iU l a r _ _ _ hA hT hG hU K hK N d rho hN hrho hsmooth hcalc
    φ hKmax hφ
  obtain ⟨E', hE', hcont⟩ := h F G P M U A p iU l a r hA hT hG hU (AdelicGroupPoints F G)
    (MonoidHom.id _) (rationalSubgroup F G).subtype (parabolicUnipotentImage F p iU).subtype
    isFiniteCentralCovering_id isRationalLift_subtype (isUnipotentLift_subtype _) K hK rho hN
    hrho hsmooth hcalc φ hKmax
    (by
      rw [parabolicCoverSubgroup_subtype]
      exact (isCoverAutomorphicFunctionOn_id_iff hS hsmooth hcalc _ _ rho φ).2 hφ)
  refine ⟨E', hE', fun n e s₀ => ?_⟩
  obtain ⟨W, hs₀, R, L, hL, f, D, hf, hfD⟩ := hcont n e s₀
  obtain ⟨Φ, hΦ⟩ := hF F G rho hN hrho hsmooth hcalc R L hL
  refine ⟨W, hs₀, R, L.comap (ofFinite F G).toMonoidHom, isOpen_comap_ofFinite hL,
    fun s => (Φ : _ →L[ℂ] _) (f s), D, hf.continuousLinearMap_comp _,
    fun s hs => ?_⟩
  obtain ⟨h1, h2⟩ := hfD s hs
  refine ⟨(hΦ (f s)).trans h1, ?_⟩
  rw [range_rationalSubgroup_subtype] at h2
  exact (isCoverAutomorphicFunctionOn_id_iff hS hsmooth hcalc _ _ rho _).1 h2

/-- The linear meromorphic continuation of intertwining operators
(`IntertwiningMeromorphicContinuationStatement`) is the identity-covering instance of
`CoverIntertwiningMeromorphicContinuationStatement`. -/
theorem intertwiningMeromorphicContinuationStatement_of_cover
    (hS : IdentityCoverSmoothnessStatement.{u})
    (h : CoverIntertwiningMeromorphicContinuationStatement.{u, u}) :
    IntertwiningMeromorphicContinuationStatement.{u} := by
  intro F _ _ G P M U Q M' V A _ _ _ _ _ _ p _ iU l a r _ _ _ hA hT q _ iV l' _ π' w c hG hU hq
    hV hl' hiso hπ' hw K hK hK' N d rho hsmooth hcalc φ hKmax hrho hφ
  obtain ⟨k, ψ, coeff, D, hψ, hcoeff, R₀, hR₀⟩ := h F G P M U Q M' V A p iU l a r hA hT q iV l'
    π' w c hG hU hq hV hl' hiso hπ' hw (AdelicGroupPoints F G) (MonoidHom.id _)
    (rationalSubgroup F G).subtype (parabolicUnipotentImage F p iU).subtype
    (parabolicUnipotentImage F q iV).subtype isFiniteCentralCovering_id isRationalLift_subtype
    (isUnipotentLift_subtype _) (isUnipotentLift_subtype _) K hK hK' rho hsmooth hcalc φ hKmax
    hrho
    (by
      rw [parabolicCoverSubgroup_subtype]
      exact (isCoverAutomorphicFunctionOn_id_iff hS hsmooth hcalc _ _ rho φ).2 hφ)
  refine ⟨k, ψ, coeff, D, fun i => ?_, hcoeff, R₀, hR₀⟩
  have hψi := hψ i
  rw [parabolicCoverSubgroup_subtype] at hψi
  exact (isCoverAutomorphicFunctionOn_id_iff hS hsmooth hcalc _ _ rho _).1 hψi

/-- The linear functional equation (`EisensteinFunctionalEquationStatement`) is the
identity-covering instance of `CoverEisensteinFunctionalEquationStatement`. -/
theorem eisensteinFunctionalEquationStatement_of_cover
    (hS : IdentityCoverSmoothnessStatement.{u})
    (h : CoverEisensteinFunctionalEquationStatement.{u, u}) :
    EisensteinFunctionalEquationStatement.{u} := by
  intro F _ _ G P M U Q M' V A A' _ _ _ _ _ _ p _ iU l a r _ _ _ hA hT q _ iV l' _ a' r' _ _ _
    hA' hT' π' w c hG hU hV hπ' hw K hK hK' N d rho hsmooth hcalc φ hKmax hrho hφ EP DP hEP hEPe
    k ψ coeff D hψ
  exact h F G P M U Q M' V A A' p iU l a r hA hT q iV l' a' r' hA' hT' π' w c hG hU hV hπ' hw
    (AdelicGroupPoints F G) (MonoidHom.id _) (rationalSubgroup F G).subtype
    (parabolicUnipotentImage F p iU).subtype (parabolicUnipotentImage F q iV).subtype
    isFiniteCentralCovering_id isRationalLift_subtype (isUnipotentLift_subtype _)
    (isUnipotentLift_subtype _) K hK hK' rho hsmooth hcalc φ hKmax hrho
    (by
      rw [parabolicCoverSubgroup_subtype]
      exact (isCoverAutomorphicFunctionOn_id_iff hS hsmooth hcalc _ _ rho φ).2 hφ)
    EP DP hEP hEPe k ψ coeff D
    (fun i => by
      rw [parabolicCoverSubgroup_subtype]
      exact (isCoverAutomorphicFunctionOn_id_iff hS hsmooth hcalc _ _ rho _).2 (hψ i))

/-- The linear root-hyperplane statement for intertwining operators
(`IntertwiningRootHyperplaneStatement`) is the identity-covering instance of
`CoverIntertwiningRootHyperplaneStatement`. -/
theorem intertwiningRootHyperplaneStatement_of_cover
    (hS : IdentityCoverSmoothnessStatement.{u})
    (h : CoverIntertwiningRootHyperplaneStatement.{u, u}) :
    IntertwiningRootHyperplaneStatement.{u} := by
  intro F _ _ G P M U Q M' V A _ _ _ _ _ _ p _ iU l a r _ _ _ hA hT q _ iV l' _ π' w c hG hU hq
    hV hl' hiso hπ' hw K hK hK' N d rho hsmooth hcalc φ hKmax hrho hφ
  exact h F G P M U Q M' V A p iU l a r hA hT q iV l' π' w c hG hU hq hV hl' hiso hπ' hw
    (AdelicGroupPoints F G) (MonoidHom.id _) (rationalSubgroup F G).subtype
    (parabolicUnipotentImage F p iU).subtype (parabolicUnipotentImage F q iV).subtype
    isFiniteCentralCovering_id isRationalLift_subtype (isUnipotentLift_subtype _)
    (isUnipotentLift_subtype _) K hK hK' rho hsmooth hcalc φ hKmax hrho
    (by
      rw [parabolicCoverSubgroup_subtype]
      exact (isCoverAutomorphicFunctionOn_id_iff hS hsmooth hcalc _ _ rho φ).2 hφ)

/-- The linear root-hyperplane statement for Eisenstein series
(`EisensteinRootHyperplaneStatement`) is the identity-covering instance of
`CoverEisensteinRootHyperplaneStatement`. -/
theorem eisensteinRootHyperplaneStatement_of_cover
    (hS : IdentityCoverSmoothnessStatement.{u})
    (h : CoverEisensteinRootHyperplaneStatement.{u, u}) :
    EisensteinRootHyperplaneStatement.{u} := by
  intro F _ _ G P M U A _ _ _ p _ iU l a r _ _ _ hA hT hG hU K hK N d rho hsmooth hcalc φ hKmax
    hrho hφ
  exact h F G P M U A p iU l a r hA hT hG hU (AdelicGroupPoints F G) (MonoidHom.id _)
    (rationalSubgroup F G).subtype (parabolicUnipotentImage F p iU).subtype
    isFiniteCentralCovering_id isRationalLift_subtype (isUnipotentLift_subtype _) K hK rho
    hsmooth hcalc φ hKmax hrho
    (by
      rw [parabolicCoverSubgroup_subtype]
      exact (isCoverAutomorphicFunctionOn_id_iff hS hsmooth hcalc _ _ rho φ).2 hφ)

/-- The linear Bernstein–Lapid, Theorem 2.3 (1), (3), (4), (6), is the identity-covering
instance of `CoverEisensteinTheoremStatement`, given the comparisons
`IdentityCoverSmoothnessStatement` and `IdentityCoverFrechetStatement`. -/
theorem linearEisensteinStatements_of_cover
    (hS : IdentityCoverSmoothnessStatement.{u}) (hF : IdentityCoverFrechetStatement.{u})
    (h : CoverEisensteinTheoremStatement.{u, u}) :
    EisensteinMeromorphicContinuationStatement.{u} ∧
      IntertwiningMeromorphicContinuationStatement.{u} ∧
      EisensteinFunctionalEquationStatement.{u} ∧ RootHyperplaneSingularitiesStatement.{u} :=
  ⟨eisensteinMeromorphicContinuationStatement_of_cover hS hF h.1,
    intertwiningMeromorphicContinuationStatement_of_cover hS h.2.1,
    eisensteinFunctionalEquationStatement_of_cover hS h.2.2.1,
    intertwiningRootHyperplaneStatement_of_cover hS h.2.2.2.1,
    eisensteinRootHyperplaneStatement_of_cover hS h.2.2.2.2⟩

end Langlands.Covering.CentralCover
