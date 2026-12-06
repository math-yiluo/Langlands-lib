import Langlands.Covering.BrylinskiDeligne.LocalTorusCoverTopology
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Open subgroups of powers

* `isOpen_range_powMonoidHom`: over a complete nontrivially normed field `K` in which `n` is
  invertible, for instance `ℝ` or `ℂ` and `n ≥ 1`, the `n`-th powers form an open subgroup of
  `Kˣ`. The derivative of `x ↦ x ^ n` at `1` is `n ≠ 0`, so by the inverse function theorem
  (`HasStrictDerivAt.map_nhds_eq`) the image of a neighbourhood of `1` is a neighbourhood
  of `1`.
* `isOpen_powerSubgroup`: let `F` be a topological field and `T` a split torus over `F`. If the
  `e`-th powers form an open subset of `Fˣ`, then the `e`-th powers
  (`TorusSymbol.powerSubgroup T e`) form an open subgroup of `T(F)` for the topology
  `rationalPointTopology`. A basis `b` of the cocharacter lattice and dual rational characters
  `χ i` write every point as `t = ∏ᵢ b i (χ i t)`; a point all of whose coordinates `χ i t` are
  `e`-th powers is an `e`-th power, and these points form a neighbourhood of `1`.

The second result is `TorusSymbol.isOpen_powerSubgroup` of
`Langlands.Covering.BrylinskiDeligne.LocalTorusCoverTopology`, where `F` is a nonarchimedean local
field, with the openness of the `e`-th powers of `Fˣ` as a hypothesis in place of the local field.
The two auxiliary lemmas `exists_dualCoordinates` and `prod_cocharacterPoint_eval` are copies of
the private lemmas of the same names in that module.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Covering.BrylinskiDeligne.ArchimedeanCoverPowers

/-- Over a complete nontrivially normed field in which `n` is invertible, the `n`-th powers form
an open subgroup of the units. -/
theorem isOpen_range_powMonoidHom {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    {n : ℕ} (hn : (n : K) ≠ 0) :
    IsOpen ((powMonoidHom n : Kˣ →* Kˣ).range : Set Kˣ) := by
  have hd : HasStrictDerivAt (fun x : K => x ^ n) ((n : K) * (1 : K) ^ (n - 1)) 1 :=
    hasStrictDerivAt_pow n 1
  have hd0 : (n : K) * (1 : K) ^ (n - 1) ≠ 0 := by simpa using hn
  have hmap := hd.map_nhds_eq hd0
  simp only [one_pow] at hmap
  have hW : (fun x : K => x ^ n) '' {x : K | x ≠ 0} ∈ 𝓝 (1 : K) := by
    rw [← hmap]
    exact image_mem_map (isOpen_ne.mem_nhds one_ne_zero)
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have hc : Continuous (Units.val : Kˣ → K) := Units.continuous_val
  refine Filter.mem_of_superset (hc.continuousAt.preimage_mem_nhds (by simpa using hW)) ?_
  rintro u ⟨x, hx, hxu⟩
  refine ⟨Units.mk0 x hx, Units.ext ?_⟩
  simp [hxu]


section Torus

open Langlands.GroupScheme Langlands.GroupScheme.TorusSymbol
open Langlands.AlgebraicGeometry.PointTopology

variable {F : Type u} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "Points" => rationalPoints T.toGrp
local notation "Y" => cocharacterLattice T

/-- Coordinates on a split torus: a basis `b` of the cocharacter lattice and rational
characters `χ i` with `χ i (y(a)) = a ^ (b.repr y i)`. -/
private theorem exists_dualCoordinates (hT : IsSplitTorus T.toGrp) :
    ∃ (I : Type u) (_ : Fintype I) (b : Module.Basis I ℤ Y)
      (χ : I → rationalCharacters T.toGrp),
      ∀ i y (a : Fˣ), rationalCharacterEval (χ i) (cocharacterPoint y a) = a ^ b.repr y i := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hT.exists_cocharacterCoordinates
  let := Fintype.ofFinite I
  let b : Module.Basis I ℤ Y := (Pi.basisFun ℤ I).map e.symm
  have := hT.isPerfPair_latticePairing
  let φ := LinearEquiv.ofBijective (latticePairing T)
    (LinearMap.IsPerfPair.bijective_left (latticePairing T))
  refine ⟨I, inferInstance, b,
    fun i => (rationalCharacters.equivCharacterLattice T).symm (φ.symm (b.coord i)), ?_⟩
  intro i y a
  have h := CocharacterUniformizer.rationalCharacterEval_cocharacterPoints F T
    (φ.symm (b.coord i)) y a
  have hp : latticePairing T (φ.symm (b.coord i)) y = b.repr y i := by
    have := LinearEquiv.apply_symm_apply φ (b.coord i)
    exact congrArg (fun f : Y →ₗ[ℤ] ℤ => f y) this
  rw [hp] at h
  exact h

/-- A point of a split torus is the product of the cocharacter values at its coordinates. -/
private theorem prod_cocharacterPoint_eval (hT : IsSplitTorus T.toGrp) {I : Type u} [Fintype I]
    (b : Module.Basis I ℤ Y) (χ : I → rationalCharacters T.toGrp)
    (hχ : ∀ i y (a : Fˣ), rationalCharacterEval (χ i) (cocharacterPoint y a) = a ^ b.repr y i)
    (t : Points) :
    ∏ i, cocharacterPoint (b i) (rationalCharacterEval (χ i) t) = t := by
  let Φ : Points →* Points := ∏ i, (cocharacterPoint (b i)).comp (rationalCharacterEval (χ i))
  have hΦ : Φ = MonoidHom.id Points := by
    apply MonoidHom.eq_of_eqOn_dense (closure_cocharacterPoint_eq_top hT)
    rintro _ ⟨y, a, rfl⟩
    simp only [Φ, MonoidHom.finsetProd_apply, MonoidHom.comp_apply, MonoidHom.id_apply, hχ]
    calc ∏ i, cocharacterPoint (b i) (a ^ b.repr y i)
        = ∏ i, cocharacterPointHom a (Multiplicative.ofAdd (b.repr y i • b i)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [map_zpow]
          exact (cocharacterPoint_zsmul _ _ _).symm
      _ = cocharacterPointHom a (∏ i, Multiplicative.ofAdd (b.repr y i • b i)) :=
          (map_prod _ _ _).symm
      _ = cocharacterPoint y a := by
          rw [← ofAdd_sum, b.sum_repr]
          rfl
  have ht := DFunLike.congr_fun hΦ t
  simpa only [Φ, MonoidHom.finsetProd_apply, MonoidHom.comp_apply, MonoidHom.id_apply] using ht


/-- If the `e`-th powers form an open subgroup of `Fˣ`, they form an open subgroup of the rational
points of a split torus over `F`, for the topology `rationalPointTopology`. -/
theorem isOpen_powerSubgroup [TopologicalSpace F] [IsTopologicalRing F] [IsAffine T.toGrp.X.left]
    (hT : IsSplitTorus T.toGrp) {e : ℕ}
    (he : IsOpen ((powMonoidHom e : Fˣ →* Fˣ).range : Set Fˣ)) :
    letI : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
    IsOpen (powerSubgroup T e : Set Points) := by
  let : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
  have : Smooth T.toGrp.X.hom := hT.smooth
  let : IsTopologicalGroup Points := rationalPoint_isTopologicalGroup F T.toGrp
  obtain ⟨I, _, b, χ, hχ⟩ := exists_dualCoordinates hT
  let W : Set Points :=
    ⋂ i, rationalCharacterEval (χ i) ⁻¹' ((powMonoidHom e : Fˣ →* Fˣ).range : Set Fˣ)
  have hsub : W ⊆ (powerSubgroup T e : Set Points) := by
    intro t ht
    simp only [W, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe, MonoidHom.mem_range] at ht
    choose c hc using ht
    refine mem_powerSubgroup.mpr ⟨∏ i, cocharacterPoint (b i) (c i), ?_⟩
    rw [← Finset.prod_pow, ← prod_cocharacterPoint_eval hT b χ hχ t]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hc i, powMonoidHom_apply, map_pow]
  have hW : IsOpen W := isOpen_iInter_of_finite fun i =>
    he.preimage (continuous_rationalCharacterEval T.toGrp (χ i))
  have h1 : (1 : Points) ∈ W := by
    simp only [W, Set.mem_iInter, Set.mem_preimage, map_one, SetLike.mem_coe]
    exact fun _ => one_mem _
  exact Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hW.mem_nhds h1) hsub)

end Torus

end Langlands.Covering.BrylinskiDeligne.ArchimedeanCoverPowers
