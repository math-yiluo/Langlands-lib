import Langlands.Geometry.Manifold.LinearLieGroup.ProductCoordinates
import Langlands.Representation.Archimedean.CoverIwasawa

/-!
# Local product coordinates for the lifted compact Iwasawa projection

Product coordinates of the linear compact subgroup lift to products of
compact one-parameter subgroups. The coordinates on the base transfer to
the lift using local injectivity of the covering at the identity.
-/

set_option autoImplicit false

noncomputable section

open Filter
open scoped ContDiff Manifold Topology

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.LinearLieGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] (p : E →* G)

/-- An ordered product of lifted compact one-parameter subgroups in real
coordinates. -/
def RealReductiveGroup.coverCompactOneParameterProduct {d : ℕ} (X : Fin d → R.realKAlgebra)
    (t : Fin d → ℝ) : R.coverMaximalCompact p :=
  (List.ofFn fun i => R.compactOneParameter p (X i) (Multiplicative.ofAdd (t i))).prod

@[simp] theorem RealReductiveGroup.coverCompactOneParameterProduct_zero
    {d : ℕ} (X : Fin d → R.realKAlgebra) :
    R.coverCompactOneParameterProduct p X 0 = 1 := by
  simp [RealReductiveGroup.coverCompactOneParameterProduct, List.ofFn_const]

variable {R} [IsTopologicalGroup E] (P : ParabolicPair R) (hp : IsFiniteCentralCover p)
  (hP : IsMinimalParabolicPair P)

/-- Near each lifted point, the compact Iwasawa projection differs from its
value at that point by a product of fixed compact one-parameter subgroups,
with coordinates smooth on the base. -/
theorem ParabolicPair.exists_coverCompactCoordinate_localProduct :
    letI := R.expChartedSpace
    ∃ (d : ℕ) (X : Fin d → R.realKAlgebra), ∀ g₀ : E,
      ∃ q : G → (Fin d → ℝ),
        ContMDiffAt 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, Fin d → ℝ) ∞ q (p g₀) ∧ q (p g₀) = 0 ∧
        ∀ᶠ g in 𝓝 g₀, P.coverCompactCoordinate p hp hP g =
          P.coverCompactCoordinate p hp hP g₀ * R.coverCompactOneParameterProduct p X (q (p g)) := by
  let := R.expChartedSpace
  let := R.rangeChartedSpace
  let := R.lieGroup ∞
  let : T2Space G := R.t2Space
  let K := R.coverMaximalCompact p
  let I := 𝓘(ℝ, R.lieAlgebra)
  let κ := P.coverCompactCoordinate p hp hP
  have hκ : Continuous κ := P.continuous_coverCompactCoordinate p hp hP
  obtain ⟨B, _, hB, _, hκproj, _⟩ := P.exists_coverKANCoordinates_base p hp hP
  let hK : IsExpLieAlgebra R.compactToUnits.range R.compactLieAlgebra :=
    isExpLieAlgebra_of_isClosed _ R.isClosed_compactToUnits_range
  let d := Module.finrank ℝ R.compactLieAlgebra
  let b : Module.Basis (Fin d) ℝ R.compactLieAlgebra := Module.finBasis ℝ R.compactLieAlgebra
  have hb (i : Fin d) : ∃ X : R.realKAlgebra, ((X : R.lieAlgebra) : 𝔸) = (b i : 𝔸) := by
    have hmem := (congrArg (fun S : Submodule ℝ 𝔸 => (b i : 𝔸) ∈ S)
      R.compactLieAlgebra_eq_map_realKAlgebra).mp (b i).property
    obtain ⟨X, hX, he⟩ := Submodule.mem_map.mp hmem
    exact ⟨⟨X, hX⟩, he⟩
  choose X hX using hb
  let γ (i : Fin d) := R.compactOneParameter p (X i)
  have hγ (i : Fin d) : Continuous fun t : ℝ => γ i (Multiplicative.ofAdd t) := by
    apply continuous_induced_rng.2
    change Continuous fun t : ℝ => (R.compactOneParameter p (X i) (Multiplicative.ofAdd t) : E)
    simp only [R.coe_compactOneParameter p hp, R.coverOneParameter_apply p hp]
    exact (R.continuous_coverExp p hp).comp (continuous_id.smul continuous_const)
  let D := R.coverCompactOneParameterProduct p X
  have hD₀ : D 0 = 1 := R.coverCompactOneParameterProduct_zero p X
  have hD : Continuous D := by
    change Continuous (fun t : Fin d → ℝ =>
      (List.ofFn fun i => γ i (Multiplicative.ofAdd (t i))).prod)
    simpa only [List.finRange, List.map_ofFn, Function.comp_def] using
      (continuous_list_prod (f := fun i (t : Fin d → ℝ) => γ i (Multiplicative.ofAdd (t i)))
        (List.finRange d) fun i _ => (hγ i).comp (continuous_apply i))
  let Q : K →* 𝔸 := (Units.coeHom 𝔸).comp ((R.toUnits.comp p).comp K.subtype)
  have hγproj (i : Fin d) (t : ℝ) :
      Q (γ i (Multiplicative.ofAdd t)) = NormedSpace.exp (t • (b i : 𝔸)) := by
    change ((R.toUnits (p (R.compactOneParameter p (X i) (Multiplicative.ofAdd t) : E))) : 𝔸) = _
    rw [R.coe_compactOneParameter p hp, R.coverOneParameter_apply p hp, R.project_coverExp p hp,
      R.coe_toUnits_exp, Submodule.coe_smul, hX]
  have hDproj (t : Fin d → ℝ) : Q (D t) = prodExpVal (fun i => (b i : 𝔸)) t := by
    change Q (List.ofFn fun i => γ i (Multiplicative.ofAdd (t i))).prod = _
    rw [map_list_prod, List.map_ofFn]
    simp only [Function.comp_def, hγproj, prodExpVal]
  obtain ⟨S, T, ψ, _, hT, hS₀, hST, hTS, hleft, hright, hψ, hnear⟩ := hK.exists_prodExp_coord b
  refine ⟨d, X, fun g₀ => ?_⟩
  let k₀ := κ g₀
  let y (g : G) : R.compactToUnits.range :=
    ⟨R.compactToUnits ((B (p g₀))⁻¹ * B g), Set.mem_range_self _⟩
  let val (g : G) : 𝔸 := ((y g : 𝔸ˣ) : 𝔸)
  have hval : ContMDiff I 𝓘(ℝ, 𝔸) ∞ val := by
    have h := (R.isExpLieAlgebra.contMDiff_val ∞).comp (R.contMDiff_rangeEquiv_and_symm ∞).1
    exact h.comp (contMDiff_const.mul hB)
  have hval₀ : val (p g₀) = 1 := by
    change (R.compactToUnits ((B (p g₀))⁻¹ * B (p g₀)) : 𝔸) = 1
    rw [inv_mul_cancel, map_one, Units.val_one]
  have hvalNear : val (p g₀) ∈ hK.nhdOne := hval₀.symm ▸ hK.one_mem_nhdOne
  have hvalLog : val (p g₀) ∈ (expPartialHomeomorph 𝔸).target :=
    hK.nhdOne_subset_target hvalNear
  let log (g : G) := logCoord b (val g)
  have hlogDiff : ContDiffAt ℝ ∞ (logCoord b) (val (p g₀)) :=
    (contDiffOn_logCoord b).contDiffAt ((expPartialHomeomorph 𝔸).open_target.mem_nhds hvalLog)
  have hlog : ContMDiffAt I 𝓘(ℝ, Fin d → ℝ) ∞ log (p g₀) :=
    hlogDiff.comp_contMDiffAt hval.contMDiffAt
  have hlog₀ : log (p g₀) = 0 := by
    change logCoord b (val (p g₀)) = 0
    rw [hval₀, logCoord_one]
  have hlogT : log (p g₀) ∈ T := by
    rw [hlog₀, ← prodExpCoord_zero b]
    exact hST hS₀
  let q := ψ ∘ log
  have hq : ContMDiffAt I 𝓘(ℝ, Fin d → ℝ) ∞ q (p g₀) :=
    (hψ.contDiffAt (hT.mem_nhds hlogT)).comp_contMDiffAt hlog
  have hq₀ : q (p g₀) = 0 := by
    simpa only [q, Function.comp_def, hlog₀, prodExpCoord_zero] using hleft 0 hS₀
  let L (g : E) : E := (D (q (p g)) : E)
  let δ (g : E) : E := ((k₀⁻¹ * κ g : K) : E)
  have hδproj (g : E) : Q (k₀⁻¹ * κ g) = val (p g) := by
    change (R.toUnits (p ((k₀ : E)⁻¹ * (κ g : E))) : 𝔸) =
      (R.toUnits (((B (p g₀))⁻¹ * B (p g) : R.maximalCompact) : G) : 𝔸)
    simp only [map_mul p, map_inv p, k₀, κ, hκproj, Subgroup.coe_mul, Subgroup.coe_inv]
  have hL : Tendsto L (𝓝 g₀) (𝓝 1) := by
    have hc := (continuous_subtype_val.comp hD).continuousAt.comp
      (hq.continuousAt.comp hp.isLocalHomeomorph.continuous.continuousAt)
    change Tendsto L (𝓝 g₀) (𝓝 (L g₀)) at hc
    simpa only [L, hq₀, hD₀, Subgroup.coe_one] using hc
  have hδ : Tendsto δ (𝓝 g₀) (𝓝 1) := by
    have hc : Continuous δ := continuous_subtype_val.comp (continuous_const.mul hκ)
    simpa only [δ, k₀, inv_mul_cancel, Subgroup.coe_one] using hc.tendsto g₀
  obtain ⟨U, hU, hU₀, hinj⟩ := hp.isLocalHomeomorph.isLocallyInjective (1 : E)
  have hv : ∀ᶠ g in 𝓝 g₀, val (p g) ∈ hK.nhdOne :=
    (hval.continuous.comp hp.isLocalHomeomorph.continuous).continuousAt
      (hK.isOpen_nhdOne.mem_nhds hvalNear)
  have ht : ∀ᶠ g in 𝓝 g₀, log (p g) ∈ T :=
    (hlog.continuousAt.comp hp.isLocalHomeomorph.continuous.continuousAt)
      (hT.mem_nhds hlogT)
  refine ⟨q, hq, hq₀, ?_⟩
  filter_upwards [hL (hU.mem_nhds hU₀), hδ (hU.mem_nhds hU₀), hv, ht] with g hgL hgδ hgV hgT
  have eqprod := hK.prodExp_coord_eq b hright (fun w hw => hnear _ (hTS hw)) hgV hgT
  have hprod : prodExpVal (fun i => (b i : 𝔸)) (q (p g)) = val (p g) := by
    rw [← hK.val_prodExp]
    exact congrArg (fun u : R.compactToUnits.range => ((u : 𝔸ˣ) : 𝔸)) eqprod
  have hpEq : p (L g) = p (δ g) := by
    apply R.toUnits_injective
    apply Units.ext
    change Q (D (q (p g))) = Q (k₀⁻¹ * κ g)
    rw [hDproj, hprod, hδproj]
  have hk : D (q (p g)) = k₀⁻¹ * κ g := Subtype.ext (hinj hgL hgδ hpEq)
  change κ g = k₀ * D (q (p g))
  rw [hk, mul_inv_cancel_left]

end Langlands.RealReductive
