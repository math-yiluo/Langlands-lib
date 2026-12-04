import Langlands.Shimura.PEL.HarrisTaylorCMComponentCharts
import Langlands.Shimura.PEL.HarrisTaylorCMAdelicCompactness
import Langlands.Shimura.Unitary.HarrisUnitaryDomainGeometry
import Langlands.Group.CompactHomogeneousDoubleQuotient
import Langlands.Global.AdelicGroupHaarMeasure
import Langlands.Shimura.Unitary.FiniteAdelicCompactOpenLevels

/-! # Compact connected components of the Harris CM level -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField _root_.Algebra Set Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.QuotientIntegration
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A] (U : SmallCMLevel D)

local notation "σ" => harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished
local notation "Gℝ" => HarrisRealGroup n (E →+* ℝ) C.distinguished
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "G₁" => HarrisUnitaryGroup n (E →+* ℝ) C.distinguished
local notation "Kc" => harrisUnitaryCompact n (E →+* ℝ) C.distinguished
local notation "Kf" => CompactOpenLevel.subgroup (CompactOpenLevel.inverseOpposite U.obj)

/-- The arithmetic subgroup in each real norm-one chart is discrete. -/
theorem discreteTopology_cmHarrisComponentLattice (t : Gℝ) (g : Gf) :
    DiscreteTopology (cmHarrisComponentLattice D C U t g) := by
  let : IsScalarTower ℚ F A := isScalarTower_rat F A
  let G := D.rationalGroupScheme
  let e := D.harrisAdelicHomeomorph C
  let d := C.rationalMap.prod D.rationalInvolution.finiteAdelicDiagonal
  let R := d.range
  have hReq : e '' (rationalSubgroup ℚ G : Set (AdelicGroupPoints ℚ G)) =
      (R : Set (Gℝ × Gf)) := by
    ext x
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      obtain ⟨c, rfl⟩ := D.harrisRationalPointEquiv.surjective q
      exact ⟨c, (D.harrisAdelicHomeomorph_rational C c).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨_, ⟨D.harrisRationalPointEquiv c, rfl⟩, D.harrisAdelicHomeomorph_rational C c⟩
  have hG := D.rationalSimilitudes_connectedReductive C
  let : Smooth G.X.hom := hG.smooth
  have hR : IsDiscrete (R : Set (Gℝ × Gf)) := hReq ▸
    (isDiscrete_rationalSubgroup ℚ G).image e.toHomeomorph.isEmbedding.isInducing
  have hcR := R.isClosed_of_isDiscrete hR
  let Δ := cmHarrisComponentLattice D C U t g
  let f (z : G₁) : Gℝ := t * (σ).unitaryInclusion z * t⁻¹
  let cg (a : Gf) : Gf := g * a * g⁻¹
  have hunit : Continuous ((σ).unitaryInclusion : G₁ → Gℝ) :=
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hf : Continuous f := (hunit.const_mul t).mul_const t⁻¹
  have hcg : Continuous cg := (continuous_id.const_mul g).mul_const g⁻¹
  have hfin (B : Set G₁) (hB : IsCompact B) : ((Δ : Set G₁) ∩ B).Finite := by
    let S := (f '' B) ×ˢ (cg '' (Kf : Set Gf))
    have hS : IsCompact S :=
      (hB.image hf).prod ((CompactOpenLevel.inverseOpposite U.obj).isCompact.image hcg)
    have hF := ((hS.inter_left hcR).finite (hR.mono inter_subset_left)).image
      (Prod.fst : Gℝ × Gf → Gℝ)
    apply Set.Finite.of_finite_image (f := f) (hF.subset ?_) (fun x _ y _ hxy => ?_)
    · rintro _ ⟨z, ⟨⟨c, rfl⟩, hz⟩, rfl⟩
      have hcomp := ((mem_cmHarrisRationalComponentGroup D U g c.val).mp c.property).1
      refine ⟨d c.val, ⟨⟨c.val, rfl⟩, ⟨?_, ?_⟩⟩, ?_⟩
      · refine ⟨cmHarrisRealComponentMap D C U t g c, hz, ?_⟩
        change t * (σ).unitaryInclusion (cmHarrisRealComponentMap D C U t g c) * t⁻¹ =
          C.rationalMap c.val
        rw [cmHarrisRealComponentMap_inclusion]
        group
      · refine ⟨g⁻¹ * D.rationalInvolution.finiteAdelicDiagonal c.val * g, hcomp, ?_⟩
        change g * (g⁻¹ * D.rationalInvolution.finiteAdelicDiagonal c.val * g) * g⁻¹ =
          D.rationalInvolution.finiteAdelicDiagonal c.val
        group
      · change C.rationalMap c.val =
          t * (σ).unitaryInclusion (cmHarrisRealComponentMap D C U t g c) * t⁻¹
        rw [cmHarrisRealComponentMap_inclusion]
        group
    · change t * (σ).unitaryInclusion x * t⁻¹ = t * (σ).unitaryInclusion y * t⁻¹ at hxy
      exact (σ).unitaryInclusion_injective (mul_left_cancel (mul_right_cancel hxy))
  have : LocallyCompactSpace G₁ := locallyCompactSpace_harrisUnitaryGroup
  obtain ⟨B, hB, hnb⟩ := exists_compact_mem_nhds (1 : G₁)
  let Bad := ((Δ : Set G₁) ∩ B) \ {1}
  have hBad : IsClosed Bad := (hfin B hB).sdiff.isClosed
  apply discreteTopology_of_isOpen_singleton_one
  refine isOpen_induced_iff.mpr ⟨interior B \ Bad, isOpen_interior.sdiff hBad, ?_⟩
  ext z
  constructor
  · intro hz
    have h : z.val ∈ interior B \ Bad := hz
    by_contra hn
    exact h.2 ⟨⟨z.property, interior_subset h.1⟩, fun he => hn (Subtype.ext he)⟩
  · intro hz
    have h : z = 1 := hz
    subst z
    exact ⟨mem_interior_iff_mem_nhds.mpr hnb, fun h => h.2 rfl⟩

/-- The archimedean embedding of each rational component group is injective. -/
private theorem cmHarrisRealComponentMap_injective' (t : Gℝ) (g : Gf) :
    Function.Injective (cmHarrisRealComponentMap D C U t g) := by
  intro x y h
  have e := congrArg (σ).unitaryInclusion h
  simp only [cmHarrisRealComponentMap_inclusion, mul_right_cancel_iff, mul_left_cancel_iff] at e
  apply Subtype.ext
  have : Module.Finite E A := Module.Finite.of_restrictScalars_finite ℚ E A
  have e' : Function.Injective C.rationalMap := by
    rw [← C.realSimilitudesEquiv_diagonal (Module.finBasis E A)]
    exact (C.realSimilitudesEquiv (Module.finBasis E A)).injective.comp
      (D.rationalInvolution.diagonalPoints_injective ℝ)
  exact e' e

/-- Each component lattice is torsion-free, as the injective image of a torsion-free group. -/
private theorem cmHarrisComponentLattice_torsionFree' (t : Gℝ) (g : Gf) :
    IsMulTorsionFree (cmHarrisComponentLattice D C U t g) := by
  have := cmHarrisRationalComponentGroup_torsionFree D U g
  refine isMulTorsionFree_iff_not_isOfFinOrder.mpr fun z hz hfin => hz ?_
  obtain ⟨x, hx⟩ := z.property
  let f := (cmHarrisRealComponentMap D C U t g).codRestrict
    (cmHarrisComponentLattice D C U t g) fun y => ⟨y, rfl⟩
  have hinj : Function.Injective f :=
    fun a b h => cmHarrisRealComponentMap_injective' D C U t g (congrArg Subtype.val h)
  have he : f x = z := Subtype.ext hx
  have hx' : IsOfFinOrder x := (hinj.isOfFinOrder_iff (f := f)).mp (by rwa [he])
  rw [← he, (isOfFinOrder_iff_eq_one x).mp hx', map_one]

/-- The finite component charts, compact left quotients and covering maps for the actual Harris
CM complex level in the division-algebra case. -/
theorem cmHarrisCompactComponents : CMHarrisCompactComponentsStatement D C U := by
  intro hdiv
  have : CompactSpace (cmHarrisComplexPoints D C U) := compactSpace_cmHarrisComplexPoints D C U hdiv
  have : LocallyCompactSpace G₁ := locallyCompactSpace_harrisUnitaryGroup
  let chart := cmHarrisComponentChart D C U
  let I := CMHarrisChartIndex D C U
  let t := cmHarrisChartArchimedean D C U
  let g := cmHarrisChartFiniteAdelic D C U
  let Q (a : I) := CMHarrisComponentQuotient D C U (t a) (g a)
  have : CompactSpace (Σ a, Q a) := chart.symm.surjective.compactSpace chart.symm.continuous
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  have hf : Continuous (Sigma.fst : (Σ a, Q a) → I) :=
    continuous_sigma_iff.mpr fun _ => continuous_const
  have hsurj : Function.Surjective (Sigma.fst : (Σ a, Q a) → I) :=
    fun a => ⟨⟨a, Quotient.mk'' (QuotientGroup.mk (1 : G₁))⟩, rfl⟩
  have : CompactSpace I := hsurj.compactSpace hf
  have hK : IsCompact (Kc : Set G₁) := isCompact_harrisUnitaryCompact
  refine ⟨{ index := I
            finite_index := finite_of_compact_of_discrete
            archimedean := t
            finiteAdelic := g
            contractible := contractibleSpace_harrisUnitaryDomain
            discrete := fun a => discreteTopology_cmHarrisComponentLattice D C U (t a) (g a)
            compact := ?_
            covering := ?_
            chart := chart
            chart_apply := cmHarrisComponentChart_apply D C U }⟩
  · intro a
    have : CompactSpace (Q a) :=
      (IsClosedEmbedding.sigmaMk («σ» := Q) (i := a)).compactSpace
    exact compactSpace_leftQuotient_of_homogeneousOrbit _ Kc hK
  · intro a
    have := discreteTopology_cmHarrisComponentLattice D C U (t a) (g a)
    have := cmHarrisComponentLattice_torsionFree' D C U (t a) (g a)
    exact isCoveringMap_homogeneousOrbitProjection _ Kc hK

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
