import Langlands.Global.HermitianPlaneLattice
import Langlands.Global.HermitianTubeMass
import Langlands.Global.HermitianOrderRatio

/-! # Stabilizer slices of plane congruence subgroups -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Module MeasureTheory Topology Set NumberField
open scoped TensorProduct ENNReal Matrix
namespace Langlands.Global.WeilSiegel
open RationalLattice

section Entry
variable {R D ι : Type} [CommRing R] [Ring D] [Algebra R D] [Fintype ι]
    {θ : AlgebraInvolution R D} {c u : ι → D} {O : Subring D} {n : ℕ}
    {J : AddSubgroup (Option ι → Option ι → D)} (H : IsPlaneCongruenceLevel θ c u O n J)
local notation "V" => ((ι → D) × D × D)
local notation "I" => frameScaledOrder O n

include H in
theorem IsPlaneCongruenceLevel.insert_mem {b : D} (hb : b ∈ O)
    {x : Option ι → Option ι → D} (hx : x ∈ J) {v : V} (hv : v ∈ planeWindow c O) :
    planeInsert b (Matrix.of x *ᵥ planeDualColumn θ c b v) ∈ planeGrid ι I := by
  have hi (j) : planeDualColumn θ c b v j ∈ O := by
    cases j with
    | none => exact O.add_mem (O.mul_mem (H.stable hb) hv.2.1) hv.2.2
    | some j => exact hv.1 j
  have hm (i) : (Matrix.of x *ᵥ planeDualColumn θ c b v) i ∈ I := by
    exact (I).sum_mem fun j _ => mul_mem_frameScaledOrder (H.upper hx i j) (hi j)
  exact ⟨fun j => hm (some j),hm none,frameScaledOrder_mul_mem hb (hm none)⟩
end Entry

local notation "Af" => FiniteAdeles ℚ
variable {ι D : Type} [Fintype ι] [DecidableEq ι] [DivisionRing D] [Algebra ℚ D] [Module.Finite ℚ D]
    {θ : AlgebraInvolution ℚ D} {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    {σ τ : AlgebraInvolution ℚ B} {a : rationalLevels σ}
    {e f : B ≃ₐ[ℚ] Matrix (Option ι) (Option ι) D} {d : Option ι → D} {k : Option ι → Dˣ}
    (ht : IsFrameAdjoint σ (a:B) τ) (h : IsDiagonalChart τ θ f d) (b : D)
    (hb : b + θ b = d none)
    {u : ι → FiniteAdeles ℚ ⊗[ℚ] D} {Γ : Subring B} {Λ : Subring D} {n M : ℕ}
local notation "c" => (d ∘ some)
local notation "F" => Af ⊗[ℚ] D
local notation "E" => Af ⊗[ℚ] B
local notation "G" => planeIsometriesOver θ c Af
local notation "K" => extendedPlaneStabilizer θ c b Af
local notation "L" => frameLineGroup (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a:B))
local notation "Ψ" => ht.planeFactorEquiv h b hb Af
local notation "πf" => planeFactorProjection θ c b Af
local notation "O" => finiteAdelicOrder Λ
local notation "J" => planeGramLattice e k Γ M
local notation "a₂" => (1:Af) ⊗ₜ[ℚ] (a:B)
local notation "b₂" => (1:Af) ⊗ₜ[ℚ] b
local notation "C" => (fun i => (1:Af) ⊗ₜ[ℚ] (d ∘ some) i)
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance {R : Type} [Ring R] [Algebra ℚ R] : TopologicalSpace (Af ⊗[ℚ] R) :=
  moduleTopology Af _
private local instance {R : Type} [Ring R] [Algebra ℚ R] : IsModuleTopology Af (Af ⊗[ℚ] R) := ⟨rfl⟩
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : IsTopologicalRing E := IsModuleTopology.isTopologicalRing Af E
private local instance : T2Space F := (planeCoefficientCoordinates (D := D) Af).symm.t2Space
private local instance : MeasurableSpace F := borel _
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : MeasurableSpace Eˣ := borel _
private local instance : BorelSpace Eˣ := ⟨rfl⟩
private local instance : IsTopologicalGroup G := pairingIsometryTopologicalGroup Af _

/-- The piece of the line group cut out by an ambient set in the plane group. -/
def IsFrameAdjoint.planeLevelSlice (a : rationalLevels σ) (ht : IsFrameAdjoint σ (a:B) τ)
    (h : IsDiagonalChart τ θ f d) (b : D) (hb : b + θ b = d none)
    (U : Set (planeIsometriesOver θ (d ∘ some) Af)) :
    Set (frameLineGroup (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a:B))) :=
  ht.planeFactorEquiv h b hb Af ⁻¹' ((extendedPlaneStabilizer θ (d ∘ some) b Af).subtype ⁻¹' U)

theorem frameLineLevel_inv (hΓ : σ.IsStableOrder Γ) {g : L} (hg : g ∈ frameLineLevel σ a Γ M) :
    g⁻¹ ∈ frameLineLevel σ a Γ M := by
  have hs : (σ.baseChange Af) a₂ = a₂ := by rw [baseChange_tmul, sub_eq_zero.mp a.property]; rfl
  have he : (σ.baseChange Af) g.val.val * a₂ = a₂ * (↑g.val⁻¹ : E) :=
    (Units.eq_mul_inv_iff_mul_eq g.val).mpr g.property
  have hi : (σ.baseChange Af) (a₂ * (g.val.val - 1)) ∈ adelicFrameOrder Γ M := by
    obtain ⟨x,hx,hx'⟩ := mem_frameScaledOrder.mp (show a₂ * (g.val.val - 1) ∈ adelicFrameOrder Γ M from hg)
    rw [← hx',map_nsmul]
    exact mem_frameScaledOrder.mpr ⟨_,involution_mem_frameOrder hΓ hx,rfl⟩
  change a₂ * ((↑g.val⁻¹ : E) - 1) ∈ adelicFrameOrder Γ M
  simpa only [apply_mul,hs,map_sub,apply_one,sub_mul,one_mul,he,mul_sub,mul_one] using hi

variable (H : IsPlaneCongruenceLevel (θ.baseChange (FiniteAdeles ℚ))
    (fun i => (1:FiniteAdeles ℚ) ⊗ₜ[ℚ] (d ∘ some) i) u (finiteAdelicOrder Λ) n (planeGramLattice e k Γ M))
local notation "S" => H.subgroup
local notation "T" => H.orbit b₂

theorem IsWeightedGramChart.planeLevelSlice_eq (hw : IsWeightedGramChart e k (a:B) f d)
    (hΓ : σ.IsStableOrder Γ) (hi : b ∈ Λ) :
    ht.planeLevelSlice a h b hb (SetLike.coe S) = frameLineLevel σ a Γ M := by
  have single (g : L) : HasPlaneCongruence u O n J (Ψ g).val ↔ g ∈ frameLineLevel σ a Γ M := by
    have he : planeCongruenceBlock u (Ψ g).val = gramRows e k Af (a₂ * (g.val.val - 1)) :=
      hw.blockEntries ht h b hb Af g u H.inverse
    rw [HasPlaneCongruence, he, mem_planeGramLattice]
    refine and_iff_right_of_imp ?_
    intro hg v hv
    rw [planeMovement_apply,hw.displacement ht h b hb Af]
    exact H.insert_mem (planeOrder_mem hi) ((mem_planeGramLattice _ _ _ _ _).mpr hg) hv
  ext g
  change HasPlaneCongruence u O n J (Ψ g).val ∧ HasPlaneCongruence u O n J (Ψ g).val⁻¹ ↔ _
  have hinv : (Ψ g).val⁻¹ = (Ψ g⁻¹).val := by rw [map_inv]; rfl
  rw [hinv,single,single]
  exact and_iff_left_of_imp (frameLineLevel_inv hΓ)

theorem IsPlaneCongruenceLevel.planeRectangle : IsOrbitRectangle (K).subtype (πf) (SetLike.coe S)
    ((K).subtype ⁻¹' (SetLike.coe S)) T := by
  refine ⟨fun g hg => ⟨g⁻¹,(S).inv_mem hg,rfl⟩,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨g⁻¹,rfl,fun _ => (S).mul_mem_cancel_right ((S).inv_mem hg)⟩

private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private local instance : SecondCountableTopology F :=
  (planeCoefficientCoordinates (D := D) Af).secondCountableTopology

/-- The finite rectangle has precisely the line-level mass times the mass
of the level orbit. -/
theorem IsWeightedGramChart.hasFinitePlaneMass (hw : IsWeightedGramChart e k (a:B) f d)
    (hΓ : σ.IsStableOrder Γ) (hi : b ∈ Λ) (ρ : Measure L) [ρ.IsHaarMeasure]
    (ν : Measure (planeSpaceOver ι D Af)) [IsFiniteMeasureOnCompacts ν]
    (ho : IsOpen (SetLike.coe S)) (hs : IsCompact (SetLike.coe S)) :
    ht.HasFinitePlaneMass a h b hb ρ ν (SetLike.coe S) (ρ (frameLineLevel σ a Γ M) * ν T) ∧
    ρ (frameLineLevel σ a Γ M) * ν T ≠ ∞ := by
  have he := hw.planeLevelSlice_eq ht h b hb H hΓ hi
  rw [← he]
  have hk := (isClosed_extendedPlaneStabilizer θ (c) b Af).isClosedEmbedding_subtypeVal
  have hl : IsCompact (ht.planeLevelSlice a h b hb (SetLike.coe S)) :=
    ((Ψ).toHomeomorph.isClosedEmbedding).isCompact_preimage (hk.isCompact_preimage hs)
  have ht' := H.isCompact_orbit hs b₂
  have hρ := hl.measure_lt_top (μ := ρ) |>.ne
  have hν := ht'.measure_lt_top (μ := ν) |>.ne
  exact ⟨⟨_,_,H.planeRectangle b,ho.measurableSet,ht'.measurableSet,hρ,hν,rfl⟩,
    ENNReal.mul_ne_top hρ hν⟩

end Langlands.Global.WeilSiegel
