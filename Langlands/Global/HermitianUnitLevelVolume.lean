import Langlands.Global.HermitianReducedFrameColumns
import Langlands.Global.HermitianCompactFrame
import Langlands.Global.LeftCosetDyadicCover

/-! # Finite stabilizer volume at unit levels -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

open MeasureTheory MeasureTheory.Measure Module Set Langlands.Shimura
open scoped TensorProduct ENNReal Pointwise

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B]
    (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
variable [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology
local notation "H" => adelicFrameUnitary σ a
open LeftCosetSpace

variable [IsSimpleRing B] (i : rationalLevels σ)
local notation "P" => unitaryFrameProjection σ a i
local notation "T" => adelicUnitaryAction σ a
local notation "v₀" => frameDiagonal (Subtype.val (frameRepresentative σ a i))
local notation "K" => adelicFrameStabilizer σ a i

variable (e : (B × B × B) ≃ₗ[ℚ] (B × B × B))
local notation "q" => framePlanePair σ a e
local notation "E" => extendFrameEquiv ℝ e
local notation "L" => extendFrameEquiv Af e
local notation "ι" => frameUnitaryDiagonal σ a
local notation "Γ" => Subgroup.comap (Subgroup.subtype K) (MonoidHom.range ι)
local notation "v₁" => frameDiagonal (e (0,1,0))
local notation "v₂" => frameDiagonal (e (0,0,1))

omit [Module.Finite ℚ B] [IsSimpleRing B] in
private theorem diagonal_columns : v₁ = (E (0,1,0),L (0,1,0)) ∧
    v₂ = (E (0,0,1),L (0,0,1)) := by
  have h₁ (R : Type) [CommRing R] [Algebra ℚ R] : frameExtension R (e (0,1,0)) =
      extendFrameEquiv R e (0,1,0) := by
    rw [← extendFrameEquiv_extension]; simp [frameExtension]; rfl
  have h₂ (R : Type) [CommRing R] [Algebra ℚ R] : frameExtension R (e (0,0,1)) =
      extendFrameEquiv R e (0,0,1) := by
    rw [← extendFrameEquiv_extension]; simp [frameExtension]; rfl
  exact ⟨Prod.ext (h₁ ℝ) (h₁ Af),Prod.ext (h₂ ℝ) (h₂ Af)⟩

private theorem compact_stabilizer (ha : IsUnit (a:B)) (h : IsAdaptedFrameSplitting σ a i e)
    {C : Set Z} (hc : IsCompact C) : ∃ D : Set K, IsCompact D ∧
      ∀ G : K, T G.val v₁ ∈ C → T G.val v₂ ∈ C → G ∈ D := by
  have hc' := hc.insert v₀
  obtain ⟨U,hU,hu⟩ := (h.split.extension σ a i ℝ).compact_bound _ _
    (ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)) (hc'.image continuous_fst)
  obtain ⟨J,hJ,hj⟩ := (h.split.extension σ a i Af).compact_bound _ _
    (ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf)) (hc'.image continuous_snd)
  have hd := (isClosed_adelicFrameStabilizer σ a i).isClosedEmbedding_subtypeVal.isCompact_preimage
    (hU.prod hJ).inv
  refine ⟨_,hd,?_⟩
  intro G h₁ h₂
  have h₀ : T G.val v₀ ∈ insert v₀ C := by
    rw [show T G.val v₀ = v₀ from G.property]; exact mem_insert _ _
  rw [(diagonal_columns e).1] at h₁
  rw [(diagonal_columns e).2] at h₂
  exact ⟨hu G.val.1⁻¹ (mem_image_of_mem _ h₀) (mem_image_of_mem _ (mem_insert_of_mem _ h₁))
      (mem_image_of_mem _ (mem_insert_of_mem _ h₂)),
    hj G.val.2⁻¹ (mem_image_of_mem _ h₀) (mem_image_of_mem _ (mem_insert_of_mem _ h₁))
      (mem_image_of_mem _ (mem_insert_of_mem _ h₂))⟩

private theorem scaling_sequence (ha : IsUnit (a:B)) (h : IsAdaptedFrameSplitting σ a i e) :
    ∃ d : ℕ → K, ∀ n, (n = 0 ∨ HyperbolicColumns q (1,0) (0,1)) →
      T (d n).val⁻¹ v₁ = scaleFrameReal ((2:ℝ)^n) v₁ ∧
      T (d n).val⁻¹ v₂ = scaleFrameReal ((2:ℝ)^n)⁻¹ v₂ := by
  suffices ∀ n : ℕ, ∃ k : K, (n = 0 ∨ HyperbolicColumns q (1,0) (0,1)) →
      T k.val⁻¹ v₁ = scaleFrameReal ((2:ℝ)^n) v₁ ∧
      T k.val⁻¹ v₂ = scaleFrameReal ((2:ℝ)^n)⁻¹ v₂ by exact Classical.axiomOfChoice this
  intro n
  by_cases hn : n = 0 ∨ HyperbolicColumns q (1,0) (0,1)
  · obtain ⟨g,hg,h₁,h₂⟩ := h.scale σ a i ha ((2:ℝ)^n) (by positivity)
      (hn.imp_left (fun he => by rw [he,pow_zero]))
    have hk : ((g,1) : H) ∈ K := by
      apply (K).inv_mem_iff.mp
      change T ((g,1) : H)⁻¹ v₀ = v₀
      exact Prod.ext hg rfl
    refine ⟨⟨_,hk⟩,fun _ => ?_⟩
    rw [(diagonal_columns e).1,(diagonal_columns e).2]
    exact ⟨Prod.ext h₁ rfl,Prod.ext h₂ rfl⟩
  · exact ⟨1,fun hh => (hn hh).elim⟩

/-- A dyadic cover by rational translates inside the stabilizer. -/
def HasFrameStabilizerCover : Prop := HasDyadicCover Γ

theorem HasFrameStabilizerCover.finite_volume (hc : HasFrameStabilizerCover σ a i) :
    HasFiniteFrameStabilizerVolume σ a i := by
  let : SecondCountableTopology H := inferInstance
  let : SecondCountableTopology K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hK : LocallyCompactSpace K := (isClosed_adelicFrameStabilizer σ a i).locallyCompactSpace
  let κ : Measure K := haar
  refine ⟨κ,_,inferInstance,HasDyadicCover.finite_mass Γ
    (isDiscrete_rationalFrameStabilizer σ a i) κ hc⟩

omit [IsSimpleRing B] in
theorem adelicUnitaryAction_scaleFrameReal (G : H) (r : ℝ) (z : Z) :
    T G (scaleFrameReal r z) = scaleFrameReal r (T G z) :=
  Prod.ext (map_smul G.1.val.symm r z.1) rfl

/-- Turn a rational isometry fixing the representative into a left
translate whose inverse action on the diagonal is the given isometry. -/
theorem exists_rational_frame_translate (g : frameUnitary σ (a:B))
    (hg : g ∈ frameStabilizer σ a i) :
    ∃ γ : Γ, ∀ v : B × B × B, T γ.val.val (frameDiagonal v) = frameDiagonal (g.val v) := by
  have h (v : B × B × B) : T (ι g⁻¹) (frameDiagonal v) = frameDiagonal (g.val v) :=
    adelicUnitaryAction_diagonal σ a g⁻¹ v
  have hk : ι g⁻¹ ∈ K := (h _).trans (congrArg frameDiagonal hg)
  exact ⟨⟨⟨_,hk⟩,g⁻¹,rfl⟩,h⟩

theorem IsAdaptedFrameSplitting.cover (ha : IsUnit (a:B)) (h : IsAdaptedFrameSplitting σ a i e)
    (hr : HasReducedFrameColumns σ a i e) : HasFrameStabilizerCover σ a i := by
  obtain ⟨C,hc,hred⟩ := hr
  obtain ⟨D,hd,hD⟩ := compact_stabilizer σ a i e ha h hc
  obtain ⟨d,hscale⟩ := scaling_sequence σ a i e ha h
  refine ⟨D,d,hd,?_⟩
  intro G
  obtain ⟨n,x,y,hn,hy,hx,hy'⟩ := hred G
  obtain ⟨h₁,h₂⟩ := hscale n hn
  have hl (j : Fin (2^n)) : ∃ γ : Γ, T γ.val.val v₁ = frameDiagonal (e (0,x)) ∧
      T γ.val.val v₂ = frameDiagonal (e (0,y j)) := by
    obtain ⟨g,hg,hgx,hgy⟩ := h.lift σ a i ha (hy' j).1
    obtain ⟨γ,hγ⟩ := exists_rational_frame_translate σ a i g hg
    exact ⟨γ,by rw [hγ,hgx],by rw [hγ,hgy]⟩
  choose f hf using hl
  refine ⟨n,f,?_,?_⟩
  · intro j k he
    apply hy
    have he' := (hf j).2
    rw [he,(hf k).2] at he'
    exact congrArg Prod.snd (e.injective (frameDiagonal_injective he'.symm))
  intro j
  apply hD
  · change T ((d n).val⁻¹ * ((f j).val.val * G.val)) v₁ ∈ C
    rw [adelicUnitaryAction_mul,h₁,adelicUnitaryAction_scaleFrameReal,
      adelicUnitaryAction_mul,(hf j).1]
    exact hx
  · change T ((d n).val⁻¹ * ((f j).val.val * G.val)) v₂ ∈ C
    rw [adelicUnitaryAction_mul,h₂,adelicUnitaryAction_scaleFrameReal,
      adelicUnitaryAction_mul,(hf j).2]
    exact (hy' j).2

/-- At every nonzero level over a division algebra the rational stabilizer
has finite covolume in the adelic stabilizer. -/
theorem hasFiniteFrameStabilizerVolume_of_ne_zero (ha : IsUnit (a:B))
    (hσ : σ.IsSecondKind) (hdiv : ∀ x : B, x ≠ 0 → IsUnit x) (hi : i ≠ 0) :
    HasFiniteFrameStabilizerVolume σ a i := by
  have hu := hdiv i (fun he => hi (Subtype.ext he))
  obtain ⟨e,h⟩ := exists_adaptedFrameSplitting σ a i ha hu hdiv
  exact (h.cover σ a i e ha (h.reduced_columns σ a i e ha hu hσ hdiv)).finite_volume σ a i

end Langlands.Global.WeilSiegel
