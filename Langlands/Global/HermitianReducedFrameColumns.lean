import Langlands.Global.HermitianFrameRestriction
import Langlands.Global.HermitianAdaptedSplitting
import Langlands.Global.HermitianBinaryMultiplicity
import Langlands.Global.HermitianOrbitMass

/-! # Dyadic reduction of the two moving frame columns -/
/-! # Stabilizer masses for adelic frame orbits -/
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
local notation "V" => (B × B × B)
local notation "Y" => (A × A)
local notation "Yf" => (Bf × Bf)

variable (e : (B × B × B) ≃ₗ[ℚ] (B × B × B))
local notation "q" => framePlanePair σ a e
local notation "E" => extendFrameEquiv ℝ e
local notation "L" => extendFrameEquiv Af e
local notation "p" => framePlanePair (σ.baseChange ℝ) (1 ⊗ₜ[ℚ] (a:B)) E
local notation "w" => framePlanePair (σ.baseChange Af) (1 ⊗ₜ[ℚ] (a:B)) L

/-- Scaling only the real factor of an adelic triple. -/
def scaleFrameReal (r : ℝ) (z : Z) : Z := (r • z.1,z.2)

/-- At a common scale, many distinct second columns give bounded vectors
under the stabilizer action after reciprocal scaling. -/
def HasReducedFrameColumns : Prop :=
  ∃ C : Set Z, IsCompact C ∧ ∀ G : K, ∃ (n : ℕ) (x : B × B) (y : Fin (2^n) → B × B),
    (n = 0 ∨ HyperbolicColumns q (1,0) (0,1)) ∧ Function.Injective y ∧
    scaleFrameReal ((2:ℝ)^n) (T G.val (frameDiagonal (e (0,x)))) ∈ C ∧
    ∀ j, columnGramTriple q x (y j) = columnGramTriple q (1,0) (0,1) ∧
      scaleFrameReal ((2:ℝ)^n)⁻¹ (T G.val (frameDiagonal (e (0,y j)))) ∈ C

omit [IsSimpleRing B] [Module.Finite ℚ B] in
private theorem framePlanePair_extension (R : Type) [CommRing R] [Algebra ℚ R] (x y : B × B) :
    framePlanePair (σ.baseChange R) (1 ⊗ₜ[ℚ] (a:B)) (extendFrameEquiv R e)
      (1 ⊗ₜ[ℚ] x.1,1 ⊗ₜ[ℚ] x.2) (1 ⊗ₜ[ℚ] y.1,1 ⊗ₜ[ℚ] y.2) = (1:R) ⊗ₜ[ℚ] q x y := by
  have he (z : B × B) : (0,1 ⊗ₜ[ℚ] z.1,1 ⊗ₜ[ℚ] z.2) = frameExtension R (0,z) := by
    simp [frameExtension]
  rw [framePlanePair,he,he,extendFrameEquiv_extension,extendFrameEquiv_extension,
    framePair_extension]; rfl

private theorem has_plane_multiplicity (ha : IsUnit (a:B)) (hσ : σ.IsSecondKind)
    (hdiv : ∀ x : B, x ≠ 0 → IsUnit x) (h : IsAdaptedFrameSplitting σ a i e)
    {d : ℕ} (b : Basis (Fin d) ℚ (B × B)) : HasBinaryMultiplicity q p w b (1,0) (0,1) := by
  have hp : Continuous (fun z : Y × Y => p z.1 z.2) := by
    have he : Continuous E := IsModuleTopology.continuous_of_linearMap (E).toLinearMap
    have hs : Continuous (σ.baseChange ℝ) :=
      IsModuleTopology.continuous_of_linearMap (σ.baseChange ℝ).linear
    unfold framePlanePair framePair
    fun_prop
  have hw : Continuous (fun z : Yf × Yf => w z.1 z.2) := by
    have he : Continuous L := IsModuleTopology.continuous_of_linearMap (L).toLinearMap
    have hs : Continuous (σ.baseChange Af) :=
      IsModuleTopology.continuous_of_linearMap (σ.baseChange Af).linear
    unfold framePlanePair framePair
    fun_prop
  have hscl (r s : ℝ) (x y : Y) : p (r • x) (s • y) = (r*s) • p x y := by
    have he (t : ℝ) (z : Y) : E (0,t • z) = t • E (0,z) := by rw [← map_smul]; simp
    rw [framePlanePair,he,he,framePlanePair]
    simp only [framePair,Prod.smul_fst,Prod.smul_snd,(σ.baseChange ℝ).apply_smul,
      smul_mul_assoc,mul_smul_comm,smul_add,mul_smul,smul_comm s r]
  have hq := h.split.hermitian σ a i ha
  obtain ⟨z,_,hz⟩ := hσ
  have hsk : σ (σ z - z) = -(σ z - z) := by rw [map_sub,σ.apply_apply,neg_sub]
  exact HasBinaryReduction.many q p w b hq hsk (sub_ne_zero.mpr hz)
    (hasBinaryReduction q p w b hp hw hscl hdiv hq h.reference)

private theorem restricted_unitary (ha : IsUnit (a:B)) (hi : IsUnit (i:B))
    (h : IsAdaptedFrameSplitting σ a i e) (G : K) {d : ℕ} (b : Basis (Fin d) ℚ (B × B)) :
    ∃ (g : Y ≃ₗ[ℝ] Y) (k : Yf ≃ₜ+ Yf),
      MeasurePreserving (Prod.map g k) (columnHaar b) (columnHaar b) ∧
      RealizesColumnGram q p w g k ∧
      (∀ x d, g (columnRight x d) = columnRight (g x) d) ∧
      (∀ x d, k (columnRight x d) = columnRight (k x) d) ∧
      ∀ x : B × B, T G.val (frameDiagonal (e (0,x))) =
        (E (0,g (columnAtReal x)),L (0,k (columnAtFinite x))) := by
  have hm : T G.val v₀ = v₀ := G.property
  obtain ⟨g,hg⟩ := (h.split.extension σ a i ℝ).restrict
    (ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A))
    (hi.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)) G.val.1⁻¹ (congrArg Prod.fst hm)
  obtain ⟨l,hl⟩ := (h.split.extension σ a i Af).restrict
    (ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf))
    (hi.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf)) G.val.2⁻¹ (congrArg Prod.snd hm)
  let k : Yf ≃ₜ+ Yf := {
    toAddEquiv := l.toAddEquiv
    continuous_toFun := IsModuleTopology.continuous_of_linearMap l.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap l.symm.toLinearMap }
  refine ⟨g,k,?_,?_,hg.right,hl.right,?_⟩
  · let β := finBasis ℚ V
    have hmp := measurePreserving_splitFrameAction β σ a (realUnitaryAction σ a G.val)
      (finiteUnitaryAction σ a G.val) (adelicUnitaryAction_isometry σ a G.val).1
      (adelicUnitaryAction_isometry σ a G.val).2 ha
    exact hg.paired_measurePreserving hl (columnHaar b) (frameHaar β) hmp
  · intro x y
    exact ⟨(hg.isometry _ _).trans (framePlanePair_extension σ a e ℝ x y),
      (hl.isometry _ _).trans (framePlanePair_extension σ a e Af x y)⟩
  · intro x
    have hr : frameExtension ℝ (e (0,x)) = E (0,columnAtReal x) := by
      rw [← extendFrameEquiv_extension]; simp [frameExtension,columnAtReal]
    have hf : frameExtension Af (e (0,x)) = L (0,columnAtFinite x) := by
      rw [← extendFrameEquiv_extension]; simp [frameExtension,columnAtFinite]
    exact Prod.ext ((congrArg (G.val.1⁻¹).val hr).trans (hg.apply _))
      ((congrArg (G.val.2⁻¹).val hf).trans (hl.apply _))

theorem IsAdaptedFrameSplitting.reduced_columns (ha : IsUnit (a:B)) (hi : IsUnit (i:B))
    (hσ : σ.IsSecondKind) (hdiv : ∀ x : B, x ≠ 0 → IsUnit x)
    (h : IsAdaptedFrameSplitting σ a i e) : HasReducedFrameColumns σ a i e := by
  let b := finBasis ℚ (B × B)
  obtain ⟨U,J,hU,hJ,hred⟩ := has_plane_multiplicity σ a i e ha hσ hdiv h b
  let F := fun z : Y × Yf => (E (0,z.1),L (0,z.2))
  have he : Continuous E := IsModuleTopology.continuous_of_linearMap (E).toLinearMap
  have hl : Continuous L := IsModuleTopology.continuous_of_linearMap (L).toLinearMap
  have hc : Continuous F := by unfold F; fun_prop
  refine ⟨F '' (U ×ˢ J),(hU.prod hJ).image hc,?_⟩
  intro G
  obtain ⟨g,k,hm,hq,hg,hk,heq⟩ := restricted_unitary σ a i e ha hi h G b
  obtain ⟨n,x,y,hn,hy,hx,hxr,hf⟩ := hred g k hm hq hg hk
  have hmem (v : B × B) (r : ℝ) (hv : k (columnAtFinite v) ∈ J)
      (hvr : r • g (columnAtReal v) ∈ U) :
      scaleFrameReal r (T G.val (frameDiagonal (e (0,v)))) ∈ F '' (U ×ˢ J) := by
    refine ⟨(r • g (columnAtReal v),k (columnAtFinite v)),⟨hvr,hv⟩,?_⟩
    rw [heq]
    unfold scaleFrameReal F
    dsimp only
    rw [← map_smul (E)]; simp
  exact ⟨n,x,y,hn,hy,hmem x _ hx hxr,fun j => ⟨(hf j).1,hmem _ _ (hf j).2.1 (hf j).2.2⟩⟩

end Langlands.Global.WeilSiegel
