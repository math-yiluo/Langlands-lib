import Langlands.Global.HermitianPurePlane
import Langlands.Global.HermitianExtendedVolume
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # Finite covolume for the hyperbolic plane -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Module NumberField
open scoped TensorProduct Classical
namespace Langlands.Global.WeilSiegel
open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic

variable {ι D : Type} [Fintype ι] [IsEmpty ι] [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
    [IsSimpleRing D] (θ : AlgebraInvolution ℚ D) (c : ι → D) (a : rationalLevels θ)
local notation "Af" => FiniteAdeles ℚ
local notation "H" => adelicPlaneIsometries θ c
local notation "K" => adelicFrameStabilizer θ a a
local notation "π₁" => purePlaneFrame (θ.baseChange ℝ) (fun i => (1:ℝ) ⊗ₜ[ℚ] c i) ((1:ℝ) ⊗ₜ[ℚ] (a:D))
local notation "π₂" => purePlaneFrame (θ.baseChange Af) (fun i => (1:Af) ⊗ₜ[ℚ] c i) ((1:Af) ⊗ₜ[ℚ] (a:D))
local notation "j" => frameUnitaryDiagonal θ a
local notation "Γ" => Subgroup.comap (Subgroup.subtype K) (MonoidHom.range j)

/-- Real and finite isometries of the hyperbolic plane acting trivially on
an additional line. -/
def adelicPurePlaneFrame : H →* K :=
  ((π₁).prodMap (π₂)).codRestrict (K) fun x => (mem_frameStabilizer_coeff θ a _).mpr
    ⟨purePlaneFrame_fix _ _ _ x.1,purePlaneFrame_fix _ _ _ x.2⟩

local notation "Φ" => adelicPurePlaneFrame θ c a

theorem bijective_adelicPurePlaneFrame (ha : IsUnit (a:D)) : Function.Bijective Φ := by
  constructor
  · intro g h he
    have h' : (π₁ g.1,π₂ g.2) = (π₁ h.1,π₂ h.2) := congrArg Subtype.val he
    exact Prod.ext (purePlaneFrame_injective _ _ _ (congrArg Prod.fst h'))
      (purePlaneFrame_injective _ _ _ (congrArg Prod.snd h'))
  · intro g
    obtain ⟨h₁,h₂⟩ := (mem_frameStabilizer_coeff θ a _).mp g.property
    have hr : IsUnit ((1:ℝ) ⊗ₜ[ℚ] (a:D)) :=
      ha.map (Algebra.TensorProduct.includeRight : D →ₐ[ℚ] ℝ ⊗[ℚ] D)
    have hf : IsUnit ((1:Af) ⊗ₜ[ℚ] (a:D)) :=
      ha.map (Algebra.TensorProduct.includeRight : D →ₐ[ℚ] Af ⊗[ℚ] D)
    obtain ⟨x,hx⟩ := exists_purePlaneFrame (θ.baseChange ℝ) (fun i => (1:ℝ) ⊗ₜ[ℚ] c i) _ hr _ h₁
    obtain ⟨y,hy⟩ := exists_purePlaneFrame (θ.baseChange Af) (fun i => (1:Af) ⊗ₜ[ℚ] c i) _ hf _ h₂
    exact ⟨(x,y),Subtype.ext (Prod.ext hx hy)⟩

theorem adelicPurePlaneFrame_diagonal (g : pairingIsometries ℚ (extendedFramePair θ c)) :
    (Φ (planeIsometryDiagonal θ c g)).val = j (purePlaneFrame θ c (a:D) g) :=
  Prod.ext (purePlaneFrame_extend θ c a ℝ g) (purePlaneFrame_extend θ c a Af g)

private theorem frame_fix_of_diagonal (g : frameUnitary θ (a:D))
    (hg : j g ∈ K) : g.val (1,0,0) = (1,0,0) := by
  have h := (mem_frameStabilizer_coeff θ a _).mp hg
  apply frameDiagonal_injective
  have hz : frameDiagonal (B := D) (1,0,0) = ((1,0,0),(1,0,0)) := by
    simp [frameDiagonal,frameExtension]; exact ⟨rfl,rfl⟩
  have he : frameDiagonal (g.val (1,0,0)) =
      ((j g).1.val (frameDiagonal (B := D) (1,0,0)).1,
       (j g).2.val (frameDiagonal (B := D) (1,0,0)).2) :=
    Prod.ext (extendFrameUnitary_extension θ a ℝ g _).symm
      (extendFrameUnitary_extension θ a Af g _).symm
  rw [he,hz]
  exact Prod.ext h.1 h.2

theorem comap_adelicPurePlaneFrame (ha : IsUnit (a:D)) :
    (Γ).comap Φ = (planeIsometryDiagonal θ c).range := by
  ext g
  constructor
  · rintro ⟨u,hu⟩
    change j u = (Φ g).val at hu
    have hfix := frame_fix_of_diagonal θ a u (by rw [hu]; exact (Φ g).property)
    obtain ⟨v,rfl⟩ := exists_purePlaneFrame θ c _ ha u hfix
    refine ⟨v,(bijective_adelicPurePlaneFrame θ c a ha).1 (Subtype.ext ?_)⟩
    exact (adelicPurePlaneFrame_diagonal θ c a v).trans hu
  · rintro ⟨v,rfl⟩
    exact ⟨_,(adelicPurePlaneFrame_diagonal θ c a v).symm⟩

private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
attribute [local instance] planeIsometriesOver_locallyCompact
private local instance : IsTopologicalGroup (planeIsometriesOver θ c ℝ) := pairingIsometryTopologicalGroup ℝ _
private local instance : IsTopologicalGroup (planeIsometriesOver θ c Af) := pairingIsometryTopologicalGroup Af _
private local instance : SecondCountableTopology (planeIsometriesOver θ c ℝ) := pairingIsometrySecondCountable ℝ _
private local instance : SecondCountableTopology (planeIsometriesOver θ c Af) := pairingIsometrySecondCountable Af _
private local instance : SecondCountableTopology H := by infer_instance
private local instance : LocallyCompactSpace H := by infer_instance
private local instance : SigmaCompactSpace H := sigmaCompactSpace_of_locallyCompact_secondCountable
private local instance : LocallyCompactSpace K := (isClosed_adelicFrameStabilizer θ a a).locallyCompactSpace

/-- The hyperbolic plane group and the adelic axis stabilizer have matching
topologies. -/
def adelicPurePlaneEquiv (ha : IsUnit (a:D)) : H ≃ₜ* K := by
  let e := MulEquiv.ofBijective Φ (bijective_adelicPurePlaneFrame θ c a ha)
  have hc : Continuous Φ := by
    apply continuous_induced_rng.mpr
    exact (continuous_purePlaneFrame (θ.baseChange ℝ) (fun i => (1:ℝ) ⊗ₜ[ℚ] c i)
      ((1:ℝ) ⊗ₜ[ℚ] (a:D))).prodMap
      (continuous_purePlaneFrame (θ.baseChange Af) (fun i => (1:Af) ⊗ₜ[ℚ] c i)
        ((1:Af) ⊗ₜ[ℚ] (a:D)))
  have ho : IsOpenMap e := (Φ).isOpenMap_of_sigmaCompact e.surjective hc
  exact ContinuousMulEquiv.mk' (e.toEquiv.toHomeomorphOfContinuousOpen hc ho) e.map_mul

/-- The rational isometry group of the hyperbolic plane has finite adelic
covolume for a division algebra with involution of the second kind. -/
theorem hasFiniteHaarDomain_purePlane (hθ : θ.IsSecondKind) (hd : ∀ x : D, x ≠ 0 → IsUnit x) :
    HasFiniteHaarDomain (planeIsometryDiagonal θ c).range := by
  let a : rationalLevels θ := ⟨1,sub_eq_zero.mpr θ.apply_one⟩
  have ha : IsUnit (a:D) := isUnit_one
  let e := adelicPurePlaneEquiv θ c a ha
  let : SecondCountableTopology (adelicFrameStabilizer θ a a) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace (adelicFrameStabilizer θ a a) :=
    (isClosed_adelicFrameStabilizer θ a a).locallyCompactSpace
  obtain ⟨μ,v,hμ,hv,_⟩ := exists_framePlane_mass θ a ha hθ hd
  have hf : HasFiniteHaarDomain ((frameUnitaryDiagonal θ a).range.comap
      (adelicFrameStabilizer θ a a).subtype) :=
    ⟨isDiscrete_rationalFrameStabilizer θ a a,μ,v,hμ,hv⟩
  refine hf.map e.symm ?_
  rw [← comap_adelicPurePlaneFrame θ c a ha]
  ext g
  constructor
  · rintro ⟨x,hx,rfl⟩
    change e (e.symm x) ∈ (frameUnitaryDiagonal θ a).range.comap (adelicFrameStabilizer θ a a).subtype
    rwa [e.apply_symm_apply]
  · intro hg
    exact ⟨e g,hg,e.symm_apply_apply g⟩

end Langlands.Global.WeilSiegel
