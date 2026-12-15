import Langlands.Global.HermitianLineReduction
import Langlands.Global.HermitianRadicalReduction
import Langlands.Global.HermitianUnitLevelVolume
import Langlands.Global.HermitianFrameVolume

/-! # Compact representatives for the isotropic frame stabilizer -/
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
variable [IsSimpleRing B]
local notation "K" => adelicFrameStabilizer σ a 0
local notation "ι" => frameUnitaryDiagonal σ a
local notation "Γ" => Subgroup.comap (Subgroup.subtype K) (MonoidHom.range ι)
local notation "a₁" => (1 : ℝ) ⊗ₜ[ℚ] (a:B)
local notation "a₂" => (1 : Af) ⊗ₜ[ℚ] (a:B)
local notation "S" => σ.baseChange ℝ
local notation "W" => σ.baseChange Af
local notation "T" => adelicUnitaryAction σ a
local notation "E" => frameDiagonal (B := B) (1,0,0)
local notation "L" => frameDiagonal (B := B) (0,0,1)
omit [Module.Finite ℚ B] [IsSimpleRing B] in
private theorem one_real : (1:ℝ) ⊗ₜ[ℚ] (1:B) = 1 := rfl
omit [Module.Finite ℚ B] [IsSimpleRing B] in
private theorem one_finite : (1:Af) ⊗ₜ[ℚ] (1:B) = 1 := rfl

private theorem coordinates_zero (ha : IsUnit (a:B)) (G : K) :
    ∃ (u : Aˣ) (v : Bfˣ) (p q : A) (s t : Bf),
      IsFrameLineData S a₁ G.val.1⁻¹ u p q ∧ IsFrameLineData W a₂ G.val.2⁻¹ v s t ∧
      ∀ x y z : B, T G.val (frameDiagonal (x,y,z)) =
        ((u.val * (1 ⊗ₜ[ℚ] x) + p * (1 ⊗ₜ[ℚ] z),
          1 ⊗ₜ[ℚ] y + q * (1 ⊗ₜ[ℚ] z) - S p * a₁ * u.val * (1 ⊗ₜ[ℚ] x),1 ⊗ₜ[ℚ] z),
         (v.val * (1 ⊗ₜ[ℚ] x) + s * (1 ⊗ₜ[ℚ] z),
          1 ⊗ₜ[ℚ] y + t * (1 ⊗ₜ[ℚ] z) - W s * a₂ * v.val * (1 ⊗ₜ[ℚ] x),1 ⊗ₜ[ℚ] z)) := by
  have hm : T G.val (frameDiagonal (frameRepresentative σ a 0).val) =
      frameDiagonal (frameRepresentative σ a 0).val := G.property
  rw [frameRepresentative_zero σ a ha] at hm
  have he : frameDiagonal (B := B) (0,1,0) = ((0,1,0),(0,1,0)) := by
    simp [frameDiagonal,frameExtension]; exact ⟨rfl,rfl⟩
  rw [he] at hm
  have hr := ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)
  have hf := ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf)
  obtain ⟨u,p,q,h⟩ := exists_frameLineData S a₁ hr G.val.1⁻¹ (congrArg Prod.fst hm)
  obtain ⟨v,s,t,k⟩ := exists_frameLineData W a₂ hf G.val.2⁻¹ (congrArg Prod.snd hm)
  exact ⟨u,v,p,q,s,t,h,k,fun x y z => Prod.ext (h.apply _ _ hr _ _ _) (k.apply _ _ hf _ _ _)⟩

private theorem line_translates (ha : IsUnit (a:B)) (h : HasCompactLineReduction σ a) :
    ∃ (U : Set A) (J : Set Bf), IsCompact U ∧ IsCompact J ∧ ∀ G : K, ∃ γ : Γ,
    (T (γ.val * G).val E).1.1 ∈ U ∧ (T (γ.val * G).val E).2.1 ∈ J := by
  obtain ⟨U,J,hU,hJ,hr⟩ := h
  refine ⟨U,J,hU,hJ,?_⟩
  intro G
  obtain ⟨u,v,p,q,s,t,h,k,he⟩ := coordinates_zero σ a ha G
  obtain ⟨d,hd,hu,hv⟩ := hr u v h.line k.line
  let g := frameLineIsometry σ (a:B) d hd
  have hg : g ∈ frameStabilizer σ a 0 := by
    change g.val (frameRepresentative σ a 0).val = _
    rw [frameRepresentative_zero σ a ha]
    exact Prod.ext (mul_zero d.val) rfl
  obtain ⟨γ,hγ⟩ := exists_rational_frame_translate σ a 0 g hg
  have he' : g.val (1,0,0) = (d.val,0,0) := Prod.ext (mul_one d.val) rfl
  refine ⟨γ,?_⟩
  rw [Subgroup.coe_mul,adelicUnitaryAction_mul,hγ,he',he]
  simpa only [TensorProduct.tmul_zero,mul_zero,add_zero] using And.intro hu hv

private theorem radical_translate (ha : IsUnit (a:B)) (G : K) (x y : B)
    (hy : σ x * a * x + (y + σ y) = 0) : ∃ γ : Γ,
    (T (γ.val * G).val E).1.1 = (T G.val E).1.1 ∧
    (T (γ.val * G).val E).2.1 = (T G.val E).2.1 ∧
    T (γ.val * G).val L = T G.val (frameDiagonal (x,y,1)) := by
  have hs : σ a = a := sub_eq_zero.mp a.property
  let g := frameRadical σ (a:B) hs x y hy
  have hg : g ∈ frameStabilizer σ a 0 := by
    change g.val (frameRepresentative σ a 0).val = _
    rw [frameRepresentative_zero σ a ha]
    simp [g,frameRadical_apply]
  obtain ⟨γ,hγ⟩ := exists_rational_frame_translate σ a 0 g hg
  obtain ⟨u,v,p,q,s,t,h,k,he⟩ := coordinates_zero σ a ha G
  refine ⟨γ,?_,?_,?_⟩ <;> rw [Subgroup.coe_mul,adelicUnitaryAction_mul,hγ] <;>
    simp [g,frameRadical_apply,he]

private theorem first_translates (ha : IsUnit (a:B)) {U : Set A} {J : Set Bf}
    (hU : IsCompact U) (hJ : IsCompact J) : ∃ (P : Set A) (N : Set Bf),
    IsCompact P ∧ IsCompact N ∧ ∀ G : K, (T G.val E).1.1 ∈ U → (T G.val E).2.1 ∈ J →
    ∃ γ : Γ, (T (γ.val * G).val E).1.1 ∈ U ∧ (T (γ.val * G).val E).2.1 ∈ J ∧
      (T (γ.val * G).val L).1.1 ∈ P ∧ (T (γ.val * G).val L).2.1 ∈ N := by
  obtain ⟨P,N,hP,hN,hr⟩ := compact_radical_first hU hJ
  refine ⟨P,N,hP,hN,?_⟩
  intro G h₁ h₂
  obtain ⟨u,v,p,q,s,t,h,k,he⟩ := coordinates_zero σ a ha G
  have h₁' : u.val ∈ U := by simpa [he,one_real,one_finite] using h₁
  have h₂' : v.val ∈ J := by simpa [he,one_real,one_finite] using h₂
  obtain ⟨x,hx,hy⟩ := hr u v h₁' h₂' p s
  obtain ⟨y,hy'⟩ := exists_frameRadical_entry σ a x
  obtain ⟨γ,hγ,hγ',hL⟩ := radical_translate σ a ha G x y hy'
  refine ⟨γ,?_,?_,?_⟩
  · rwa [hγ]
  · rwa [hγ']
  · rw [hL,he]
    simpa [one_real,one_finite] using And.intro hx hy

/-- Every left orbit of the rational subgroup in the zero-level stabilizer
meets a common compact set. -/
def HasCompactZeroRepresentatives : Prop :=
  ∃ C : Set K, IsCompact C ∧ ∀ G : K, ∃ γ : Γ, γ.val * G ∈ C

theorem hasCompactZeroRepresentatives (ha : IsUnit (a:B)) (hdiv : ∀ x : B, x ≠ 0 → IsUnit x) :
    HasCompactZeroRepresentatives σ a := by
  obtain ⟨U,J,hU,hJ,hr⟩ := line_translates σ a ha (hasCompactLineReduction σ a ha hdiv)
  obtain ⟨P,N,hP,hN,hp⟩ := first_translates σ a ha hU hJ
  obtain ⟨Q,M,hQ,hM,hq⟩ := compact_radical_middle σ a hP hN
  obtain ⟨D,hD,hd⟩ := compact_frameLine S a₁
    (ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)) hU hP hQ
  obtain ⟨F,hF,hf⟩ := compact_frameLine W a₂
    (ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf)) hJ hN hM
  have hc := (isClosed_adelicFrameStabilizer σ a 0).isClosedEmbedding_subtypeVal.isCompact_preimage
    (hD.prod hF).inv
  refine ⟨_,hc,?_⟩
  intro G
  obtain ⟨γ,h₁,h₂⟩ := hr G
  obtain ⟨δ,h₃,h₄,h₅,h₆⟩ := hp _ h₁ h₂
  let g := δ.val * (γ.val * G)
  obtain ⟨u,v,p,q,s,t,h,k,he⟩ := coordinates_zero σ a ha g
  have hh : L = ((0,0,1),(0,0,1)) := by simp [frameDiagonal,frameExtension]; exact ⟨rfl,rfl⟩
  have hh' : E = ((1,0,0),(1,0,0)) := by simp [frameDiagonal,frameExtension]; exact ⟨rfl,rfl⟩
  have h₅' : p ∈ P := by
    rw [hh] at h₅
    change ((g.val.1⁻¹).val (0,0,1)).1 ∈ P at h₅
    rwa [h.last] at h₅
  have h₆' : s ∈ N := by
    rw [hh] at h₆
    change ((g.val.2⁻¹).val (0,0,1)).1 ∈ N at h₆
    rwa [k.last] at h₆
  obtain ⟨z,hz,hz₁,hz₂⟩ := hq p q s t h₅' h₆' h.null k.null
  obtain ⟨ε,hε,hε',hL⟩ := radical_translate σ a ha g 0 z (by simp [hz])
  refine ⟨ε * (δ * γ),?_⟩
  rw [Subgroup.coe_mul,Subgroup.coe_mul,mul_assoc,mul_assoc]
  let r := ε.val * g
  obtain ⟨_,_,_,_,_,_,hr₁,hr₂,_⟩ := coordinates_zero σ a ha r
  have hu : (T r.val E).1.1 ∈ U := hε.symm ▸ (show (T g.val E).1.1 ∈ U from h₃)
  have hv : (T r.val E).2.1 ∈ J := hε'.symm ▸ (show (T g.val E).2.1 ∈ J from h₄)
  have Hlast : (T r.val L).1.1 ∈ P ∧ (T r.val L).2.1 ∈ N ∧
      (T r.val L).1.2.1 ∈ Q ∧ (T r.val L).2.2.1 ∈ M := by
    unfold r
    rw [hL,he]
    simpa [one_real,one_finite,add_comm] using
      (show p ∈ P ∧ s ∈ N ∧ q + 1 ⊗ₜ[ℚ] z ∈ Q ∧ t + 1 ⊗ₜ[ℚ] z ∈ M from ⟨h₅',h₆',hz₁,hz₂⟩)
  rw [hh] at Hlast
  rw [hh'] at hu hv
  exact ⟨hd r.val.1⁻¹ hr₁.fixed hu Hlast.1 Hlast.2.2.1,
    hf r.val.2⁻¹ hr₂.fixed hv Hlast.2.1 Hlast.2.2.2⟩

theorem hasFiniteFrameStabilizerVolume (ha : IsUnit (a:B)) (hσ : σ.IsSecondKind)
    (hdiv : ∀ x : B, x ≠ 0 → IsUnit x) (i : rationalLevels σ) :
    HasFiniteFrameStabilizerVolume σ a i := by
  by_cases hi : i = 0
  · subst i
    obtain ⟨C,hc,h⟩ := hasCompactZeroRepresentatives σ a ha hdiv
    exact HasFrameStabilizerCover.finite_volume σ a 0 (hasDyadicCover_of_compact Γ hc h)
  · exact hasFiniteFrameStabilizerVolume_of_ne_zero σ a i ha hσ hdiv hi

variable {r d : ℕ} (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
    {dx : Measure (ℝ ⊗[ℚ] B)} {dw : Measure σ.realSkew} {dy : Measure (ℝ ⊗[ℚ] B)ˣ}
    {ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B))}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]

local notation "ξ" => adelicFrameFiber σ a dx dw dy ν
local notation "D" => frameUnitaryDomain σ a

/-- Both distinguished orbit rectangles exist with the finite ambient
fundamental domain mass, for any Haar normalization. -/
theorem IsNormalizedFrameFamily.distinguished_rectangles
    (h : IsNormalizedFrameFamily σ a c b dx dw dy ν) (ha : IsUnit (a : B))
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (μ : Measure H) [μ.IsHaarMeasure] :
    HasFiniteDomainMass (ι).range μ (μ D) ∧
    HasFrameOrbitRectangle σ a ι μ T 0 (ξ 0) (μ D).toReal ∧
    HasFrameOrbitRectangle σ a ι μ T a (ξ a) (μ D).toReal := by
  have hf := hasFiniteFrameStabilizerVolume σ a ha hσ hdiv
  obtain ⟨m₀,h₀⟩ := h.exists_orbitMass σ a 0 c b ha hσ hdiv μ (hf 0)
  obtain ⟨m₁,h₁⟩ := h.exists_orbitMass σ a a c b ha hσ hdiv μ (hf a)
  obtain ⟨rfl,rfl⟩ := h.distinguished_masses_of_stabilizers σ a c b ha hσ hdiv μ hf h₀ h₁
  exact ⟨h.finite_domain_mass σ a c b ha hσ hdiv μ hf,h₀,h₁⟩

end Langlands.Global.WeilSiegel
