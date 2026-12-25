import Langlands.Endoscopy.Generic.ExponentialVolumes
import Langlands.Endoscopy.Generic.StabilizerExponentialProof
import Langlands.Endoscopy.Tempered.ExponentialHaarProof
import Langlands.Endoscopy.Tempered.SplitStabilizerVolumeProof

/-! # Comparing exponential subgroup and stabilizer volumes -/

noncomputable section
open scoped Topology NNReal
namespace Langlands.Endoscopy.Generic
open MulAction NormedSpace MeasureTheory MeasureTheory.Measure Filter Tempered HarmonicAnalysis
open _root_.Topology Module
universe g u

namespace ExponentialVolumes
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
  {A : Type u} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]
  {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : Type} [NormedAddCommGroup X] [NormedSpace F X] [CompleteSpace X]

-- The small exponential subgroup argument of `Tempered.SplitOrbitPatchProof`
-- works for any realization of the chart in a normed algebra.
private theorem small_image (i : X →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph X G)
    (L : AddSubgroup X) (hi : IsEmbedding i) (he : 0 ∈ e.source) (h₀ : e 0 = 1)
    (hrep : ∀ m ∈ e.source, ρ (e m) = exp (i m)) (hlo : IsOpen (L : Set X))
    (hlc : IsCompact (L : Set X)) {V : Set X} (hv : V ∈ 𝓝 (0 : X)) (t : ℕ → Fˣ)
    (ht : Tendsto (fun j => (t j : F)) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, let B := scaledSubgroup L (t j)
      (B : Set X) ⊆ V ∧ IsOpen (B : Set X) ∧ IsCompact (B : Set X) ∧
      ∃ K : Subgroup G, (K : Set G) = e '' (B : Set X) ∧ IsOpen (K : Set G) ∧
        IsCompact (K : Set G) := by
  obtain ⟨W, hw, hW, htrans⟩ := exponentialFactor i ρ e L 0 hi he h₀ hrep hlo hlc
    (by simp) (by simp)
  obtain ⟨U,hu,ho,h0⟩ := mem_nhds_iff.mp (inter_mem hv hw)
  have hmul := ho.preimage (continuous_fst.smul continuous_snd :
    Continuous (fun p : F × X => p.1 • p.2))
  have hs : ({0} : Set F) ×ˢ (L : Set X) ⊆ (fun p : F × X => p.1 • p.2) ⁻¹' U := by
    rintro ⟨a,y⟩ ⟨ha,-⟩
    change a = 0 at ha
    change a • y ∈ U
    rwa [ha, zero_smul]
  obtain ⟨T,M,ht₁,_,ht₀,hm,htm⟩ := generalized_tube_lemma isCompact_singleton hlc hmul hs
  filter_upwards [ht.eventually (ht₁.mem_nhds (ht₀ (Set.mem_singleton 0)))] with j hj
  let B := scaledSubgroup L (t j)
  have heq : (B : Set X) = Homeomorph.smul (t j) '' (L : Set X) := by
    ext x
    change (t j)⁻¹ • x ∈ L ↔ ∃ y ∈ L, t j • y = x
    constructor
    · exact fun hx => ⟨_, hx, smul_inv_smul _ _⟩
    · rintro ⟨y, hy, rfl⟩
      rwa [inv_smul_smul]
  have hsml : (B : Set X) ⊆ V ∩ W := by
    rw [heq]
    rintro _ ⟨y, hy, rfl⟩
    exact hu (htm (a := ((t j : F),y)) ⟨hj,hm hy⟩)
  have hbo : IsOpen (B : Set X) := heq.symm ▸ (Homeomorph.smul (t j)).isOpenMap _ hlo
  have hbc : IsCompact (B : Set X) := heq.symm ▸ hlc.image (Homeomorph.smul (t j)).continuous
  have hbw : (B : Set X) ⊆ W := hsml.trans Set.inter_subset_right
  have hbe := hbw.trans hW
  have hcos (x : X) (hx : x ∈ B) :
      (fun y => e (x + y)) '' (B : Set X) = (fun y => e x * e y) '' (B : Set X) :=
    ((htrans (t j) hbw).1 x (hbw hx)).2
  let K : Subgroup G := {
    carrier := e '' (B : Set X)
    one_mem' := ⟨0, B.zero_mem, h₀⟩
    mul_mem' := by
      rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      obtain ⟨z,hz,h⟩ := (Set.ext_iff.mp (hcos x hx) _).mpr ⟨y,hy,rfl⟩
      exact ⟨x + z, B.add_mem hx hz, h⟩
    inv_mem' := by
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,h⟩ := (Set.ext_iff.mp (hcos x hx) 1).mp
        ⟨-x, B.neg_mem hx, by simp [h₀]⟩
      exact ⟨y, hy, eq_inv_of_mul_eq_one_right h⟩ }
  exact ⟨hsml.trans Set.inter_subset_left, hbo, hbc, K, rfl,
    e.isOpen_image_of_subset_source hbo hbe, hbc.image_of_continuousOn (e.continuousOn.mono hbe)⟩
variable [CompleteSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F X]

private theorem volume [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (i : X →L[F] A) (ρ : G →* A)
    (e : OpenPartialHomeomorph X G) (L : AddSubgroup X) (hi : IsEmbedding i)
    (he : 0 ∈ e.source) (h₀ : e 0 = 1) (hrep : ∀ m ∈ e.source, ρ (e m) = exp (i m))
    (hlo : IsOpen (L : Set X)) (hlc : IsCompact (L : Set X)) :
    ∃ a : ℝ≥0, 0 < a ∧ ∀ V ∈ 𝓝 (0 : X), ∀ t : ℕ → Fˣ,
      Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
      ∀ᶠ n in atTop, (scaledSubgroup L (t n) : Set X) ⊆ V ∧
        ∃ K : Subgroup G, (K : Set G) = e '' (scaledSubgroup L (t n) : Set X) ∧
          IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧
          ((a • μ).real (K : Set G) : ℂ) = dilationRadius (t n) ^ finrank F X := by
  let _ : IsModuleTopology F X := isModuleTopologyOfFiniteDimensional
  let _ : LocallyCompactSpace X := locallyCompactSpace_of_finiteDimensional F _
  let _ : SecondCountableTopology X := secondCountableTopology_of_finiteDimensional F _
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let P : TopologicalSpace.PositiveCompacts X := ⟨⟨L,hlc⟩,by rw [hlo.interior_eq]; exact ⟨0,L.zero_mem⟩⟩
  let mX := addHaarMeasure P
  have hm : mX (L : Set X) = 1 := addHaarMeasure_self
  obtain ⟨a,ha,W,hw,_,hvol⟩ := exponentialHaar μ mX i ρ e L hi he h₀ hrep hlo hlc
  refine ⟨a,ha,?_⟩
  intro V hv t ht
  filter_upwards [small_image i ρ e L hi he h₀ hrep hlo hlc (inter_mem hv hw) t ht] with n hn
  obtain ⟨hs,ho,hc,K,hK,hko,hkc⟩ := hn
  refine ⟨hs.trans Set.inter_subset_left,K,hK,hko,hkc,?_⟩
  rw [hK,(hvol _ (hs.trans Set.inter_subset_right) ho hc).1]
  exact SplitBC.StabilizerVolume.scaled mX L hlo hm (t n)

end ExponentialVolumes

open ExponentialVolumes in
theorem exponentialVolumes : ExponentialVolumesStatement.{g,u} := by
  intro F _ _ _ _ _ _ A _ _ _ _ G _ _ _ Y _ _ _ _ i ρ e x d L H _ _ _ _ μ _ _ ν _ _
    hi he h1 hrep hn hact hd hlo hlc
  let C := LinearMap.ker d
  let j : C →L[F] Y := C.subtypeL
  let _ : CompleteSpace Y := FiniteDimensional.complete F Y
  let _ : CompleteSpace C := FiniteDimensional.complete F C
  have hj : IsClosedEmbedding j := LinearMap.isClosedEmbedding_of_injective C.ker_subtype
  let M := L.comap C.subtype.toAddMonoidHom
  have hmo : IsOpen (M : Set C) := hlo.preimage hj.continuous
  have hmc : IsCompact (M : Set C) := hj.isCompact_preimage hlc
  obtain ⟨V,f,ho,h0,hV,hstab,hf,hf1,hfe⟩ :=
    stabilizerExponential i ρ e x d hi.injective he h1 hrep hn hact hd
  have hf0 : 0 ∈ f.source := hf.symm ▸ (show (0 : C) ∈ Subtype.val ⁻¹' V from h0)
  have hρ (z : C) (hz : z ∈ f.source) : (ρ.comp H.subtype) (f z) = exp ((i.comp j) z) := by
    change ρ (f z).val = exp (i z.val)
    rw [hfe z hz]
    apply hrep
    rw [hf] at hz
    exact hV hz
  obtain ⟨a,ha,hg⟩ := volume μ i ρ e L hi he h1 hrep hlo hlc
  obtain ⟨b,hb,hh⟩ := volume ν (i.comp j) (ρ.comp H.subtype) f M
    (hi.comp hj.isEmbedding) hf0 hf1 hρ hmo hmc
  refine ⟨a,b,ha,hb,?_⟩
  intro t ht
  filter_upwards [hg V (ho.mem_nhds h0) t ht,hh _ (f.open_source.mem_nhds hf0) t ht] with n hg' hh'
  obtain ⟨hs,K,hK,hko,hkc,hkv⟩ := hg'
  obtain ⟨hs',J,hJ,_,_,hjv⟩ := hh'
  refine ⟨K,hK,hko,hkc,hkv,?_⟩
  have hset : {h : H | h.val ∈ K} = (J : Set H) := by
    change (Subtype.val : H → G) ⁻¹' (K : Set G) = _
    rw [hK,hJ]
    ext g
    constructor
    · rintro ⟨z,hz,hzg⟩
      have hzC : z ∈ C := (hstab z (hs hz)).mp (hzg.symm ▸ g.property)
      let y : C := ⟨z,hzC⟩
      have hy : y ∈ scaledSubgroup M (t n) := hz
      exact ⟨y,hy,Subtype.ext ((hfe y (hs' hy)).trans hzg)⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.val,hz,(hfe z (hs' hz)).symm⟩
  rw [hset]
  exact hjv

end Langlands.Endoscopy.Generic
