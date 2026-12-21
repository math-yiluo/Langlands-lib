import Langlands.Endoscopy.Tempered.SplitOrbitPatchStatement
import Langlands.Endoscopy.Tempered.SplitStabilizerVolumeProof
import Langlands.Endoscopy.Tempered.OrbitPatchLiftProof
import Langlands.Endoscopy.Tempered.SplitOrbitOpenProof
import Langlands.Endoscopy.Tempered.LieDimensionProof
import Langlands.Endoscopy.Tempered.ExponentialHaarProof
import Langlands.Analysis.Local.QuotientMeasureExistence

/-! # Construction of normalized orbit patches for the split principal orbits -/

noncomputable section
open scoped Topology _root_.Matrix NNReal ENNReal
namespace Langlands.Endoscopy.SplitBC
open Filter MeasureTheory MeasureTheory.Measure HarmonicAnalysis Tempered MulAction
  _root_.Topology ActionOrbital QuotientIntegration NormedSpace Module
namespace PrincipalPatch

private abbrev Above (I : Type) [LinearOrder I] := {p : I × I // p.1 < p.2}

private theorem count (I : Type) [Fintype I] [LinearOrder I] :
    2 * Fintype.card (Above I) + Fintype.card I = Fintype.card I * Fintype.card I := by
  let f : Above I ⊕ Above I ⊕ I → I × I := Sum.elim Subtype.val
    (Sum.elim (fun x => x.val.swap) (fun i => (i,i)))
  have hf : Function.Bijective f := by
    constructor
    · rintro (⟨⟨i,j⟩,h⟩|⟨⟨i,j⟩,h⟩|i) (⟨⟨k,l⟩,h'⟩|⟨⟨k,l⟩,h'⟩|k) he <;>
        simp [f] at * <;> grind
    · rintro ⟨i,j⟩
      rcases lt_trichotomy i j with h | h | h
      · exact ⟨.inl ⟨(i,j),h⟩, rfl⟩
      · exact ⟨.inr (.inr i), by simp [f,h]⟩
      · exact ⟨.inr (.inl ⟨(j,i),h⟩),rfl⟩
  have h := Fintype.card_congr (Equiv.ofBijective f hf)
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod] at h
  omega

section Dimension
variable (F : Type) [Field F] (b : Family) (n : ℕ)

private def upper : lieSpace b n F →ₗ[F] (Above (Index b n) → F) where
  toFun X p := (gram b n F * X.val) p.val.1 p.val.2
  map_add' X Y := by ext; simp [Matrix.mul_add]
  map_smul' c X := by ext; simp

private def diagonal : lieSpace b n F →ₗ[F] (Index b n → F) where
  toFun X i := (gram b n F * X.val) i i
  map_add' X Y := by ext; simp [Matrix.mul_add]
  map_smul' c X := by ext; simp

private theorem eq_zero (X : lieSpace b n F) (h : gram b n F * X.val = 0) : X = 0 := by
  apply Subtype.ext
  change X.val = (0 : Mat b n F)
  rw [← coe_gramUnit] at h
  exact (gramUnit b n F).isUnit.mul_right_inj.mp (h.trans (mul_zero _).symm)

private theorem adj (X : lieSpace b n F) :
    X.valᵀ * gram b n F = -(gram b n F * X.val) := eq_neg_of_add_eq_zero_left X.property

variable [CharZero F]

theorem dimension : finrank F (lieSpace b n F) = n + 2 * n ^ 2 := by
  have hc := count (Index b n)
  cases b with
  | sp =>
    have h : (gram .sp n F)ᵀ = -gram .sp n F := by
      ext i j
      by_cases he : j = i.rev
      · subst j
        have hi : n ≤ i.rev.val ↔ ¬n ≤ i.val := by
          rw [Fin.val_rev]; unfold Index size at i; simp [size]; omega
        simp only [Matrix.transpose_apply, Matrix.neg_apply, gram, Matrix.of_apply,
          Fin.rev_rev, ite_true, true_and, hi]
        split_ifs <;> simp_all
      · have he' : i ≠ j.rev := fun hx => he (by rw [hx, Fin.rev_rev])
        simp [gram, he, he']
    have hi : Function.Injective ((upper F .sp n).prod (diagonal F .sp n)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro X hx
      rw [LinearMap.prod_apply, Prod.mk_eq_zero] at hx
      have hs : (gram .sp n F * X.val)ᵀ = gram .sp n F * X.val := by
        rw [Matrix.transpose_mul, h, mul_neg, adj, neg_neg]
      apply eq_zero
      ext i j
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact congrFun hx.1 ⟨(i,j),hlt⟩
      · exact congrFun hx.2 i
      · rw [← hs, Matrix.transpose_apply]
        exact congrFun hx.1 ⟨(j,i),hgt⟩
    have hu := LinearMap.finrank_le_finrank_of_injective hi
    rw [finrank_prod, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card] at hu
    rw [show Fintype.card (Index .sp n) = 2*n from Fintype.card_fin _] at hu hc
    nlinarith [(lieDimension F).1 n]
  | oddSO =>
    have h : (gram .oddSO n F)ᵀ = gram .oddSO n F := by
      ext i j
      have he : i = j.rev ↔ j = i.rev := Fin.rev_eq_iff.symm.trans eq_comm
      simp [gram, he]
    have hi : Function.Injective (upper F .oddSO n) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro X hx
      have hs : (gram .oddSO n F * X.val)ᵀ = -(gram .oddSO n F * X.val) := by
        rw [Matrix.transpose_mul, h, adj]
      apply eq_zero
      ext i j
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact congrFun hx ⟨(i,j),hlt⟩
      · have hh := congrArg (fun A => A i i) hs
        have hz : (2 : F) * (gram .oddSO n F * X.val) i i = 0 := by
          rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hh
        exact (mul_eq_zero.mp hz).resolve_left two_ne_zero
      · have hh := congrArg (fun A => A i j) hs
        exact neg_eq_zero.mp (hh.symm.trans (congrFun hx ⟨(j,i),hgt⟩))
    have hu := LinearMap.finrank_le_finrank_of_injective hi
    rw [finrank_fintype_fun_eq_card] at hu
    rw [show Fintype.card (Index .oddSO n) = 2*n+1 from Fintype.card_fin _] at hc
    nlinarith [(lieDimension F).2.1 n]

end Dimension

private theorem simultaneous {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {H : Subgroup G} [MeasurableSpace H] [BorelSpace H]
    [MeasurableMul H] [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    {dg : Measure G} {dh : Measure H} [dh.IsMulRightInvariant] {ν : Measure (LeftQuotient H)}
    (h : IsCompatible H dg dh ν) (r : ℝ≥0) : IsCompatible H (r • dg) (r • dh) ν := by
  have hav (f : G → ℂ) : quotientAverage H (r • dh) f =
      fun q => (r : ℝ) • quotientAverage H dh f q := by
    funext q
    induction q using Quotient.inductionOn with
    | h g => rw [quotientAverage_mk, quotientAverage_mk, integral_smul_nnreal_measure, NNReal.smul_def]
  refine ⟨h.nonzero, h.regular, h.right_invariant, ?_, ?_⟩
  · intro f hf hc
    rw [hav]
    exact (h.averaging_integrable f hf hc).smul (r : ℝ)
  · intro f hf hc
    rw [hav, integral_smul, h.integral_formula f hf hc, integral_smul_nnreal_measure, NNReal.smul_def]

section Chart
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
  {A : Type} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : Type} [NormedAddCommGroup X] [NormedSpace F X] [CompleteSpace X]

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

end Chart

private theorem normalize {F X G : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [TopologicalSpace X] [IsModuleTopology F X] [MeasurableSpace X] [BorelSpace X]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (H : Subgroup G) (hc : IsClosed (H : Set G)) [MeasurableSpace H] [BorelSpace H]
    [MeasurableMul H] [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
    (dh : Measure H) [dh.IsHaarMeasure] [dh.IsMulRightInvariant]
    (μ : Measure X) [μ.IsAddHaarMeasure] (L : AddSubgroup X)
    (hlo : IsOpen (L : Set X)) (hlc : IsCompact (L : Set X)) :
    ∃ (r : ℝ≥0) (ν : Measure (LeftQuotient H)),
      (r : ℝ) = μ.real (L : Set X) ∧ (r • dh).IsHaarMeasure ∧
      (r⁻¹ • dg).IsHaarMeasure ∧ IsCompatible H dg (r • dh) ν ∧
      IsCompatible H (r⁻¹ • dg) dh ν ∧ ∀ (s : Fˣ) (U : Set G),
        dg.real U = μ.real (scaledSubgroup L s : Set X) →
        ((r⁻¹ • dg).real U : ℂ) = dilationRadius s ^ finrank F X := by
  let _ : IsTopologicalAddGroup X := IsModuleTopology.isTopologicalAddGroup F X
  let _ : LocallyCompactSpace H := hc.locallyCompactSpace
  let _ : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  let r := (μ (L : Set X)).toNNReal
  have hr : r ≠ 0 := (ENNReal.toNNReal_pos (hlo.measure_pos μ ⟨0,L.zero_mem⟩).ne'
    hlc.measure_ne_top).ne'
  have hm : (r⁻¹ • μ).IsAddHaarMeasure := IsAddHaarMeasure.nnreal_smul μ (inv_ne_zero hr)
  have hg : (r⁻¹ • dg).IsHaarMeasure := IsHaarMeasure.nnreal_smul dg (inv_ne_zero hr)
  have : (r⁻¹ • dg).Regular := Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have : dh.Regular := Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨ν,hν⟩ := compatibleMeasureExists H hc (r⁻¹ • dg) dh
  have hν' := simultaneous hν r
  rw [smul_inv_smul₀ hr] at hν'
  refine ⟨r,ν,rfl,IsHaarMeasure.nnreal_smul dh hr,hg,hν',hν,?_⟩
  have hμ : (r⁻¹ • μ) (L : Set X) = 1 := by
    rw [Measure.smul_apply, ENNReal.smul_def, ENNReal.coe_inv hr,
      ENNReal.coe_toNNReal hlc.measure_ne_top]
    exact ENNReal.inv_mul_cancel (hlo.measure_pos μ ⟨0,L.zero_mem⟩).ne' hlc.measure_ne_top
  intro s U he
  rw [← StabilizerVolume.scaled (r⁻¹ • μ) L hlo hμ s, measureReal_nnreal_smul_apply,
    measureReal_nnreal_smul_apply, he]

private theorem finite_complete (F X : Type) [NontriviallyNormedField F] [CompleteSpace F]
    [NormedAddCommGroup X] [NormedSpace F X] [FiniteDimensional F X] : CompleteSpace X :=
  FiniteDimensional.complete F X

end PrincipalPatch

open PrincipalPatch OrbitScaling
attribute [local instance] adjointAction
open scoped Matrix.Norms.Operator in
set_option maxHeartbeats 1200000 in
/-- Stabilizer and group rescalings by the same lattice volume leave the
quotient measure used for the principal orbital integral unchanged. -/
theorem splitOrbitPatch : SplitOrbitPatchStatement := by
  intro F _ _ _ _ _ b n c hc G Y hy H _ _ hBorel _ _ _ _ _ _ _ μ _ _ dY e L B d
    he h₀ hrep hlo hlc hbo hbc hd hmatch
  have hdim := dimension F b n
  refine ⟨hdim,?_⟩
  let _ := LocalGalois.localNormedField F
  let _ := LocalGalois.localNormedField_ultrametric F
  let _ := LocalGalois.localNormedField_complete F
  have := finite_complete F (Mat b n F)
  have := finite_complete F (lieSpace b n F)
  let _ : IsModuleTopology F (Mat b n F) := isModuleTopology_matrix F _ _
  let _ : SecondCountableTopology (Mat b n F) := secondCountableTopology_of_finiteDimensional F _
  let _ : LocallyCompactSpace G := locallyCompact_points b n F
  have hH : IsClosed (H : Set G) := by
    change IsClosed (stabilizer (points b n F) Y : Set (points b n F))
    rw [stab_eq Y]
    have h : Continuous (fun g : points b n F => g.val.val) :=
      Units.continuous_val.comp continuous_subtype_val
    exact isClosed_eq (h.mul continuous_const) (continuous_const.mul h)
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := Mat b n F)
  let _ : SecondCountableTopology (Mat b n F)ˣ := hval.isEmbedding.secondCountableTopology
  let _ : SecondCountableTopology G := TopologicalSpace.Subtype.secondCountableTopology
    (G : Set (Mat b n F)ˣ)
  let _ : T2Space G := inferInstanceAs (T2Space (points b n F))
  let i : lieSpace b n F →L[F] Mat b n F := (lieSpace b n F).subtype.toContinuousLinearMap
  let ρ : G →* Mat b n F := (Units.coeHom _).comp (points b n F).subtype
  have hi : IsEmbedding i := IsEmbedding.subtypeVal
  obtain ⟨a,ha,V,hv,hV,hsmall⟩ := @exponentialHaar F _ _ _ (Mat b n F) _ _ _
    G _ _ _ _ _ μ _ _ (lieSpace b n F) _ _ _ _ hBorel dY.measure dY.isAddHaar
    i ρ e L hi he h₀ hrep hlo hlc
  have hμ : (a • μ).IsHaarMeasure := IsHaarMeasure.nnreal_smul μ ha.ne'
  obtain ⟨dh,hh,hr,hvol⟩ := splitStabilizerVolume F b n c hc Y hy e L he h₀ hrep hlo hlc
  obtain ⟨r,ν,hr',hh',hg,hν,hν',hs⟩ := PrincipalPatch.normalize (F := F) H hH (a • μ) dh
    dY.measure L hlo hlc
  refine ⟨a,ha,hμ,inferInstance,r • dh,hh',inferInstance,ν,hν,⟨V,hv,hV,hsmall⟩,?_⟩
  intro t ht
  constructor
  · filter_upwards [hvol t ht] with j hj
    rw [measureReal_nnreal_smul_apply, Complex.ofReal_mul, hr', hj]
  intro D hD
  refine ⟨splitOrbitScaling F b n c hc Y hy (a • μ) (r • dh) ν hν D hD, ?_⟩
  refine ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    r⁻¹ • a • μ,hg,dh,hh,hr,ν,n,hν',hD,?_⟩
  have hn : ∀ k : ℕ, Y.val ^ k = 0 ↔ size b n ≤ k := by
    rw [hy]
    exact (splitCentralizer F b n c hc).2.1
  obtain ⟨u,h₁,hu,hsec⟩ := (splitOrbitOpen F b n Y hn).1
  have hsect : ∀ᶠ Z in 𝓝 Y, Z ∈ orbit G Y → u Z • Y = Z := by
    filter_upwards [hsec] with Z hZ hg
    apply hZ
    obtain ⟨g,rfl⟩ := hg
    let j : Mat b n F ≃ₐ[F] Mat b n F :=
      MulSemiringAction.toAlgEquiv F _ (ConjAct.toConjAct g.val)
    exact (show IsNilpotent Y.val from ⟨_, (hn _).mpr le_rfl⟩).map j
  have hlift := orbitPatchLift i ρ e Y d L B t hi he h₀ hrep (fun _ => rfl) hd
    ⟨u,h₁,hu,hsect⟩ hlo hlc hbo hbc hmatch ht
  filter_upwards [hlift, small_image i ρ e L hi he h₀ hrep hlo hlc hv t ht, hvol t ht]
    with j hj hK hj'
  obtain ⟨hsub,ho,hc',K,hKe,hKo,hKc⟩ := hK
  refine ⟨K,hKo,hKc,?_,?_,?_⟩
  · rw [← hKe] at hj
    exact hj
  · rw [hKe, hs (t j) _ (hsmall _ hsub ho hc').1, hdim]
  · exact (congrArg (fun U : Set G => (dh.real {h : H | (h : G) ∈ U} : ℂ)) hKe).trans hj'

end Langlands.Endoscopy.SplitBC
