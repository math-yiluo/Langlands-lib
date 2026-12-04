import Langlands.Global.AdelicEisensteinGenericImaginaryContinuation
import Langlands.Global.AdelicRelativeEisensteinCompactContinuation
import Langlands.Global.AdelicParabolicSliceAutomorphyReduction
import Langlands.Global.AdelicSymmetricFamilyDensity
import Langlands.Global.AdelicEisensteinConvolutionIdentity
import Langlands.Global.AdelicParameterTwistAutomorphyReduction

/-! # Intrinsic Levi expansions at generic imaginary parameters -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam I J) (h : I ≤ J)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (fam.p I) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsG : SmoothOfRelativeDimension d G.X.hom)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "M" => fam.M J
local notation "P" => fam.P I
local notation "GA" => AdelicGroupPoints F G
local notation "MA" => AdelicGroupPoints F M
local notation "low" => fam.intrinsicStandardFamily J
local notation "I₀" => fam.intrinsicStandardIndex J I h
local notation "t₀" => t.intrinsicPresentation h
local notation "mHom" => (fam.l J ≫ fam.p J)
local notation "mG" => map F M G mHom
local notation "uG" => map F (fam.U J) G (fam.iU J ≫ fam.p J)
local notation "KM" => K.comap (mG).toMonoidHom
local notation "pParam" => ComplexCharacterParameter F P
local notation "qParam" => ComplexCharacterParameter F ((low).P I₀)
local notation "hπ" => parameterRestrict (F := F) (t₀).ambientParabolicHom
local notation "hsM" => fam.leviSmooth J
local notation "calcM" => adelicDifferentialCommutator_of_smooth F M hsM
local notation "calcG" => adelicDifferentialCommutator_of_smooth F G hsG
local notation "scale" => fun m : MA => parameterPower F (fam.P J)
  (halfModulusParameter F (fam.P J)) (map F M (fam.P J) (fam.l J) m)

private local instance : IsAffineHom (M).X.hom :=
  (fam.isCompatible J).levi.isConnectedReductive.isAffineHom

set_option maxHeartbeats 3200000 in
/-- At a compact maximal on the standard Levis, the relative continuation is a finite
sum of ordinary continuations on each normalized Levi slice. Both holomorphy domains
have open dense trace in real coordinates on the imaginary parameters. -/
def RelativeEisensteinGenericLeviExpansionStatement : Prop :=
  ∀ (hbot : IsIwasawaCompact (fam.p fam.bot) K), 0 < N → IsClosedSubgroup rho →
  ∀ (hMax : IsMaximalCompactSubgroup F G K),
  ∀ (hLevi : ∀ L, IsMaximalCompactSubgroup F (fam.M L)
    (K.comap (map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom)),
  ∀ ψ : GA → ℂ,
    IsSquareIntegrableInducedForm K hMax.1 rho hsG calcG (fam.p I) (fam.iU I) (fam.l I) ψ →
    let hKM := t.intrinsicPresentation_isIwasawaCompact h hbot (hLevi J)
    let r := intrinsicRootPresentation (fam := fam) h
    letI := (low).mono_i
    letI := @Fintype.ofFinite _ ((low).connectedReductive.finite_relativeWeylGroup _ (low).maximalSplit)
    letI := r.mono_groupHom_f
    ∃ (n : ℕ) (v : Fin n → MA → ℂ) (E : Fin n → qParam → MA → ℂ)
      (D : Fin n → Set qParam) (C : K → Fin n → ℂ) (S : pParam → GA → ℂ),
    (∀ i, IsSquareIntegrableInducedForm KM (hLevi J).1 (rho.restrict mHom) hsM calcM
      ((low).p I₀) ((low).iU I₀) ((low).l I₀) (v i)) ∧
    (∀ i m, IsMeromorphicInCoordinatesOn (fun lam => E i lam m) (D i)) ∧
    (∀ i, ∃ R : ℝ, ∀ lam, r.IsRegularParameter
        ((low).isCompatible I₀).splitComponent.1.1.1 (low).maximalSplit.isSplitSubtorus.1 R lam →
      E i lam = hKM.eisensteinSeries (v i) lam) ∧
    (∀ i {m : ℕ} (e : (Fin m → ℝ) ≃ₗ[ℝ] RealCharacterParameter F ((low).P I₀)),
      IsOpen ((imaginaryParameter F ((low).P I₀) ∘ e) ⁻¹' D i) ∧
        Dense ((imaginaryParameter F ((low).P I₀) ∘ e) ⁻¹' D i)) ∧
    (∀ i, Continuous fun k => C k i) ∧
    let D₀ := ⋂ i, hπ ⁻¹' D i
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => S lam g) D₀) ∧
    (∀ {m : ℕ} (e : (Fin m → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P),
      IsOpen ((imaginaryParameter F P ∘ e) ⁻¹' D₀) ∧ Dense ((imaginaryParameter F P ∘ e) ⁻¹' D₀)) ∧
    (∀ lam ∈ D₀, ∀ (u : AdelicGroupPoints F (fam.U J)) (m : MA) (k : K),
      S lam (uG u * (mG m * k.val)) = scale m * ∑ i, C k i * E i (hπ lam) m) ∧
    ∃ R : ℝ, ∀ lam, t.IsIntrinsicRegularParameter h R lam →
      S lam = t.relativeEisensteinSeries (hK.parameterTwist ψ lam) ∧
      t.HasSummableRelativeSeries (hK.parameterTwist ψ lam)

set_option maxHeartbeats 6000000 in
theorem relativeEisensteinGenericLeviExpansion :
    t.RelativeEisensteinGenericLeviExpansionStatement h hK rho hsG := by
  classical
  intro hbot hN hρ hKmax hLevi ψ hψ
  let t' := t₀
  let : IsAffine t'.P.X.left := (low).affineP I₀
  let : IsClosedImmersion t'.p.hom.hom.left := (low).isClosedImmersion_p I₀
  let : IsClosedImmersion (t'.inclusion ≫ fam.p J).hom.hom.left := by
    rw [t'.inclusion_comp]
    infer_instance
  let hKM := t.intrinsicPresentation_isIwasawaCompact h hbot (hLevi J)
  let hKJ := fam.isIwasawaCompact_of_bot hbot J
  let r := intrinsicRootPresentation (fam := fam) h
  let : Mono r.data.i.hom.hom.left := (low).mono_i
  let : Fintype (relativeWeylGroup r.data.i) :=
    @Fintype.ofFinite _ ((low).connectedReductive.finite_relativeWeylGroup _ (low).maximalSplit)
  let : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left := r.mono_groupHom_f
  let hA := ((low).isCompatible I₀).splitComponent.1.1.1
  let hT := (low).maximalSplit.isSplitSubtorus.1
  let hG := (low).connectedReductive
  let hρM : IsClosedSubgroup (rho.restrict mHom) := (fam.isClosedSubgroup_levi J).comp hρ
  have hK' : IsIwasawaCompact (t'.inclusion ≫ fam.p J) K := t'.inclusion_comp ▸ hK
  have hTwist (lam : pParam) : hK'.parameterTwist ψ lam = hK.parameterTwist ψ lam := by
    have key (q : P ⟶ G) [IsClosedImmersion q.hom.hom.left] (hq : q = fam.p I)
        (hqK : IsIwasawaCompact q K) :
        hqK.parameterTwist ψ lam = hK.parameterTwist ψ lam := by
      subst q
      rfl
    exact key _ t'.inclusion_comp hK'
  have hrat : IsLeftInvariantUnder F G (rationalImage F (t'.inclusion ≫ fam.p J)) ψ := by
    rw [t'.inclusion_comp]
    exact fam.isLeftInvariantUnder_rationalImage_of_le le_rfl hψ.1.1
  obtain ⟨n, k₀, C, hC, hBasis⟩ :=
    normalizedLeviSliceBasis (fam.p J) (fam.l J) hKmax ψ hψ.1.2.1 hψ.1.2.2.1
  let v (i : Fin n) (m : MA) := normalizedLeviValue (fam.p J) (fam.l J) ψ m (k₀ i).val
  have hv (i : Fin n) :=
    intrinsicNormalizedLeviSliceL2 h rho hsG hKmax (hLevi J) hbot hLevi hρ ψ hψ (k₀ i)
  have hCont (i : Fin n) := eisensteinGenericImaginaryContinuation (t'.iU) r hA hT hKM
    hG t'.unipotentRadical (rho.restrict mHom) hN hρM hsM calcM (hLevi J) (v i) (hv i).1
  choose E D hE hReg hImag using hCont
  choose R₁ hR₁ using hReg
  have hS (i : Fin n) := eisensteinAbsoluteConvergence.exists_summable_eisensteinTerm r hA hT
    hG t'.unipotentRadical hKM (rho.restrict mHom) hsM calcM (hLevi J) hρM (hv i).1
  choose R₂ hR₂ using hS
  let B : ℝ := ∑ i, max (max (R₁ i) (R₂ i)) 0
  have hB (i : Fin n) : max (R₁ i) (R₂ i) ≤ B :=
    (le_max_left _ _).trans (Finset.single_le_sum (f := fun i => max (max (R₁ i) (R₂ i)) 0)
      (fun j _ => le_max_right _ _) (Finset.mem_univ _))
  let W (m : MA) (k : K) (lam : pParam) := scale m * ∑ i, C k i * E i (hπ lam) m
  let D₀ := ⋂ i, hπ ⁻¹' D i
  let : FiniteDimensional ℂ qParam := finiteDimensional_complexCharacterParameter r hG
  let : FiniteDimensional ℂ pParam :=
    (fam.intrinsicNestedParameterEquiv h).symm.finiteDimensional
  have hPull (i : Fin n) (m : MA) : IsMeromorphicInCoordinatesOn
      (fun lam => E i (hπ lam) m) (hπ ⁻¹' D i) :=
    surjectiveMeromorphicParameterPullback pParam qParam hπ
      t'.parameterRestrict_ambientParabolicHom_surjective _ (D i) (hE i m)
  have hD₀ : IsOpenDenseInCoordinates D₀ :=
    isOpenDenseInCoordinates_iInter (fun i => (hPull i 1).isOpenDenseInCoordinates)
  have hW (m : MA) (k : K) : IsMeromorphicInCoordinatesOn (W m k) D₀ := by
    apply UnitaryExponent.isMeromorphicInCoordinatesOn_mul_entire
      (c := fun _ => scale m) (fun _ _ => differentiable_const _)
    apply UnitaryExponent.isMeromorphicInCoordinatesOn_finsetSum Finset.univ hD₀
    intro i _
    exact UnitaryExponent.isMeromorphicInCoordinatesOn_mul_entire
      (c := fun _ => C k i) (fun _ _ => differentiable_const _)
      ((hPull i m).congr_mono hD₀ (iInter_subset _ i) (fun _ _ => rfl))
  have hTrace {m : ℕ} (e : (Fin m → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) :
      IsOpen ((imaginaryParameter F P ∘ e) ⁻¹' D₀) ∧ Dense ((imaginaryParameter F P ∘ e) ⁻¹' D₀) := by
    let π := realCharacterParameterPullback (F := F) t'.ambientParabolicHom
    have hπsurj : Function.Surjective π := by
      intro y
      refine ⟨realCharacterParameterPullback t'.innerParabolicProjection y, ?_⟩
      change (π.comp (realCharacterParameterPullback t'.innerParabolicProjection)) y = y
      rw [show π = realCharacterParameterPullback t'.ambientParabolicHom from rfl,
        ← realCharacterParameterPullback_comp, t'.ambientParabolicHom_comp_innerParabolicProjection,
        realCharacterParameterPullback_id, LinearMap.id_apply]
    have hπinj : Function.Injective π := by
      intro x y heq
      apply imaginaryParameter_injective P
      apply (fam.intrinsicNestedParameterEquiv h).injective
      simp only [← t.parameterRestrict_intrinsicPresentation h]
      change parameterRestrict t'.ambientParabolicHom (imaginaryParameter F P x) =
        parameterRestrict t'.ambientParabolicHom (imaginaryParameter F P y)
      simp only [t'.ambientParabolicHom_imaginaryParameter]
      exact congrArg (imaginaryParameter F ((low).P I₀)) heq
    let eM := e.trans (LinearEquiv.ofBijective π ⟨hπinj, hπsurj⟩)
    have he : (imaginaryParameter F P ∘ e) ⁻¹' D₀ =
        ⋂ i, (imaginaryParameter F ((low).P I₀) ∘ eM) ⁻¹' D i := by
      rw [preimage_iInter]
      apply iInter_congr
      intro i
      ext x
      change hπ (imaginaryParameter F P (e x)) ∈ D i ↔
        imaginaryParameter F ((low).P I₀) (π (e x)) ∈ D i
      rw [t'.ambientParabolicHom_imaginaryParameter]
      rfl
    rw [he]
    exact ⟨isOpen_iInter_of_finite (fun i => (hImag i eM).1),
      dense_iInter_of_isOpen (fun i => (hImag i eM).1) (fun i => (hImag i eM).2)⟩
  have hSlice (lam : pParam) (hreg : t.IsIntrinsicRegularParameter h B lam) (m : MA) (k : K) :
      W m k lam = t.relativeEisensteinSeries (hK.parameterTwist ψ lam) (mG m * k.val) ∧
      Summable (fun c : t.RelativeCosets => hK.parameterTwist ψ lam ((c.out : GA) * (mG m * k.val))) := by
    let φ := fun x => normalizedLeviValue (fam.p J) (fam.l J) ψ x k.val
    let mu := hπ lam
    have hterm (c : ParabolicRationalCosets F t'.p) : hKM.eisensteinTerm φ mu m c =
        ∑ i, C k i * hKM.eisensteinTerm (v i) mu m c := by
      simp only [IsIwasawaCompact.eisensteinTerm, IsIwasawaCompact.parameterTwist, φ, hBasis k,
        Finset.sum_mul, mul_assoc, v]
    have hsum (i : Fin n) : Summable (hKM.eisensteinTerm (v i) mu m) :=
      hR₂ i mu (isRegularParameter_mono r hA hT ((le_max_right _ _).trans (hB i)) hreg) m
    have hsumφ : Summable (hKM.eisensteinTerm φ mu m) := by
      rw [funext hterm]
      exact summable_sum (s := Finset.univ) (fun i _ => (hsum i).mul_left _)
    have hφ : φ = fun y => ∑ i, C k i * v i y := funext (hBasis k)
    have hval : hKM.eisensteinSeries φ mu m = ∑ i, C k i * E i mu m := by
      rw [hφ, hKM.eisensteinSeries_sum_mul v (C k) mu m hsum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [hR₁ i mu (isRegularParameter_mono r hA hT ((le_max_left _ _).trans (hB i)) hreg)]
    obtain ⟨hval', hSum⟩ := t'.relativeEisensteinLeviComparison hK' hKM (fun _ hm => hm) ψ hrat lam m k
    rw [← hTwist lam]
    exact ⟨(congrArg (scale m * ·) hval.symm).trans hval'.symm, hSum hsumφ⟩
  have hOuter (lam : pParam) (u : AdelicGroupPoints F (fam.U J)) (g : GA) :
      hK.parameterTwist ψ lam (uG u * g) = hK.parameterTwist ψ lam g := by
    obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp (fam.radical_le_of_le h _
      (SubgroupFunctor.mem_range.mpr ⟨u, rfl⟩))
    change map F (fam.U I) G (fam.iU I ≫ fam.p I) w = uG u at hw
    rw [← hw]
    exact hK.isLeftInvariantUnder_parameterTwist (fam.iU I) (fam.l I)
      (fam.isUnipotentRadical I).1.isUnipotent hψ.1.1 lam _ (Subgroup.mem_sup_left ⟨w, rfl⟩) g
  have hOuterTerm (lam : pParam) (u : AdelicGroupPoints F (fam.U J)) (g : GA) (c : t.RelativeCosets) :
      hK.parameterTwist ψ lam ((c.out : GA) * (uG u * g)) =
        hK.parameterTwist ψ lam ((c.out : GA) * g) := by
    obtain ⟨q, hq⟩ := (c.out : rationalImage F (fam.p J)).property
    let qA := rational F (fam.P J) q
    change map F (fam.P J) G (fam.p J) qA = (c.out : GA) at hq
    obtain ⟨w, hw⟩ := ParabolicSliceAutomorphy.exists_map_mul_radical_eq fam J qA u
    rw [← hq, ← mul_assoc, hw, mul_assoc, hOuter]
  have hAll (lam : pParam) (hreg : t.IsIntrinsicRegularParameter h B lam)
      (u : AdelicGroupPoints F (fam.U J)) (m : MA) (k : K) :
      W m k lam = t.relativeEisensteinSeries (hK.parameterTwist ψ lam) (uG u * (mG m * k.val)) ∧
      Summable (fun c : t.RelativeCosets =>
        hK.parameterTwist ψ lam ((c.out : GA) * (uG u * (mG m * k.val)))) := by
    simpa only [relativeEisensteinSeries, hOuterTerm] using hSlice lam hreg m k
  choose u m k he using (ParabolicSliceAutomorphy.exists_radical_levi_compact fam J hKJ)
  let S (lam : pParam) (g : GA) := W (m g) (k g) lam
  have hSreg (lam : pParam) (hreg : t.IsIntrinsicRegularParameter h B lam) (g : GA) :
      S lam g = t.relativeEisensteinSeries (hK.parameterTwist ψ lam) g ∧
      Summable (fun c : t.RelativeCosets => hK.parameterTwist ψ lam ((c.out : GA) * g)) := by
    simpa only [S, ← he g] using hAll lam hreg (u g) (m g) (k g)
  refine ⟨n, v, E, D, C, S, hv, hE, fun i => ⟨R₁ i, hR₁ i⟩, hImag, hC, fun g => hW _ _, @hTrace, ?_, ?_⟩
  · intro lam hlam u₀ m₀ k₀
    let g := uG u₀ * (mG m₀ * k₀.val)
    obtain ⟨l', ⟨e⟩⟩ := exists_complexParameterEquiv hG ((low).isCompatible I₀).parabolic
    let eG := e.trans (fam.intrinsicNestedParameterEquiv h).symm
    let O := {z | r.IsRegularParameter hA hT B (e z)}
    refine (hW (m g) (k g)).eqOn_of_eqOn_open (hW m₀ k₀) eG
      (r.isOpen_regularParameter_inCoordinates hA hT B e)
      (r.nonempty_regularParameter_inCoordinates hA hT B e) (O := O) (fun z hz => ?_) ⟨hlam, hlam⟩
    have hreg : t.IsIntrinsicRegularParameter h B (eG z) := by
      change r.IsRegularParameter hA hT B (hπ (eG z))
      rw [t.parameterRestrict_intrinsicPresentation h]
      have hz' : r.IsRegularParameter hA hT B (e z) := hz.1
      simpa only [eG, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using hz'
    exact (hSreg (eG z) hreg g).1.trans (hAll (eG z) hreg u₀ m₀ k₀).1.symm
  · exact ⟨B, fun lam hreg => ⟨funext (fun g => (hSreg lam hreg g).1), fun g => (hSreg lam hreg g).2⟩⟩

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic
