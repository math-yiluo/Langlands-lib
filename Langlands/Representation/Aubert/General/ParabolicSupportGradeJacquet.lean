import Langlands.Representation.Aubert.General.ParabolicSupportGradeSurvivor

/-!
# Grades of the parabolic support filtration through a Jacquet module

Let `P = M ⋉ U` and `Q = L ⋉ V` be semidirect decompositions in a nonarchimedean,
locally compact Hausdorff group `A`, as for the surviving grades in
`Langlands.Representation.Aubert.General.ParabolicSupportGradeSurvivor`. For the orbit through
`P w⁻¹`, set `R = L ∩ w P w⁻¹ = M' ⋉ U'` and `X = V ∩ w P w⁻¹`. Here the inducing
representation may act nontrivially on `w⁻¹ X w`: assume a subgroup `N' ≤ M`, normalized by a
subgroup `M'' ≤ M`, such that `w N' w⁻¹ ≤ V`, and the Levi component of every element of
`P ∩ w⁻¹ V w` lies in `N'`. Inverse conjugation by `w` gives a topological group isomorphism
`c : M' ≅ M''`, and the Haar scaling characters satisfy
`δ_V(l) δ_U(c(pr_{M'} l)) δ_{N'}(c(pr_{M'} l)) = δ_X(l)^2 δ_{U'}(l)` for all `l ∈ R`.

The normalized `V`-coinvariants of the orbit piece for `δ_U^{1/2} σ` identify with compact
induction from `R` to `L` of `δ_{U'}^{1/2} (r_{N'} σ ∘ c ∘ pr_{M'})`, where
`r_{N'} σ = δ_{N'}^{-1/2} σ_{N'}` is the normalized Jacquet module of `σ` along `N'`, a
representation of `M''`. If `R \ L` is compact, this is the normalized smooth induction
`i_R^L (r_{N'} σ ∘ c)`, and the corresponding grade of the support filtration of `r_Q ∘ i_P`
is that smooth induction. When `N'` is trivial this recovers the surviving grades.
-/

noncomputable section

open CategoryTheory
open scoped NNReal

namespace Langlands.Aubert.General

universe u uV

section Coinvariants

variable {G : Type*} [Group G] {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- If a representation `ρ` of `K` acts through a surjective homomorphism `f : K →* N` onto a
subgroup `N` of `S` followed by a representation `σ` of `S` on the same space, the coinvariant
relations of `ρ` are the Jacquet relations of `σ` along `N`. -/
theorem coinvariantsKer_eq_relations {K S : Type*} [Group K] [Group S]
    (ρ : Representation ℂ K W) (σ : Representation ℂ S W) (N : Subgroup S) (f : K →* N)
    (hf : Function.Surjective f) (h : ∀ k : K, ρ k = σ (f k)) :
    Representation.Coinvariants.ker ρ = Jacquet.Localization.relations σ N 1 := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨k, v⟩, rfl⟩
    rw [SetLike.mem_coe]
    have hk := Jacquet.Localization.sub_mem_relations σ N 1 (f k) v
    simp only [MonoidHom.one_apply, Units.val_one, one_smul] at hk
    change ρ k v - v ∈ Jacquet.Localization.relations σ N 1
    rw [h k]
    exact hk
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨n, v⟩, rfl⟩
    rw [SetLike.mem_coe]
    obtain ⟨k, rfl⟩ := hf n
    have hk := Representation.Coinvariants.sub_mem_ker (ρ := ρ) k v
    rw [h k] at hk
    change σ (f k) v - ((1 : N →* ℂˣ) (f k) : ℂ) • v ∈ Representation.Coinvariants.ker ρ
    simpa only [MonoidHom.one_apply, Units.val_one, one_smul] using hk

/-- Twisting the coinvariants along a normal subgroup by two characters and restricting along a
homomorphism: when the coinvariant relations form the submodule `K'` and a representation `τ`
on `W ⧸ K'` is given by the same scalars times the descended action, the identity of
quotients identifies the two representations. -/
def twistCoinvariantsEquivOfKerEq {S : Type*} [Group S] (ρ : Representation ℂ G W)
    (N : Subgroup G) [N.Normal] (K' : Submodule ℂ W)
    (hK : Representation.Coinvariants.ker (ρ.comp N.subtype) = K')
    (a : S →* G) (χ₁ χ₂ : S →* ℂˣ) (τ : Representation ℂ S (W ⧸ K'))
    (hτ : ∀ (g : S) (v : W), τ g (K'.mkQ v) =
      (((χ₁ g : ℂˣ) : ℂ) * ((χ₂ g : ℂˣ) : ℂ)) • K'.mkQ (ρ (a g) v)) :
    (twist χ₁ (twist χ₂ ((ρ.toCoinvariants N).comp a))).Equiv τ := by
  let e : Representation.Coinvariants (ρ.comp N.subtype) ≃ₗ[ℂ] W ⧸ K' :=
    Submodule.quotEquivOfEq _ _ hK
  refine Representation.Equiv.mk e (fun g => ?_)
  apply LinearMap.ext
  intro z
  induction z using Representation.Coinvariants.induction_on with
  | h v =>
    change e (((χ₁ g : ℂˣ) : ℂ) • ((χ₂ g : ℂˣ) : ℂ) •
        Representation.Coinvariants.mk _ (ρ (a g) v)) =
      τ g (e (Representation.Coinvariants.mk _ v))
    rw [map_smul, map_smul, ← mul_smul]
    exact (hτ g v).symm

end Coinvariants

section Scalar

/-- The scalar identity behind the coefficient of a grade through a Jacquet module: if
`δ_V · δ_U · δ_N = δ_X² · δ_{U'}` for positive reals, then
`δ_V^{-1/2} · (δ_V / δ_X) · δ_U^{1/2} = δ_{U'}^{1/2} · δ_N^{-1/2}`. -/
theorem jacquet_scalar_identity (mV mU mN mX mU' : ℝ≥0ˣ)
    (h : (mV : ℝ≥0) * mU * mN = (mX : ℝ≥0) ^ 2 * mU') :
    (((NNReal.sqrt (mV : ℝ≥0) : ℝ) : ℂ))⁻¹ * ((((mV / mX : ℝ≥0ˣ) : ℝ≥0) : ℝ) : ℂ) *
        ((NNReal.sqrt (mU : ℝ≥0) : ℝ) : ℂ) =
      ((NNReal.sqrt (mU' : ℝ≥0) : ℝ) : ℂ) * (((NNReal.sqrt (mN : ℝ≥0) : ℝ) : ℂ))⁻¹ := by
  have hX : (mX : ℝ≥0) ≠ 0 := mX.ne_zero
  have hN : (mN : ℝ≥0) ≠ 0 := mN.ne_zero
  have key : (NNReal.sqrt (mV : ℝ≥0))⁻¹ * ((mV : ℝ≥0) / mX) * NNReal.sqrt (mU : ℝ≥0) =
      NNReal.sqrt (mU' : ℝ≥0) * (NNReal.sqrt (mN : ℝ≥0))⁻¹ := by
    have h' : (mU' : ℝ≥0) = (mV : ℝ≥0) * mU * mN / (mX : ℝ≥0) ^ 2 := by
      rw [h, mul_div_cancel_left₀ _ (pow_ne_zero 2 hX)]
    rw [h', NNReal.sqrt_div, NNReal.sqrt_mul, NNReal.sqrt_mul, NNReal.sqrt_sq]
    have ha : NNReal.sqrt (mV : ℝ≥0) ≠ 0 := by
      rw [Ne, NNReal.sqrt_eq_zero]
      exact mV.ne_zero
    have hb : NNReal.sqrt (mN : ℝ≥0) ≠ 0 := by
      rw [Ne, NNReal.sqrt_eq_zero]
      exact hN
    set a := NNReal.sqrt (mV : ℝ≥0) with ha_def
    have hv : (mV : ℝ≥0) = a * a := (NNReal.mul_self_sqrt _).symm
    rw [hv]
    field_simp
  have key' := congrArg (fun x : ℝ≥0 => ((x : ℝ) : ℂ)) key
  simp only [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_div, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_div] at key'
  rw [← key']
  push_cast
  rfl

end Scalar

section Coefficient

variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [LocallyCompactSpace A]
  {P M U Q L V : Subgroup A}
  (dP : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set A))
  (dQ : IsSemidirectDecomposition Q L V) (w : A)
  {R M' U' : Subgroup L} (dR : IsSemidirectDecomposition R M' U')
  {M'' N' : Subgroup M}

omit [IsTopologicalGroup A] [LocallyCompactSpace A] in
include dQ in
/-- On `R`, the coefficient projection `x ↦ pr_M(w⁻¹ x w)` is `c ∘ pr_{M'}`, for an
isomorphism `c` of `M'` onto a subgroup `M''` of `M` given by inverse conjugation. -/
theorem jacquet_coefficientProjection (c : M' ≃ₜ* M'')
    (hc : ∀ m : M', (((c m : M) : A)) = w⁻¹ * ((m : L) : A) * w)
    (hU'U : ∀ u : L, u ∈ U' → w⁻¹ * (u : A) * w ∈ U) (l : L) (hl : l ∈ R)
    (hH : Subgroup.inclusion dQ.levi_le l ∈ (Q ⊓ P.map (MulAut.conj w).toMonoidHom).subgroupOf Q) :
    geometricCoefficientProjection Q P M U dP w ⟨Subgroup.inclusion dQ.levi_le l, hH⟩ =
      (c (dR.projection ⟨l, hl⟩) : M) := by
  rw [geometricCoefficientProjection_apply, dP.projection_eq_iff, hc]
  have h1 := dR.projection_inv_mul_mem ⟨l, hl⟩
  have h2 := hU'U _ h1
  convert h2 using 1
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inclusion]
  group

omit [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] in
/-- On the kernel of the Levi projection, the coefficient projection takes values in `N'`
and is onto `N'`. -/
theorem jacquet_coefficientProjection_ker
    (hNV : ∀ n : M, n ∈ N' → w * (n : A) * w⁻¹ ∈ V)
    (hNP : ∀ p : P, w * (p : A) * w⁻¹ ∈ V → dP.projection p ∈ N') :
    ∃ f : dQ.projection.ker.comap
        ((Q ⊓ P.map (MulAut.conj w).toMonoidHom).subgroupOf Q).subtype →* N',
      Function.Surjective f ∧
        ∀ x, (f x : M) = geometricCoefficientProjection Q P M U dP w x.1 := by
  let H := (Q ⊓ P.map (MulAut.conj w).toMonoidHom).subgroupOf Q
  let K := dQ.projection.ker.comap H.subtype
  have hmem (x : K) : geometricCoefficientProjection Q P M U dP w x.1 ∈ N' := by
    have e := geometricCoefficientProjection_apply Q P M U dP w x.1
    rw [e]
    apply hNP
    have hxV : (((x : H) : Q) : A) ∈ V := (dQ.projection_eq_one_iff _).mp x.2
    convert hxV using 1
    group
  refine ⟨((geometricCoefficientProjection Q P M U dP w).comp K.subtype).codRestrict N' hmem,
    ?_, fun _ => rfl⟩
  intro n
  have hnV := hNV n n.2
  have hnQ : w * ((n : M) : A) * w⁻¹ ∈ Q := dQ.unipotent_le hnV
  have hnF : w * ((n : M) : A) * w⁻¹ ∈ P.map (MulAut.conj w).toMonoidHom := by
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using
      dP.levi_le (n : M).2
  let q : Q := ⟨w * ((n : M) : A) * w⁻¹, hnQ⟩
  have hqH : q ∈ H := ⟨hnQ, hnF⟩
  have hqK : (⟨q, hqH⟩ : H) ∈ K := (dQ.projection_eq_one_iff q).mpr hnV
  refine ⟨⟨⟨q, hqH⟩, hqK⟩, Subtype.ext ?_⟩
  change geometricCoefficientProjection Q P M U dP w ⟨q, hqH⟩ = (n : M)
  rw [geometricCoefficientProjection_apply, dP.projection_eq_iff]
  change ((n : M) : A)⁻¹ * (w⁻¹ * (w * ((n : M) : A) * w⁻¹) * w) ∈ U
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  exact U.one_mem

end Coefficient

section HalfCharacter

variable {A : Type u} [Group A] [TopologicalSpace A]
  [LocallyCompactSpace A] [NonarchimedeanGroup A]
  {P M U : Subgroup A} (dP : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set A))

/-- The half modulus `δ_U^{1/2}` of `M` is trivial on a subgroup of `M` that is a limit of
compact subgroups. -/
theorem closedHalfCharacter_eq_one_of_le_levi {N' : Subgroup M}
    (hNc : Jacquet.Localization.IsLimitOfCompactSubgroups N') (n : N') :
    HaarModulus.closedHalfCharacter U hU M dP.levi_le_normalizer (n : M) = 1 := by
  have h := positiveCharacter_eq_one_of_isLimitOfCompactSubgroups hNc
    ((HaarModulus.closedRestrictCharacter U hU M dP.levi_le_normalizer).comp N'.subtype)
    ((HaarModulus.isOpen_ker_closedRestrictCharacter U hU M dP.levi_le_normalizer).preimage
      continuous_subtype_val) n
  change HaarModulus.closedRestrictCharacter U hU M dP.levi_le_normalizer (n : M) = 1 at h
  apply Units.ext
  change ((NNReal.sqrt (HaarModulus.closedRestrictCharacter U hU M dP.levi_le_normalizer
    (n : M) : ℝ≥0) : ℝ) : ℂ) = 1
  rw [h]
  simp

end HalfCharacter

section Main

open HaarModulus

variable {A : Type u} [Group A] [TopologicalSpace A] [LocallyCompactSpace A]
  [NonarchimedeanGroup A] [T2Space A]
  {P M U Q L V : Subgroup A}
  (dP : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set A))
  (hp : Continuous dP.projection) (hUc : Jacquet.Localization.IsLimitOfCompactSubgroups U)
  (dQ : IsSemidirectDecomposition Q L V) (hV : IsClosed (V : Set A))
  (hq : Continuous dQ.projection) (hP : IsClosed (P : Set A)) (hQ : IsClosed (Q : Set A))
  (hVc : Jacquet.Localization.IsLimitOfCompactSubgroups (V.subgroupOf Q))
  (w : A) {R M' U' : Subgroup L} (dR : IsSemidirectDecomposition R M' U')
  [LocallyCompactSpace L] (hU' : IsClosed (U' : Set L))
  [LocallyCompactSpace M] {M'' N' : Subgroup M} (hN' : IsClosed (N' : Set M))
  (hM''N' : M'' ≤ Subgroup.normalizer (N' : Set M))
  (hNc : Jacquet.Localization.IsLimitOfCompactSubgroups N')
  (hR : ∀ l : L, l ∈ R ↔ w⁻¹ * (l : A) * w ∈ P)
  (hproj : ∀ q : Q, w⁻¹ * (q : A) * w ∈ P → w⁻¹ * ((dQ.projection q : L) : A) * w ∈ P)
  (hNV : ∀ n : M, n ∈ N' → w * (n : A) * w⁻¹ ∈ V)
  (hNP : ∀ p : P, w * (p : A) * w⁻¹ ∈ V → dP.projection p ∈ N')
  (c : M' ≃ₜ* M'') (hc : ∀ m : M', (((c m : M) : A)) = w⁻¹ * ((m : L) : A) * w)
  (hU'U : ∀ u : L, u ∈ U' → w⁻¹ * (u : A) * w ∈ U)
  (hχ : ∀ l : R,
    (closedRestrictCharacter V hV L dQ.levi_le_normalizer (l : L) : ℝ≥0) *
        closedRestrictCharacter U hU M dP.levi_le_normalizer (c (dR.projection l) : M) *
        closedRestrictCharacter N' hN' M'' hM''N' (c (dR.projection l)) =
      (closedNormalizerCharacter (V ⊓ P.map (MulAut.conj w).toMonoidHom)
          (hV.inter (isClosed_conjMap w hP))
          ⟨((l : L) : A), survivor_mem_normalizer dQ w hR (l : L) l.2⟩ : ℝ≥0) ^ 2 *
        closedRestrictCharacter U' hU' R dR.le_normalizer l)

set_option maxHeartbeats 1600000 in
include hp hUc hq hQ hVc hproj hNc hNV hNP hc hU'U hχ in
/-- **Orbit pieces through a Jacquet module, compact form.** The normalized
`V`-coinvariants of the orbit piece of the inducing covariance `δ_U^{1/2} σ` at `w` are the
compact induction from `R` of `δ_{U'}^{1/2} (r_{N'} σ ∘ c ∘ pr_{M'})`. -/
theorem nonempty_orbitPiece_compactInduced_jacquet_iso (σ : SmoothRep.{0, u, uV} ℂ M) :
    Nonempty ((smoothParabolicInducingFunctor.{u, uV} dP hU hp ⋙
        Geometric.orbitPiece.{0, u, uV} P Q w ⋙ parabolicCoinvariantsFunctor dQ hV).obj σ ≅
      Rep.of (Induction.compactInduced R (twist (closedHalfCharacter U' hU' R dR.le_normalizer)
        (((normalizedJacquetFunctor N' M'' hN' hM''N').obj σ).representation.comp
          (c.toMonoidHom.comp dR.projection))))) := by
  have : LocallyCompactSpace Q := hQ.locallyCompactSpace
  have : LocallyCompactSpace V := hV.locallyCompactSpace
  let F : Subgroup A := P.map (MulAut.conj w).toMonoidHom
  let H : Subgroup Q := (Q ⊓ F).subgroupOf Q
  let Stg : Subgroup Q := survivorStage dQ R
  let s : L →* Q := Subgroup.inclusion dQ.levi_le
  have hrs : ∀ l, dQ.projection (s l) = l := fun l => dQ.projection_levi l
  have hker : dQ.projection.ker ≤ Stg := ker_le_survivorStage dQ R
  have hStg : IsClosed (Stg : Set Q) := (isClosed_survivorLevi w hR hP).preimage hq
  have hH : IsClosed (H : Set Q) := isClosed_geometricTarget w hP hQ
  have hN : IsClosed (dQ.projection.ker : Set Q) :=
    CorrectedFiltration.isClosed_projection_ker dQ hV
  have hHP : H ≤ Stg := geometricTarget_le_survivorStage dQ w hR hproj
  have hsH : ∀ l : Stg.comap s, s (l : L) ∈ H := survivor_section_mem dQ w hR
  have hHPc : IsClosed ((H.subgroupOf Stg : Subgroup Stg) : Set Stg) :=
    hH.preimage continuous_subtype_val
  have hρH : IsSmooth (survivorInducingCoefficient dP hU w σ) :=
    isSmooth_comp _ (continuous_geometricCoefficientProjection Q P M U dP w hp)
      ((isSmooth_twist_closedHalfCharacter_iff U hU M dP.levi_le_normalizer
        σ.representation).mpr σ.isSmooth)
  have hs : Continuous s := continuous_subtype_val.subtype_mk _
  have : LocallyCompactSpace (Induction.splitStagesRetraction dQ.projection s hrs Stg hker).ker :=
    (Induction.splitStagesAmbientKernelEquiv dQ Stg hker).toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let : MeasurableSpace (Induction.splitStagesRetraction dQ.projection s hrs Stg hker).ker :=
    borel _
  have : BorelSpace (Induction.splitStagesRetraction dQ.projection s hrs Stg hker).ker := ⟨rfl⟩
  let : MeasurableSpace ((H.subgroupOf Stg).comap
      (Induction.splitStagesRetraction dQ.projection s hrs Stg hker).ker.subtype) := borel _
  have : BorelSpace ((H.subgroupOf Stg).comap
      (Induction.splitStagesRetraction dQ.projection s hrs Stg hker).ker.subtype) := ⟨rfl⟩
  let : MeasurableSpace (QuotientIntegration.LeftQuotient ((H.subgroupOf Stg).comap
      (Induction.splitStagesRetraction dQ.projection s hrs Stg hker).ker.subtype)) := borel _
  have : BorelSpace (QuotientIntegration.LeftQuotient ((H.subgroupOf Stg).comap
      (Induction.splitStagesRetraction dQ.projection s hrs Stg hker).ker.subtype)) := ⟨rfl⟩
  let E1 := Induction.Coefficient.splitStagesCoveredCompactEquiv dQ.projection s hrs Stg H hker
    hStg hH hN (projectionKer_compactOpenCover dQ hQ hV hVc) hHP hsH
    (survivorInducingCoefficient dP hU w σ) hρH hq hs
  let e2 := (orbitPieceCoinvariantsIso.{u, uV} dQ dP w hV hU hp hUc).app σ
  have hSR : Stg.comap s ≤ R := (survivorStage_comap dQ R).le
  let a := Induction.splitStagesInducingSection s Stg H hsH
  let χ₁ := (parabolicInverseHalfCharacter dQ hV).toMonoidHom.comp (Stg.comap s).subtype
  let χratio := Induction.splitKernelHaarRatio
    (Induction.splitStagesRetraction dQ.projection s hrs Stg hker)
    (MonoidHom.subgroupComap s Stg) (H.subgroupOf Stg) hsH hHPc
  let χ₂ := Jacquet.complexCharacter χratio
  let J := (normalizedJacquetFunctor N' M'' hN' hM''N').obj σ
  let Kq := Jacquet.Localization.relations σ.representation N' 1
  let τ := twist (closedHalfCharacter U' hU' R dR.le_normalizer)
    (J.representation.comp (c.toMonoidHom.comp dR.projection))
  obtain ⟨f, hf, hfx⟩ := jacquet_coefficientProjection_ker (U := U) dP dQ w hNV hNP
  have hK : Representation.Coinvariants.ker ((survivorInducingCoefficient dP hU w σ).comp
      (dQ.projection.ker.comap H.subtype).subtype) = Kq := by
    refine coinvariantsKer_eq_relations _ σ.representation N' f hf (fun k => ?_)
    apply LinearMap.ext
    intro v
    change ((closedHalfCharacter U hU M dP.levi_le_normalizer
        (geometricCoefficientProjection Q P M U dP w k.1) : ℂˣ) : ℂ) •
        σ.representation (geometricCoefficientProjection Q P M U dP w k.1) v =
      σ.representation (f k : M) v
    rw [← hfx k, closedHalfCharacter_eq_one_of_le_levi dP hU hNc (f k), Units.val_one,
      one_smul]
  have hτ (g : Stg.comap s) (v : σ) :
      (τ.comp (Subgroup.inclusion hSR)) g (Kq.mkQ v) =
        ((χ₁ g : ℂ) * (χ₂ g : ℂ)) • Kq.mkQ (survivorInducingCoefficient dP hU w σ (a g) v) := by
    let l : R := ⟨g, hSR g.2⟩
    let m'' := c (dR.projection l)
    let m : M := m''
    let mV := closedRestrictCharacter V hV L dQ.levi_le_normalizer (g : L)
    let mX := closedNormalizerCharacter (V ⊓ F) (hV.inter (isClosed_conjMap w hP))
      ⟨((g : L) : A), survivor_mem_normalizer dQ w hR (g : L) l.2⟩
    let mU := closedRestrictCharacter U hU M dP.levi_le_normalizer m
    let mN := closedRestrictCharacter N' hN' M'' hM''N' m''
    let mU' := closedRestrictCharacter U' hU' R dR.le_normalizer l
    have hcp := jacquet_coefficientProjection dP dQ w dR c hc hU'U (g : L) l.2 (hsH g)
    have hratio : χratio g = mV / mX :=
      Induction.splitStagesAmbientHaarRatio_apply dQ Stg hker F hV
        (isClosed_conjMap w hP) hsH hHPc g
    have h₁ : (χ₁ g : ℂ) = ((NNReal.sqrt (mV : ℝ≥0) : ℝ) : ℂ)⁻¹ :=
      Jacquet.inverseHalfCharacter_apply _ (g : L)
    have h₂ : (χ₂ g : ℂ) = ((((mV / mX : ℝ≥0ˣ) : ℝ≥0) : ℝ) : ℂ) :=
      (Jacquet.complexCharacter_apply χratio g).trans
        (congrArg (fun x : ℝ≥0ˣ => (((x : ℝ≥0) : ℝ) : ℂ)) hratio)
    have hcoeff : survivorInducingCoefficient dP hU w σ (a g) v =
        ((NNReal.sqrt (mU : ℝ≥0) : ℝ) : ℂ) • σ.representation m v :=
      congrArg (fun x : M =>
        (closedHalfCharacter U hU M dP.levi_le_normalizer x : ℂ) • σ.representation x v) hcp
    have hJ : J.representation m'' (Kq.mkQ v) =
        ((NNReal.sqrt (mN : ℝ≥0) : ℝ) : ℂ)⁻¹ • Kq.mkQ (σ.representation m v) := by
      have h0 := normalizedJacquetFunctor_obj_apply N' M'' hN' hM''N' σ m'' v
      rw [HaarModulus.closedInverseHalfCharacter, Jacquet.inverseHalfCharacter_apply] at h0
      exact h0
    have hscal : (χ₁ g : ℂ) * (χ₂ g : ℂ) * ((NNReal.sqrt (mU : ℝ≥0) : ℝ) : ℂ) =
        ((NNReal.sqrt (mU' : ℝ≥0) : ℝ) : ℂ) * ((NNReal.sqrt (mN : ℝ≥0) : ℝ) : ℂ)⁻¹ :=
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) h₁ h₂) rfl).trans
        (jacquet_scalar_identity mV mU mN mX mU' (hχ l))
    have hL : (τ.comp (Subgroup.inclusion hSR)) g (Kq.mkQ v) =
        ((NNReal.sqrt (mU' : ℝ≥0) : ℝ) : ℂ) • J.representation m'' (Kq.mkQ v) := rfl
    rw [hL, hJ, hcoeff, map_smul]
    change ((NNReal.sqrt (mU' : ℝ≥0) : ℝ) : ℂ) • (((NNReal.sqrt (mN : ℝ≥0) : ℝ) : ℂ)⁻¹ •
        Kq.mkQ (σ.representation m v)) = ((χ₁ g : ℂ) * (χ₂ g : ℂ)) •
          (((NNReal.sqrt (mU : ℝ≥0) : ℝ) : ℂ) • Kq.mkQ (σ.representation m v))
    rw [smul_smul, smul_smul, hscal]
  exact ⟨e2 ≪≫ Rep.mkIso ((twistEquiv _ E1).trans
    ((Induction.compactInductionTwistEquiv (Stg.comap s) (parabolicInverseHalfCharacter dQ hV)
      _).trans ((Induction.Coefficient.compactInducedEquiv (Stg.comap s)
        (twistCoinvariantsEquivOfKerEq (survivorInducingCoefficient dP hU w σ)
          (dQ.projection.ker.comap H.subtype) Kq hK
          a χ₁ χ₂ (τ.comp (Subgroup.inclusion hSR)) hτ)).trans
        (compactInducedSubgroupEqEquiv (survivorStage_comap dQ R) _ _
          (fun _ _ _ => rfl)))))⟩

set_option maxHeartbeats 800000 in
include hp hUc hq hQ hVc hproj hNc hNV hNP hc hU'U hχ in
/-- On a compact parabolic quotient the orbit term is normalized smooth induction of the
normalized Jacquet module `r_{N'} σ`, carried from `M''` to `M'` along `c`. -/
theorem nonempty_orbitPiece_normalizedInduction_jacquet_iso
    [CompactSpace (Induction.LeftQuotient R)] (σ : SmoothRep.{0, u, uV} ℂ M) :
    Nonempty ((smoothParabolicInducingFunctor.{u, uV} dP hU hp ⋙
        Geometric.orbitPiece.{0, u, uV} P Q w ⋙ parabolicCoinvariantsFunctor dQ hV).obj σ ≅
      SmoothRep.toRep.obj ((normalizedInductionFunctor dR hU').obj
        ((SmoothRep.pullbackFunctor c).obj
          ((normalizedJacquetFunctor N' M'' hN' hM''N').obj σ)))) := by
  let σ' := (SmoothRep.pullbackFunctor c).obj
    ((normalizedJacquetFunctor N' M'' hN' hM''N').obj σ)
  obtain ⟨e⟩ := nonempty_orbitPiece_compactInduced_jacquet_iso dP hU hp hUc dQ hV hq hP hQ hVc
    w dR hU' hN' hM''N' hNc hR hproj hNV hNP c hc hU'U hχ σ
  let compare := (Induction.compactSmoothIso.{0, u, uV} (R := ℂ) R).app
    (Rep.of (inducingRepresentation dR hU' σ'))
  exact ⟨e ≪≫ SmoothRep.toRep.mapIso compare⟩

end Main

section Grade

open HaarModulus

variable {A : Type u} [Group A] [TopologicalSpace A] [LocallyCompactSpace A]
  [NonarchimedeanGroup A] [T2Space A] [SigmaCompactSpace A]
  {P M U Q L V : Subgroup A}
  (dP : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set A))
  (hp : Continuous dP.projection) (hUc : Jacquet.Localization.IsLimitOfCompactSubgroups U)
  [CompactSpace (Induction.LeftQuotient P)]
  (dQ : IsSemidirectDecomposition Q L V) (hV : IsClosed (V : Set A))
  (hq : Continuous dQ.projection) (hP : IsClosed (P : Set A)) (hQ : IsClosed (Q : Set A))
  (hVc : Jacquet.Localization.IsLimitOfCompactSubgroups (V.subgroupOf Q))
  {R M' U' : Subgroup L} (dR : IsSemidirectDecomposition R M' U')
  [LocallyCompactSpace L] (hU' : IsClosed (U' : Set L))
  [CompactSpace (Induction.LeftQuotient R)]
  [LocallyCompactSpace M] {M'' N' : Subgroup M} (hN' : IsClosed (N' : Set M))
  (hM''N' : M'' ≤ Subgroup.normalizer (N' : Set M))
  (hNc : Jacquet.Localization.IsLimitOfCompactSubgroups N')

set_option maxHeartbeats 800000 in
include hp hUc hq hQ hVc hNc in
/-- **Grades through a Jacquet module.** The grade of the support filtration of `r_Q ∘ i_P` at
the orbit of `w` is the normalized induction from its target parabolic intersection `R` of the
normalized Jacquet module `r_{N'} σ`, carried by conjugation. -/
theorem nonempty_jacquetSupportFiltration_graded_jacquet_iso {m : ℕ}
    (s : Geometric.OrderedDoubleCosets P Q m) (i : Fin m)
    (hR : ∀ l : L, l ∈ R ↔ (s.representative i)⁻¹ * (l : A) * s.representative i ∈ P)
    (hproj : ∀ q : Q, (s.representative i)⁻¹ * (q : A) * s.representative i ∈ P →
      (s.representative i)⁻¹ * ((dQ.projection q : L) : A) * s.representative i ∈ P)
    (hNV : ∀ n : M, n ∈ N' → s.representative i * (n : A) * (s.representative i)⁻¹ ∈ V)
    (hNP : ∀ p : P, s.representative i * (p : A) * (s.representative i)⁻¹ ∈ V →
      dP.projection p ∈ N')
    (c : M' ≃ₜ* M'')
    (hc : ∀ m : M', (((c m : M) : A)) =
      (s.representative i)⁻¹ * ((m : L) : A) * s.representative i)
    (hU'U : ∀ u : L, u ∈ U' → (s.representative i)⁻¹ * (u : A) * s.representative i ∈ U)
    (hχ : ∀ l : R,
      (closedRestrictCharacter V hV L dQ.levi_le_normalizer (l : L) : ℝ≥0) *
          closedRestrictCharacter U hU M dP.levi_le_normalizer (c (dR.projection l) : M) *
          closedRestrictCharacter N' hN' M'' hM''N' (c (dR.projection l)) =
        (closedNormalizerCharacter (V ⊓ P.map (MulAut.conj (s.representative i)).toMonoidHom)
            (hV.inter (isClosed_conjMap (s.representative i) hP))
            ⟨((l : L) : A), survivor_mem_normalizer dQ (s.representative i) hR (l : L) l.2⟩ :
              ℝ≥0) ^ 2 *
          closedRestrictCharacter U' hU' R dR.le_normalizer l)
    (σ : SmoothRep.{0, u, uV} ℂ M) :
    Nonempty ((((jacquetSupportFiltration.{u, uV} dP hU dQ hV s).graded i).obj σ) ≅
      SmoothRep.toRep.obj ((normalizedInductionFunctor dR hU').obj
        ((SmoothRep.pullbackFunctor c).obj
          ((normalizedJacquetFunctor N' M'' hN' hM''N').obj σ)))) := by
  obtain ⟨e⟩ := nonempty_orbitPiece_normalizedInduction_jacquet_iso dP hU hp hUc dQ hV hq hP
    hQ hVc (s.representative i) dR hU' hN' hM''N' hNc hR hproj hNV hNP c hc hU'U hχ σ
  exact ⟨(jacquetSupportOrbitIso.{u, uV} dP hU hp dQ hV hP hQ hVc s i).app σ ≪≫ e⟩

end Grade

end Langlands.Aubert.General
