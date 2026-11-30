import Langlands.Global.AdelicSiegelCoveringTruncationData
import Langlands.Global.AdelicIntrinsicStandardFamily

/-! # Siegel coverings for the intrinsic standard family of a standard Levi subgroup

Arthur fixes compact factors `ω` and a point `T₀` with `G(𝔸) = P₁(F) S^{P₁}(T₀, ω)` for every
standard parabolic `P₁` (Arthur 1978, p. 941; `IsSiegelCovering`). For a standard parabolic
`P_Q = M_Q U_Q`, this module derives compact factors for the intrinsic standard family of `M_Q`
(the same maximal split torus and generic cocharacter, the minimal parabolic `P₀ ∩ M_Q`, and the
compact subgroup `K_Q`, the inverse image of `K` in `M_Q(𝔸)`) such that:

* their compact subgroup is `K_Q`;
* they satisfy the rational coverings `N₀^Q(𝔸) = N₀^Q(F) Ω_N` and `M₀(𝔸)^1 = M₀(F) Ω_M` of
  Delorme 2023, (7.1), when the ambient factors do;
* the Siegel sets of `M_Q` cover `M_Q(𝔸)` for every standard parabolic of `M_Q` at every `T₁`
  with `α(T₁) ≤ α(T₀)` for the simple roots `α` of `M_Q`.

The factors are the images of the ambient factors under the Levi retraction `P_Q → M_Q`: the
retraction maps `N₀` onto `N₀ ∩ M_Q`, fixes `M₀`, the torus and `M_Q`, maps `P₁(F)` into
`(P₁ ∩ M_Q)(F)` for `P₁ ⊆ P_Q`, and maps `K ∩ P_Q(𝔸)` onto `K_Q` when `K_Q` is maximal compact.
The base point used for `M_Q` in Delorme's induction is `T_{0,M_Q} = T₀ − T_{0,Q}` (Delorme 2023,
p. 23), for which `α(T_{0,M_Q}) = α(T₀)` on the simple roots of `M_Q`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSiegelFactors
  ArthurTruncation ArthurParabolicSpaces AdelicGroupPoints.ParabolicIwasawaMeasure

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (Q : StandardIndex F G fam.i fam.ν)

local notation "M" => fam.M Q
local notation "p" => fam.p Q
local notation "l" => fam.l Q
local notation "u" => fam.iU Q
local notation "j" => fam.l Q ≫ fam.p Q
local notation "low" => fam.intrinsicStandardFamily Q
set_option quotPrecheck false in
local notation "iL" => (fam.intrinsicStandardFamily Q).i
set_option quotPrecheck false in
local notation "νL" => (fam.intrinsicStandardFamily Q).ν
set_option quotPrecheck false in
local notation "hM" => (fam.isCompatible Q).levi.isConnectedReductive
set_option quotPrecheck false in
local notation "ret" => leviRetraction (fam.l Q) (fam.iU Q) (fam.isUnipotentRadical Q).1.isNormal

private local instance intrinsicSiegelLeviAffineHom : IsAffineHom (M).X.hom := (hM).isAffineHom
private local instance intrinsicSiegelParabolicClosed : IsClosedImmersion (p).hom.hom.left :=
  fam.isClosedImmersion_p Q
private local instance intrinsicSiegelMultiplication : IsIso (subgroupMultiplication l u) :=
  Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication
    (⟨⟨fam.T, fam.i, fam.ν, Q.val, fam.f Q⟩, fam.isCompatible Q⟩ :
      ParabolicRootPresentation p l (fam.a Q)) fam.connectedReductive (fam.isUnipotentRadical Q)

omit [NumberField F] in
/-- If a point `g` of `P_Q` maps into a subgroup functor `Φ` of `G` that contains the unipotent
radical `U_Q`, then the Levi coordinate of `g` also maps into `Φ`. -/
theorem leviComponent_comp_mem_of_radical_le {X : Over (Spec (CommRingCat.of F))}
    {Φ : SubgroupFunctor G} (hrad : SubgroupFunctor.range (u ≫ p) ≤ Φ)
    (g : X ⟶ (fam.P Q).X) (hg : g ≫ (p).hom.hom ∈ Φ.carrier X) :
    leviComponent l u g ≫ (j).hom.hom ∈ Φ.carrier X := by
  have h := congrArg (fun z => z ≫ (p).hom.hom) (leviComponent_mul_radicalComponent l u g)
  simp only [MonObj.mul_comp, Category.assoc] at h
  have hr : radicalComponent l u g ≫ (u).hom.hom ≫ (p).hom.hom ∈ Φ.carrier X :=
    hrad X (SubgroupFunctor.mem_range.mpr ⟨radicalComponent l u g, by rw [Grp.comp_hom_hom]⟩)
  rw [← h] at hg
  rw [Grp.comp_hom_hom]
  exact (Subgroup.mul_mem_cancel_right _ hr).mp hg

omit [NumberField F] in
/-- A homomorphism into `P_Q` whose image in `G` lies in a subgroup functor `Φ` containing `U_Q`
is mapped by the Levi retraction into the inverse image of `Φ` in `M_Q`. -/
theorem range_comp_leviRetraction_le {H : GroupScheme (Spec (CommRingCat.of F))}
    (h : H ⟶ fam.P Q) {Φ : SubgroupFunctor G} (hrad : SubgroupFunctor.range (u ≫ p) ≤ Φ)
    (hh : SubgroupFunctor.range (h ≫ p) ≤ Φ) :
    SubgroupFunctor.range (h ≫ ret) ≤ Φ.comap (j) := by
  intro X x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  have hy : y ≫ (h ≫ ret).hom.hom = leviComponent l u (y ≫ h.hom.hom) := by
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_leviRetraction]
  rw [SubgroupFunctor.mem_comap, hy]
  apply fam.leviComponent_comp_mem_of_radical_le Q hrad
  have hmem := hh X (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩)
  rwa [Grp.comp_hom_hom, ← Category.assoc] at hmem

omit [NumberField F] in
/-- `P₁ ⊆ P_Q` for the standard parabolic `P₁` with `Δ₀^{P₁} = S₁ ⊆ Q`. -/
theorem range_standardParabolic_le_parabolic {S₁ : Set (characterLattice fam.T)}
    (hS : S₁ ⊆ Q.val) :
    SubgroupFunctor.range (Standard.parabolicHom fam.i fam.ν S₁) ≤ SubgroupFunctor.range p := by
  rw [(Standard.isRepresentedBy_parabolicHom fam.i fam.ν S₁).2, (fam.isCompatible Q).parabolic_eq]
  exact ((standardParabolicOrder F G fam.connectedReductive fam.T fam.i fam.maximalSplit fam.ν
    fam.generic).1 S₁ Q.val (hS.trans Q.property) Q.property).1.mp hS

omit [NumberField F] in
/-- `N₀ ⊆ P_Q`. -/
theorem range_standardUnipotent_le_parabolic :
    SubgroupFunctor.range (Standard.unipotentHom fam.i fam.ν ∅) ≤ SubgroupFunctor.range p := by
  rw [(Standard.isRepresentedBy_unipotentHom fam.i fam.ν ∅).2, (fam.isCompatible Q).parabolic_eq]
  exact (standardUnipotent_le_standardParabolic fam.i fam.ν ∅).trans
    (((standardParabolicOrder F G fam.connectedReductive fam.T fam.i fam.maximalSplit fam.ν
      fam.generic).1 ∅ Q.val (empty_subset _) Q.property).1.mp (empty_subset _))

omit [NumberField F] in
/-- `U_Q ⊆ N_{P₁}` for the standard parabolic `P₁` with `Δ₀^{P₁} = S₁ ⊆ Q`. -/
theorem range_radical_le_standardUnipotent {S₁ : Set (characterLattice fam.T)}
    (hS : S₁ ⊆ Q.val) :
    SubgroupFunctor.range (u ≫ p) ≤ standardUnipotent fam.i fam.ν S₁ := by
  rw [fam.range_radical_eq_standardUnipotent Q]
  exact ((standardParabolicOrder F G fam.connectedReductive fam.T fam.i fam.maximalSplit fam.ν
    fam.generic).1 S₁ Q.val (hS.trans Q.property) Q.property).2 hS |>.2

variable {K : Subgroup (AdelicGroupPoints F G)}

set_option quotPrecheck false in
local notation "KM" => K.comap (map F M G (j)).toMonoidHom

/-- **Siegel coverings of the intrinsic standard family of a standard Levi subgroup.** Let `K` be
a compact subgroup with `P₀(𝔸) K = G(𝔸)`, and let the compact factors `C` (compact subgroup
`K`) and `T₀` satisfy the rational coverings (7.1) and `G(𝔸) = P₁(F) S^{P₁}(T₀, ω)` for every
standard parabolic `P₁`. If the inverse image `K_Q` of `K` in `M_Q(𝔸)` is a maximal compact
subgroup, then for every proof of `P₀^Q(𝔸) K_Q = M_Q(𝔸)` for the intrinsic standard family of
`M_Q` there are compact factors `C_Q` for that family with compact subgroup `K_Q` and the rational
coverings (7.1), whose Siegel sets cover `M_Q(𝔸)` for every standard parabolic of `M_Q` at every
`T₁` with `α(T₁) ≤ α(T₀)` for `α ∈ Q`. -/
def IntrinsicSiegelCoveringStatement : Prop :=
  ∀ (hK : IsIwasawaCompact (fam.p fam.bot) K)
    (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
      (Standard.leviScheme fam.i fam.ν ∅)) (T₀ : V fam.T),
    C.compactSubgroup = K → IsRationalCovering C →
    IsSiegelCovering fam.connectedReductive fam.maximalSplit
      (fam.isIwasawaCompact_standardBot hK) fam.bijective_restrictToTorus_bot C T₀ →
    IsMaximalCompactSubgroup F M KM →
    ∀ hKL : IsIwasawaCompact ((low).p (low).bot) KM,
    ∃ CL : CompactFactors F M (Standard.unipotentScheme iL νL ∅) (Standard.leviScheme iL νL ∅),
      CL.compactSubgroup = KM ∧ IsRationalCovering CL ∧
      ∀ T₁ : V (low).T, (∀ α ∈ Q.val, eval (low).T α T₁ ≤ eval fam.T α T₀) →
        IsSiegelCovering (low).connectedReductive (low).maximalSplit
          ((low).isIwasawaCompact_standardBot hKL) (low).bijective_restrictToTorus_bot CL T₁

set_option maxHeartbeats 3200000 in
theorem intrinsicSiegelCovering : fam.IntrinsicSiegelCoveringStatement Q (K := K) := by
  intro hK C T₀ hC hrat hsiegel hKM hKL
  have hstd : ∀ J : Set (characterLattice fam.T), J ⊆ Q.val →
      standardParabolic iL νL J = (standardParabolic fam.i fam.ν J).comap (j) ∧
      standardLevi iL νL J = (standardLevi fam.i fam.ν J).comap (j) ∧
      standardUnipotent iL νL J = (standardUnipotent fam.i fam.ν J).comap (j) :=
    (fam.intrinsicStandardRootData Q).2.2.2
  have hroots : simpleRelativeRoots iL νL = Q.val := (fam.intrinsicStandardRootData Q).2.2.1
  have htorus : iL ≫ fam.l Q ≫ fam.p Q = fam.i := fam.torus_comp Q
  have : Mono (Standard.unipotentHom iL νL ∅).hom.hom.left :=
    (Standard.isClosedSubgroup_unipotentHom iL νL ∅).mono
  have : Mono (Standard.unipotentHom fam.i fam.ν ∅).hom.hom.left :=
    (Standard.isClosedSubgroup_unipotentHom fam.i fam.ν ∅).mono
  have : Mono (Standard.leviHom fam.i fam.ν ∅).hom.hom.left :=
    (Standard.isClosedSubgroup_leviHom fam.i fam.ν ∅).mono
  have : Mono (p).hom.hom.left := (fam.isCompatible Q).parabolic.isClosedSubgroup.mono
  have hjc : IsClosedSubgroup (Standard.leviHom iL νL ∅ ≫ (j)) :=
    (Standard.isClosedSubgroup_leviHom iL νL ∅).comp
      ((fam.isCompatible Q).levi.isClosedSubgroup.comp (fam.isCompatible Q).parabolic.isClosedSubgroup)
  have : Mono (Standard.leviHom iL νL ∅ ≫ (j)).hom.hom.left := hjc.mono
  have hrepP : (SubgroupFunctor.range p).IsRepresentedBy p := ⟨Over.mono_of_mono_left _, rfl⟩
  have hrepLj : (SubgroupFunctor.range (Standard.leviHom iL νL ∅ ≫ (j))).IsRepresentedBy
      (Standard.leviHom iL νL ∅ ≫ (j)) := ⟨Over.mono_of_mono_left _, rfl⟩
  -- the unipotent factor: `N₀ → P_Q → M_Q` lands in `N₀ ∩ M_Q`
  let incN := SubgroupFunctor.rangeFactor _ _ (fam.range_standardUnipotent_le_parabolic Q)
  have hincN : incN ≫ p = Standard.unipotentHom fam.i fam.ν ∅ :=
    SubgroupFunctor.rangeFactor_comp _ _ _
  have hNL : SubgroupFunctor.range (incN ≫ ret) ≤
      SubgroupFunctor.range (Standard.unipotentHom iL νL ∅) := by
    rw [(Standard.isRepresentedBy_unipotentHom iL νL ∅).2, (hstd ∅ (empty_subset _)).2.2]
    refine fam.range_comp_leviRetraction_le Q incN
      (fam.range_radical_le_standardUnipotent Q (empty_subset _)) ?_
    rw [hincN]
    exact (Standard.isRepresentedBy_unipotentHom fam.i fam.ν ∅).2.le
  let πN := SubgroupFunctor.rangeFactor _ _ hNL
  have hπN : πN ≫ Standard.unipotentHom iL νL ∅ = incN ≫ ret :=
    SubgroupFunctor.rangeFactor_comp _ _ _
  have hLN : SubgroupFunctor.range (Standard.unipotentHom iL νL ∅ ≫ (j)) ≤
      SubgroupFunctor.range (Standard.unipotentHom fam.i fam.ν ∅) := by
    intro X x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have hy : y ≫ (Standard.unipotentHom iL νL ∅).hom.hom ∈
        (standardUnipotent iL νL ∅).carrier X := by
      rw [← (Standard.isRepresentedBy_unipotentHom iL νL ∅).2]
      exact SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
    rw [(hstd ∅ (empty_subset _)).2.2, SubgroupFunctor.mem_comap] at hy
    rw [(Standard.isRepresentedBy_unipotentHom fam.i fam.ν ∅).2]
    simpa only [Grp.comp_hom_hom, Category.assoc] using hy
  let sN := SubgroupFunctor.rangeFactor _ _ hLN
  have hsN : sN ≫ Standard.unipotentHom fam.i fam.ν ∅ = Standard.unipotentHom iL νL ∅ ≫ (j) :=
    SubgroupFunctor.rangeFactor_comp _ _ _
  have hsi : sN ≫ incN = Standard.unipotentHom iL νL ∅ ≫ l :=
    hrepP.hom_ext (by rw [Category.assoc, hincN, hsN, Category.assoc])
  have hsec : sN ≫ πN = 𝟙 _ :=
    (Standard.isRepresentedBy_unipotentHom iL νL ∅).hom_ext (by
      rw [Category.assoc, hπN, ← Category.assoc, hsi, Category.assoc,
        levi_comp_leviRetraction, Category.comp_id, Category.id_comp])
  -- the Levi factor: `M₀` is the minimal Levi of both families
  have hML : SubgroupFunctor.range (Standard.leviHom fam.i fam.ν ∅) ≤
      SubgroupFunctor.range (Standard.leviHom iL νL ∅ ≫ (j)) := by
    intro X x hx
    have hxL : x ∈ (standardLevi fam.i fam.ν ∅).carrier X := by
      rwa [(Standard.isRepresentedBy_leviHom fam.i fam.ν ∅).2] at hx
    have hxQ : x ∈ (SubgroupFunctor.range (j)).carrier X := by
      rw [(fam.isCompatible Q).levi_eq]
      exact (((standardParabolicOrder F G fam.connectedReductive fam.T fam.i fam.maximalSplit
        fam.ν fam.generic).1 ∅ Q.val (empty_subset _) Q.property).2 (empty_subset _)).1 X hxL
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hxQ
    have hy : y ∈ (standardLevi iL νL ∅).carrier X := by
      rw [(hstd ∅ (empty_subset _)).2.1, SubgroupFunctor.mem_comap]
      exact hxL
    rw [← (Standard.isRepresentedBy_leviHom iL νL ∅).2] at hy
    obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hy
    exact SubgroupFunctor.mem_range.mpr ⟨z, by simp only [Grp.comp_hom_hom, Category.assoc]⟩
  let e := SubgroupFunctor.rangeFactor _ _ hML
  have he : e ≫ Standard.leviHom iL νL ∅ ≫ (j) = Standard.leviHom fam.i fam.ν ∅ :=
    SubgroupFunctor.rangeFactor_comp _ _ _
  have hLM : SubgroupFunctor.range (Standard.leviHom iL νL ∅ ≫ (j)) ≤
      SubgroupFunctor.range (Standard.leviHom fam.i fam.ν ∅) := by
    intro X x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have hy : y ≫ (Standard.leviHom iL νL ∅).hom.hom ∈ (standardLevi iL νL ∅).carrier X := by
      rw [← (Standard.isRepresentedBy_leviHom iL νL ∅).2]
      exact SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
    rw [(hstd ∅ (empty_subset _)).2.1, SubgroupFunctor.mem_comap] at hy
    rw [(Standard.isRepresentedBy_leviHom fam.i fam.ν ∅).2]
    simpa only [Grp.comp_hom_hom, Category.assoc] using hy
  let e' := SubgroupFunctor.rangeFactor _ _ hLM
  have he' : e' ≫ Standard.leviHom fam.i fam.ν ∅ = Standard.leviHom iL νL ∅ ≫ (j) :=
    SubgroupFunctor.rangeFactor_comp _ _ _
  have hsecM : e' ≫ e = 𝟙 _ :=
    hrepLj.hom_ext (by rw [Category.assoc, he, he', Category.id_comp])
  -- the compact factors of the Levi
  let CL : CompactFactors F M (Standard.unipotentScheme iL νL ∅) (Standard.leviScheme iL νL ∅) :=
    { omegaN := map F _ _ πN '' C.omegaN
      omegaM := mapNormOne F _ _ e '' C.omegaM
      compact_omegaN := C.compact_omegaN.image (map F _ _ πN).continuous
      compact_omegaM := C.compact_omegaM.image (mapNormOne F _ _ e).continuous
      compactSubgroup := KM
      compact_compactSubgroup := hKM.1 }
  refine ⟨CL, rfl, ⟨?_, ?_⟩, ?_⟩
  · intro n'
    obtain ⟨r, hr, ω, hω, hn⟩ := hrat.1 (map F _ _ sN n')
    obtain ⟨r₀, rfl⟩ := hr
    refine ⟨map F _ _ πN (rational F _ r₀), ⟨_, (map_rational πN r₀).symm⟩,
      map F _ _ πN ω, ⟨ω, hω, rfl⟩, ?_⟩
    have h1 : map F _ _ πN (map F _ _ sN n') = n' := by
      rw [← map_comp_apply_of_hom, hsec]
      rfl
    rw [← h1, hn, map_mul]
  · intro m'
    obtain ⟨r, ω, hω, hm⟩ := hrat.2 (mapNormOne F _ _ e' m')
    refine ⟨(Standard.leviScheme fam.i fam.ν ∅).affinePointsTarget e (CommAlgCat.of F F) r,
      mapNormOne F _ _ e ω, ⟨ω, hω, rfl⟩, ?_⟩
    have h1 : map F _ _ e (map F _ _ e' (m' : AdelicGroupPoints F _)) = m' := by
      rw [← map_comp_apply_of_hom, hsecM]
      rfl
    rw [mapNormOne_val, ← map_rational, ← map_mul, ← hm, mapNormOne_val, h1]
  · intro T₁ hT₁ S₁ hS₁
    have hS₁Q : (S₁ : Set (characterLattice (low).T)) ⊆ Q.val := by
      intro α hα
      have hmem := Finset.mem_powerset.mp hS₁ hα
      rw [mem_simpleFinset, hroots] at hmem
      exact hmem
    have hS₁G : S₁ ∈ (simpleFinset fam.ν fam.connectedReductive fam.maximalSplit).powerset := by
      refine Finset.mem_powerset.mpr fun α hα => ?_
      rw [mem_simpleFinset]
      exact Q.property (hS₁Q hα)
    refine Set.eq_univ_of_univ_subset fun x _ => ?_
    have hx := Set.eq_univ_iff_forall.mp (hsiegel S₁ hS₁G) (map F M G (j) x)
    obtain ⟨γ₀, hγ₀, y, hy, hxy⟩ := Set.mem_mul.mp hx
    obtain ⟨n, hn, m, hm, a, ha, k, hk, hprod⟩ :=
      (mem_siegelSet_iff fam.maximalSplit (fam.isIwasawaCompact_standardBot hK)
        fam.bijective_restrictToTorus_bot C S₁ T₀ y).mp hy
    obtain ⟨r, hr⟩ := (ArthurTruncation.mem_parabolicRationalImage_iff _ γ₀).mp hγ₀
    -- lifts to `P_Q(𝔸)`
    let incS := SubgroupFunctor.rangeFactor _ _ (fam.range_standardParabolic_le_parabolic Q hS₁Q)
    have hincS : incS ≫ p = Standard.parabolicHom fam.i fam.ν (S₁ : Set (characterLattice (low).T)) :=
      SubgroupFunctor.rangeFactor_comp _ _ _
    have hSL : SubgroupFunctor.range (incS ≫ ret) ≤
        SubgroupFunctor.range (Standard.parabolicHom iL νL (S₁ : Set (characterLattice (low).T))) := by
      rw [(Standard.isRepresentedBy_parabolicHom iL νL _).2, (hstd _ hS₁Q).1]
      refine fam.range_comp_leviRetraction_le Q incS
        ((fam.range_radical_le_standardUnipotent Q hS₁Q).trans
          (standardUnipotent_le_standardParabolic fam.i fam.ν _)) ?_
      rw [hincS]
      exact (Standard.isRepresentedBy_parabolicHom fam.i fam.ν _).2.le
    let pr := map F (fam.P Q) M ret
    let gR := map F _ (fam.P Q) incS (rational F _ r)
    let nP := map F _ (fam.P Q) incN n
    let mL := map F _ M (e ≫ Standard.leviHom iL νL ∅) (m : AdelicGroupPoints F _)
    let aL := positiveTorusMap F iL a
    let mP := map F M (fam.P Q) l mL
    let aP := map F M (fam.P Q) l aL
    let kP := (gR * nP * mP * aP)⁻¹ * map F M (fam.P Q) l x
    have hgR : map F _ G p gR = γ₀ := by
      rw [← hr]
      change map F _ G p (map F _ (fam.P Q) incS (rational F _ r)) = _
      rw [← map_comp_apply_of_hom, hincS]
      rfl
    have hnP : map F _ G p nP = map F _ G (Standard.unipotentHom fam.i fam.ν ∅) n := by
      rw [← map_comp_apply_of_hom, hincN]
    have hmP : map F _ G p mP =
        map F _ G (Standard.leviHom fam.i fam.ν ∅) (m : AdelicGroupPoints F _) := by
      change map F _ G p (map F M (fam.P Q) l
        (map F _ M (e ≫ Standard.leviHom iL νL ∅) (m : AdelicGroupPoints F _))) = _
      rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, Category.assoc, he]
    have haP : map F _ G p aP = positiveTorusMap F fam.i a := by
      change map F _ G p (map F M (fam.P Q) l (positiveTorusMap F iL a)) = _
      rw [positiveTorusMap_apply, positiveTorusMap_apply, ← map_comp_apply_of_hom,
        ← map_comp_apply_of_hom, htorus]
      rfl
    have hkP : map F _ G p kP = k := by
      change map F _ G p ((gR * nP * mP * aP)⁻¹ * map F M (fam.P Q) l x) = k
      rw [map_mul, map_inv, map_mul, map_mul, map_mul, hgR, hnP, hmP, haP,
        ← map_comp_apply_of_hom, ← hxy, ← hprod]
      group
    have hkK : pr kP ∈ KM := by
      rw [← map_parabolicCompact_retraction p u l (fam.isUnipotentRadical Q) hK.isCompact hKM]
      refine ⟨kP, ?_, rfl⟩
      change map F _ G p kP ∈ K
      rw [hkP]
      exact hC ▸ hk
    have hlx : gR * nP * mP * aP * kP = map F M (fam.P Q) l x := by
      change gR * nP * mP * aP * ((gR * nP * mP * aP)⁻¹ * map F M (fam.P Q) l x) = _
      rw [mul_inv_cancel_left]
    have hretl : ∀ z : AdelicGroupPoints F M, pr (map F M (fam.P Q) l z) = z := by
      intro z
      change map F (fam.P Q) M ret (map F M (fam.P Q) l z) = z
      rw [← map_comp_apply_of_hom, levi_comp_leviRetraction]
      rfl
    have hx' : pr gR * pr nP * pr mP * pr aP * pr kP = x := by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hlx, hretl]
    have hgL : pr gR ∈ parabolicRationalImage
        (Standard.parabolicHom iL νL (S₁ : Set (characterLattice (low).T))) := by
      rw [ArthurTruncation.mem_parabolicRationalImage_iff]
      refine rationalImage_le_of_range_le _ _ hSL ⟨r, ?_⟩
      change map F _ M (incS ≫ ret) (rational F _ r) =
        map F (fam.P Q) M ret (map F _ (fam.P Q) incS (rational F _ r))
      rw [map_comp_apply_of_hom]
    have hnL : pr nP = map F _ M (Standard.unipotentHom iL νL ∅) (map F _ _ πN n) := by
      change map F (fam.P Q) M ret (map F _ (fam.P Q) incN n) = _
      rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, hπN]
    have hmL : pr mP = map F _ M (Standard.leviHom iL νL ∅)
        (mapNormOne F _ _ e m : AdelicGroupPoints F _) := by
      change pr (map F M (fam.P Q) l mL) = _
      rw [hretl, mapNormOne_val]
      change map F _ M (e ≫ Standard.leviHom iL νL ∅) (m : AdelicGroupPoints F _) = _
      rw [map_comp_apply_of_hom]
    have haL : pr aP = positiveTorusMap F iL a := hretl aL
    have hcham : ∀ β ∈ S₁, 0 < eval (low).T β
        (height (low).maximalSplit ((low).isIwasawaCompact_standardBot hKL)
          (low).bijective_restrictToTorus_bot (positiveTorusMap F iL a) - T₁) := by
      intro β hβ
      have h0 := ha β hβ
      rw [map_sub, eval_height_positiveTorusMap] at h0 ⊢
      exact lt_of_lt_of_le h0 (sub_le_sub_left (hT₁ β (hS₁Q hβ)) _)
    refine Set.mem_mul.mpr ⟨pr gR, hgL, pr nP * pr mP * pr aP * pr kP, ?_, ?_⟩
    · refine (mem_siegelSet_iff (low).maximalSplit ((low).isIwasawaCompact_standardBot hKL)
        (low).bijective_restrictToTorus_bot CL S₁ T₁ _).mpr
        ⟨map F _ _ πN n, ⟨n, hn, rfl⟩, mapNormOne F _ _ e m, ⟨m, hm, rfl⟩, a, hcham,
          pr kP, hkK, ?_⟩
      rw [hnL, hmL, haL]
    · rw [← hx']
      simp only [mul_assoc]

end Langlands.Global.StandardParabolicFamily
