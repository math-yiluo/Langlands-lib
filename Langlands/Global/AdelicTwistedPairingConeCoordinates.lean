import Langlands.Global.AdelicTwistedPairingShellIntegral
import Langlands.Analysis.TranslatedConeIntegral
import Langlands.Analysis.Meromorphic.AffineDenominators

/-! # The cone of the `Q`-term of Lapid's twisted integral

For standard parabolic subgroups `Q ⊆ P` (`Δ_0^Q = J ⊆ P = Δ_0^P`), the support of
`H ↦ τ_Q^P(H − T) τ̂_P(H − T)` on `𝔞_Q^G` is a translate of one open simplicial cone in the
coordinates `x ↦ ∑_{α ∈ Δ_0 ∖ J} x_α (α^∨)_Q` of the module
`Langlands.Global.AdelicRelativeTruncationGammaTermConeFit`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal Classical

set_option autoImplicit false

namespace Langlands.GroupScheme.ArthurRelative

open RealTorusSpace RelativeRootSystem Langlands.Analysis.ConeIntegral

variable {k : Type} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice T}
  (D : RelativeRootReflectionData i)

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν

/-- The coordinates `x ↦ ∑_α x_α (α^∨)_P` of `𝔞_P^Q` are injective. -/
theorem splitCoordinateVector_injective (hν : IsGenericCocharacter i ν) {J K : Finset Roots}
    (hJK : J ⊆ K) (hK : (K : Set Roots) ⊆ Δ) :
    Function.Injective (splitCoordinateVector hG hi ν D J K hK) := by
  intro x y hxy
  funext α
  rw [← weight_splitCoordinateVector hG hi D hν hJK hK x α,
    ← weight_splitCoordinateVector hG hi D hν hJK hK y α, hxy]

/-- **The vector of the weight coordinates.** For `Δ_0^P = J ⊆ K = Δ_0^Q` and `X ∈ 𝔞_0`, the
vector of `𝔞_P^Q` with coordinates `(ϖ^Q_α(X))_α` is `X_P − X_Q`. -/
theorem splitCoordinateVector_weightCoordinates (hν : IsGenericCocharacter i ν)
    {J K : Finset Roots} (hJK : J ⊆ K) (hK : (K : Set Roots) ⊆ Δ) (X : V T) :
    splitCoordinateVector hG hi ν D J K hK (weightCoordinates hG hi ν D J K X) =
      levelProjection hG hi ν D (J : Set Roots) X - levelProjection hG hi ν D (K : Set Roots) X := by
  have hcp := splitCoordinateVector_conePoint hG hi D hν hJK hK ∅ X
  have hpt : conePoint (mixed_bijective hG hi D hν hJK hK) ∅
      (fun α => weight hG hi ν D (K : Set Roots) α.1 X) = weightCoordinates hG hi ν D J K X := by
    apply (mixed_bijective hG hi D hν hJK hK ∅).1
    rw [mixed_conePoint]
    funext α
    simp only [mixed_apply, vertexCoord_apply, Finset.notMem_empty, ↓reduceIte, coneWeightForm,
      LinearMap.coe_proj, Function.eval, weightCoordinates_apply]
  rw [hpt] at hcp
  rw [hcp, Finset.image_empty, Finset.union_empty, map_sub]
  congr 1
  exact levelProjection_eq_self hG hi D hν ((Finset.coe_subset.mpr hJK).trans hK)
    ((mem_rootAnnihilator _ _).mpr fun β hβ => (mem_rootAnnihilator _ _).mp
      (levelProjection_mem_rootAnnihilator hG hi D hν hK X) β (Finset.coe_subset.mpr hJK hβ))

/-- The vector of a coordinate vector `e_α` is the projected coroot `(α^∨)_P`. -/
theorem splitCoordinateVector_bvec (J K : Finset Roots) (hK : (K : Set Roots) ⊆ Δ)
    (α : (K \ J : Finset Roots)) :
    splitCoordinateVector hG hi ν D J K hK (bvec α) =
      levelProjection hG hi ν D (J : Set Roots)
        (D.realCoroot ⟨α.1, simpleRelativeRoots_subset_relativeRoots i ν
          (hK (Finset.mem_sdiff.mp α.2).1)⟩) := by
  rw [splitCoordinateVector_apply, Finset.sum_eq_single α]
  · simp [bvec]
  · intro β _ hβ
    simp [bvec, hβ.symm]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The coordinates of `K ∖ J` belonging to roots of `P`. -/
def coneRootSet (J K P : Finset Roots) : Finset (K \ J : Finset Roots) :=
  Finset.univ.filter fun α => α.1 ∈ P

omit [IsAffineHom G.X.hom] [Mono i.hom.hom.left] in
theorem mem_coneRootSet {J K P : Finset Roots} (α : (K \ J : Finset Roots)) :
    α ∈ coneRootSet J K P ↔ α.1 ∈ P := by
  simp [coneRootSet]

/-- **The cut-off of the `Q`-term is the indicator of a translated cone.** For
`Δ_0^Q = J ⊆ P = Δ_0^{P} ⊆ K = Δ_0` and `X ∈ 𝔞_0`, in the coordinates `x` of `𝔞_Q^G`:
`τ_Q^P(v(x) − X) τ̂_P(v(x) − X)` is `1` if `x − t` lies in the cone
`{y | α(v(y)) > 0 for α ∈ P ∖ J, y_α > 0 for α ∈ K ∖ P}` and `0` otherwise, where
`t = (ϖ_α(X))_α`. -/
theorem tau_mul_tauHat_splitCoordinateVector (hν : IsGenericCocharacter i ν)
    {J P K : Finset Roots} (hJP : J ⊆ P) (hPK : P ⊆ K) (hK : (K : Set Roots) ⊆ Δ)
    {Ks : Set Roots} (hKs : (K : Set Roots) = Ks) (X : V T) (x : (K \ J : Finset Roots) → ℝ) :
    (tau hG hi ν D (J : Set Roots) (P : Set Roots)
        (splitCoordinateVector hG hi ν D J K hK x - X) : ℂ) *
      (tauHat hG hi ν D (P : Set Roots) Ks (splitCoordinateVector hG hi ν D J K hK x - X) : ℂ) =
    {h | h - weightCoordinates hG hi ν D J K X ∈
      region (coneRootForm hG hi ν D J K hK) (coneWeightForm J K) (coneRootSet J K P) 0}.indicator
        (fun _ => (1 : ℂ)) x := by
  subst hKs
  have hJK : J ⊆ K := hJP.trans hPK
  have hPΔ : (P : Set Roots) ⊆ Δ := (Finset.coe_subset.mpr hPK).trans hK
  have hJΔ : (J : Set Roots) ⊆ Δ := (Finset.coe_subset.mpr hJK).trans hK
  set t := weightCoordinates hG hi ν D J K X with ht
  set H := splitCoordinateVector hG hi ν D J K hK x - X with hH
  -- the projection of `H` to `𝔞_Q`
  have hproj : levelProjection hG hi ν D (J : Set Roots) H =
      splitCoordinateVector hG hi ν D J K hK (x - t) -
        levelProjection hG hi ν D (K : Set Roots) X := by
    rw [hH, map_sub, levelProjection_eq_self hG hi D hν hJΔ
      (splitCoordinateVector_mem_rootAnnihilator hG hi D hν hJK hK x), map_sub, ht,
      splitCoordinateVector_weightCoordinates hG hi D hν hJK hK X]
    abel
  have hA : ∀ α : (K \ J : Finset Roots), α.1 ∈ P →
      eval T α.1 (levelProjection hG hi ν D (J : Set Roots) H) =
        coneRootForm hG hi ν D J K hK α (x - t) := by
    intro α hα
    rw [hproj, map_sub, (mem_rootAnnihilator _ _).mp
      (levelProjection_mem_rootAnnihilator hG hi D hν hK X) α.1 (hPK hα), sub_zero]
    rfl
  have hB : ∀ α : (K \ J : Finset Roots),
      weight hG hi ν D (K : Set Roots) α.1 H = (x - t) α := by
    intro α
    rw [hH, map_sub, weight_splitCoordinateVector hG hi D hν hJK hK x α, Pi.sub_apply, ht,
      weightCoordinates_apply]
  have hiff : ((∀ β ∈ (P : Set Roots) \ (J : Set Roots),
        0 < eval T β (levelProjection hG hi ν D (J : Set Roots) H)) ∧
      ∀ β ∈ (K : Set Roots) \ (P : Set Roots), 0 < weight hG hi ν D (K : Set Roots) β H) ↔
      x ∈ {h | h - t ∈ region (coneRootForm hG hi ν D J K hK) (coneWeightForm J K)
        (coneRootSet J K P) 0} := by
    change _ ↔ ∀ α, vertexCoord (coneRootSet J K P) 0 α <
      mixed (coneRootForm hG hi ν D J K hK) (coneWeightForm J K) (coneRootSet J K P) (x - t) α
    simp only [map_zero, Pi.zero_apply, mixed_apply, mem_coneRootSet]
    constructor
    · rintro ⟨h1, h2⟩ α
      by_cases hα : α.1 ∈ P
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hα), ← hA α hα]
        exact h1 α.1 ⟨hα, (Finset.mem_sdiff.mp α.2).2⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hα)]
        change 0 < (x - t) α
        rw [← hB α]
        exact h2 α.1 ⟨(Finset.mem_sdiff.mp α.2).1, hα⟩
    · intro h
      refine ⟨fun β hβ => ?_, fun β hβ => ?_⟩
      · have hβ1 : β ∈ P := hβ.1
        have hβ2 : β ∉ J := hβ.2
        have := h ⟨β, Finset.mem_sdiff.mpr ⟨hPK hβ1, hβ2⟩⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hβ1),
          ← hA ⟨β, Finset.mem_sdiff.mpr ⟨hPK hβ1, hβ2⟩⟩ hβ1] at this
        exact this
      · have hβ1 : β ∈ K := hβ.1
        have hβ2 : β ∉ P := hβ.2
        have hβJ : β ∉ J := fun hJ => hβ2 (hJP hJ)
        have := h ⟨β, Finset.mem_sdiff.mpr ⟨hβ1, hβJ⟩⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hβ2)] at this
        change 0 < (x - t) ⟨β, _⟩ at this
        rw [← hB ⟨β, Finset.mem_sdiff.mpr ⟨hβ1, hβJ⟩⟩] at this
        exact this
  rw [tau_eq hG hi D (J : Set Roots) hPΔ, tauHat_eq hG hi D (P : Set Roots) hK,
    Set.indicator_apply]
  by_cases h1 : ∀ β ∈ (P : Set Roots) \ (J : Set Roots),
      0 < eval T β (levelProjection hG hi ν D (J : Set Roots) H)
  · by_cases h2 : ∀ β ∈ (K : Set Roots) \ (P : Set Roots),
        0 < weight hG hi ν D (K : Set Roots) β H
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
        ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp ⟨h1, h2⟩))]
      simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_right_of_eq_false _ _ (eq_false fun h => h2 (hiff.mpr h).2)]
      simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
      ite_eq_right_of_eq_false _ _ (eq_false fun h => h1 (hiff.mpr h).1)]
    simp

/-- **The exponents are negative on the generating rays of the cones.** Let `λ` be a real-linear
form on the coordinates of `𝔞_P^Q` with `Re λ(e_α) < 0` for every coordinate vector `e_α`. Then
`Re λ(coneEquiv S e_i) > 0` for every cone `S` and every `i`: the generating ray
`−coneEquiv S e_i` has nonnegative coordinates and a positive `i`-th coordinate, so `Re λ` is
negative on it. -/
theorem re_apply_coneEquiv_pos (hν : IsGenericCocharacter i ν) {J K : Finset Roots}
    (hJK : J ⊆ K) (hK : (K : Set Roots) ⊆ Δ) (S : Finset (K \ J : Finset Roots))
    (lam : ((K \ J : Finset Roots) → ℝ) →ₗ[ℝ] ℂ) (hlam : ∀ α, (lam (bvec α)).re < 0)
    (i₀ : (K \ J : Finset Roots)) :
    0 < (lam (coneEquiv (mixed_bijective hG hi D hν hJK hK) S (bvec i₀))).re := by
  set u := coneEquiv (mixed_bijective hG hi D hν hJK hK) S (bvec i₀) with hu
  have hm : mixed (coneRootForm hG hi ν D J K hK) (coneWeightForm J K) S (-u) = bvec i₀ := by
    rw [map_neg, hu, mixed_coneEquiv, neg_neg]
  have hd := cone_direction_nonneg hG hi D hν hJK hK S i₀ (-u) hm
  have hsum : lam (-u) = ∑ α, (-u) α • lam (bvec α) := linear_apply_eq_sum lam (-u)
  have hre : (lam (-u)).re = ∑ α, (-u) α * (lam (bvec α)).re := by
    rw [hsum, Complex.re_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Complex.real_smul, Complex.re_ofReal_mul]
  have hneg : (lam (-u)).re < 0 := by
    rw [hre]
    refine Finset.sum_neg' (fun α _ => mul_nonpos_of_nonneg_of_nonpos (hd α).1 (hlam α).le)
      ⟨i₀, Finset.mem_univ _, mul_neg_of_pos_of_neg ((hd i₀).2 rfl) (hlam i₀)⟩
  rw [map_neg, Complex.neg_re] at hneg
  linarith

end Langlands.GroupScheme.ArthurRelative

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions ArthurParabolicSpaces PositiveRealTorus
  Langlands.Analysis.ConeIntegral AdelicGroupPoints.ParabolicIwasawaMeasure

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "Q[" S "]" => (𝓕).finsetIndex S
set_option quotPrecheck false in
local notation "Δf" => simpleFinset ν hG hi

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The finset of simple roots is contained in the set of simple roots. -/
theorem coe_simpleFinset_subset : ((Δf : Finset Roots) : Set Roots) ⊆ Δ :=
  fun _ h => (mem_simpleFinset hG hi).mp h

section ConeCoordinates

variable (SQ : Finset (characterLattice T)) (hSQ : SQ ⊆ simpleFinset ν hG hi)

set_option quotPrecheck false in
local notation "Bsplit" => relativePositiveSubgroup ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ]) ((𝓕).a Q[SQ])
set_option quotPrecheck false in
local notation "eB" => (𝓕).relativeSplitCoordinatesEquiv Q[SQ]

/-- The identification of `Δ_0 ∖ Δ_0^Q` with the relative simple roots of `Q`. -/
def coneIndexEquiv : (Δf \ SQ : Finset Roots) ≃ (𝓕).relativeSimpleRoots Q[SQ] :=
  Equiv.subtypeEquivRight fun α => by
    refine Iff.trans ?_ ((𝓕).mem_relativeSimpleRoots_iff Q[SQ] α).symm
    rw [Finset.mem_sdiff, mem_simpleFinset hG hi]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => h2 (show α ∈ (SQ : Set Roots) ∩ Δ from h).1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => h2 (show α ∈ (SQ : Set Roots) ∩ Δ from ⟨h, h1⟩)⟩

/-- The identification of the cone coordinates `ℝ^{Δ_0 ∖ Δ_0^Q}` with the coroot coordinates of the
relative positive split component of `Q`. -/
def coneIndexLinearEquiv :
    ((Δf \ SQ : Finset Roots) → ℝ) ≃ₗ[ℝ] ((𝓕).relativeSimpleRoots Q[SQ] → ℝ) :=
  LinearEquiv.piCongrLeft ℝ (fun _ => ℝ) (coneIndexEquiv hG hi hν SQ)

include hSQ in
/-- **The split coordinates are the cone coordinates.** The vector `∑_α y_α (α^∨)_Q` of the coroot
coordinates of the relative positive split component of `Q` is `splitCoordinateVector` at the
same coordinates indexed by `Δ_0 ∖ Δ_0^Q`. -/
theorem relativeSplitVector_coneIndex (x : (Δf \ SQ : Finset Roots) → ℝ) :
    (𝓕).relativeSplitVector Q[SQ] (coneIndexLinearEquiv hG hi hν SQ x) =
      ArthurRelative.splitCoordinateVector hG hi ν D SQ Δf (coe_simpleFinset_subset hG hi) x := by
  have hpc : ∀ α : (Δf \ SQ : Finset Roots),
      ((𝓕).projectedSimpleCoroot Q[SQ] (coneIndexEquiv hG hi hν SQ α)).val =
        ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
          (D.realCoroot ⟨α.1, simpleRelativeRoots_subset_relativeRoots i ν
            (coe_simpleFinset_subset hG hi (Finset.mem_sdiff.mp α.2).1)⟩) := by
    intro α
    rw [levelProjection_eq_family hG hi hν D hSQ,
      ArthurRelative.realCoroot_eq_of_reflectionData hG hi D (𝓕).coroots]
    rfl
  rw [StandardParabolicFamily.relativeSplitVector_apply,
    ArthurRelative.splitCoordinateVector_apply]
  symm
  refine Fintype.sum_equiv (coneIndexEquiv hG hi hν SQ) _ _ fun α => ?_
  have hx : coneIndexLinearEquiv hG hi hν SQ x (coneIndexEquiv hG hi hν SQ α) = x α :=
    Equiv.piCongrLeft_apply_apply (fun _ => ℝ) (coneIndexEquiv hG hi hν SQ) x α
  rw [hx]
  exact congrArg (fun z : V T => x α • z) (hpc α).symm

include hK hρ in
omit [Mono i.hom.hom.left] in
/-- The logarithm of the split point of `b` in `P_Q(𝔸)` is `splitLog` of its coordinates. -/
theorem characterLog_relativeParabolicSplitPoint (b : Bsplit) :
    characterLog F ((𝓕).P Q[SQ]) ((𝓕).relativeParabolicSplitPoint Q[SQ] b) =
      splitLog hG hi hν SQ (eB b) := by
  have hK𝓕 := isIwasawaCompact_familyBot hG hi hν hK
  have h1 : map F ((𝓕).P Q[SQ]) G ((𝓕).p Q[SQ]) ((𝓕).relativeParabolicSplitPoint Q[SQ] b) =
      (𝓕).relativeSplitPoint Q[SQ] b := by
    rw [StandardParabolicFamily.relativeParabolicSplitPoint, ← map_comp_apply_of_hom]
    rfl
  rw [characterLog_eq_toCharacterDual_height hG hi hν hK hρ Q[SQ], h1]
  exact congrArg (toCharacterDual F i ν (Q[SQ]).1)
    ((𝓕).minimalHeight_relativeSplitPoint Q[SQ] hK𝓕 b)

include hK hρ in
omit [Mono i.hom.hom.left] in
/-- **The modular density in coroot coordinates** is `e^{⟨−2ρ_Q, log b(x)⟩}`. -/
theorem relativeSplitCoordinateDensity_toReal_eq_cexp
    (x : (𝓕).relativeSimpleRoots Q[SQ] → ℝ) :
    ((((𝓕).relativeSplitCoordinateDensity Q[SQ] x).toReal : ℝ) : ℂ) =
      Complex.exp (complexParameterPairing F ((𝓕).P Q[SQ])
        (-((2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ]))) (splitLog hG hi hν SQ x)) := by
  set b := (eB).symm x with hb
  have h1 := (𝓕).relativePositiveDensity_toReal Q[SQ] b
  have h2 := characterLog_relativeParabolicSplitPoint hG hi hν hK hρ SQ b
  rw [hb, Homeomorph.apply_symm_apply] at h2
  rw [show (𝓕).relativeSplitCoordinateDensity Q[SQ] x =
    relativePositiveDensity ((𝓕).p Q[SQ]) ((𝓕).l Q[SQ]) ((𝓕).a Q[SQ]) b from rfl, h1]
  unfold StandardParabolicFamily.halfModulus parameterPower
  rw [h2, ← Complex.exp_nat_mul, ← Complex.exp_neg]
  congr 1
  rw [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]
  push_cast
  ring

include hSQ in
/-- **The cut-off of the `Q`-term in cone coordinates** is the indicator of the translate by
`t(T) = (ϖ_α(T))_α` of the cone `{y | α(v(y)) > 0 for α ∈ Δ_0^P ∖ Δ_0^Q, y_α > 0 for α ∉ Δ_0^P}`. -/
theorem splitCutoff_coneIndex {SP : Finset Roots} (hQP : SQ ⊆ SP) (hSP : SP ⊆ Δf) (Tp : V T)
    (x : (Δf \ SQ : Finset Roots) → ℝ) :
    splitCutoff hG hi hν D SQ SP Tp (coneIndexLinearEquiv hG hi hν SQ x) =
      {h | h - ArthurRelative.weightCoordinates hG hi ν D SQ Δf Tp ∈
        region (ArthurRelative.coneRootForm hG hi ν D SQ Δf (coe_simpleFinset_subset hG hi))
          (ArthurRelative.coneWeightForm SQ Δf)
          (ArthurRelative.coneRootSet SQ Δf SP) 0}.indicator (fun _ => (1 : ℂ)) x := by
  unfold splitCutoff
  rw [relativeSplitVector_coneIndex hG hi hν D SQ hSQ x]
  exact ArthurRelative.tau_mul_tauHat_splitCoordinateVector hG hi D hν hQP hSP
    (coe_simpleFinset_subset hG hi) (coe_simpleFinset hG hi) Tp x

end ConeCoordinates

end Langlands.Global.ArthurTruncation
