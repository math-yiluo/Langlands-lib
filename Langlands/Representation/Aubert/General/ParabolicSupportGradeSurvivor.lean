import Langlands.Representation.Aubert.General.RationalGeometricOrbitSource
import Langlands.Representation.Induction.CoefficientSplitStagesCovered
import Langlands.Representation.Induction.SplitStagesAmbientHaar
import Langlands.Representation.Induction.CharacterTwistProof
import Langlands.Representation.Induction.CoefficientNormalSplitComparison
import Langlands.Representation.Geometric.CompactSmoothComparison
import Langlands.Representation.Aubert.General.GeometricCoefficientAction

/-!
# Surviving grades of the parabolic support filtration

Let `P = M ⋉ U` and `Q = L ⋉ V` be semidirect decompositions in a nonarchimedean,
locally compact Hausdorff group `G`, with `P`, `Q`, `U`, and `V` closed and `L` locally
compact. Assume the Levi projections `pr_M` and `pr_L` are continuous and every compact
subset of either radical lies in a compact subgroup of that radical.

For the orbit through `P w⁻¹`, set `R = L ∩ w P w⁻¹` and `X = V ∩ w P w⁻¹`. Assume
`R = M' ⋉ U'` with `U'` closed in `L`, and `pr_L` preserves `Q ∩ w P w⁻¹`.
Inverse conjugation by `w` sends `X` and `U'` into `U` and gives a topological group
isomorphism `c : M' ≅ M`. The Haar scaling characters satisfy
`δ_V(l) δ_U(c(pr_{M'}(l))) = δ_X(l)^2 δ_{U'}(l)` for all `l ∈ R`.

The normalized `V`-coinvariants of the orbit piece for `δ_U^{1/2} σ` identify with
compact induction from `R` to `L` of `δ_{U'}^{1/2} (σ ∘ c ∘ pr_{M'})`.
If `R \ L` is compact, this is the normalized smooth induction `i_R^L (σ ∘ c)`.
When `G` is also σ-compact and `P \ G` is compact, the support orbit comparison for an
ordered double-coset cover identifies the corresponding grade of `r_Q ∘ i_P` with
that smooth induction.
-/

noncomputable section

open CategoryTheory
open scoped NNReal

namespace Langlands.Aubert.General

universe u uV

section Coinvariants

variable {G : Type*} [Group G] {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Coinvariants along a normal subgroup that acts trivially are the original
representation: the quotient map is an isomorphism. -/
def toCoinvariantsEquivOfTrivial (ρ : Representation ℂ G W) (S : Subgroup G) [S.Normal]
    (h : ∀ x ∈ S, ρ x = 1) : (ρ.toCoinvariants S).Equiv ρ := by
  have hbot : Representation.Coinvariants.ker (ρ.comp S.subtype) = ⊥ := by
    apply le_bot_iff.mp
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x, v⟩, rfl⟩
    change ρ (x : G) v - v ∈ (⊥ : Submodule ℂ W)
    rw [h x x.2, Module.End.one_apply, sub_self]
    exact Submodule.zero_mem _
  let e : Representation.Coinvariants (ρ.comp S.subtype) ≃ₗ[ℂ] W :=
    Submodule.quotEquivOfEqBot _ hbot
  refine Representation.Equiv.mk e (fun g => ?_)
  apply LinearMap.ext
  intro z
  induction z using Representation.Coinvariants.induction_on with
  | h v => rfl

@[simp]
theorem toCoinvariantsEquivOfTrivial_mk (ρ : Representation ℂ G W) (S : Subgroup G) [S.Normal]
    (h : ∀ x ∈ S, ρ x = 1) (v : W) :
    toCoinvariantsEquivOfTrivial ρ S h (Representation.Coinvariants.mk _ v) = v :=
  rfl

/-- Twisting the coinvariants along a trivially acting normal subgroup by two characters and
restricting along a homomorphism: when a representation `τ` is given by the same scalars
times the restricted action, the quotient map identifies the two representations. -/
def twistCoinvariantsEquivOfTrivial {S : Type*} [Group S] (ρ : Representation ℂ G W)
    (N : Subgroup G) [N.Normal] (hN : ∀ x ∈ N, ρ x = 1) (a : S →* G) (χ₁ χ₂ : S →* ℂˣ)
    (τ : Representation ℂ S W)
    (hτ : ∀ (g : S) (v : W), τ g v = (((χ₁ g : ℂˣ) : ℂ) * ((χ₂ g : ℂˣ) : ℂ)) • ρ (a g) v) :
    (twist χ₁ (twist χ₂ ((ρ.toCoinvariants N).comp a))).Equiv τ := by
  refine Representation.Equiv.mk (toCoinvariantsEquivOfTrivial ρ N hN).toLinearEquiv
    (fun g => ?_)
  apply LinearMap.ext
  intro z
  induction z using Representation.Coinvariants.induction_on with
  | h v =>
    change (toCoinvariantsEquivOfTrivial ρ N hN) (((χ₁ g : ℂˣ) : ℂ) • ((χ₂ g : ℂˣ) : ℂ) •
        Representation.Coinvariants.mk _ (ρ (a g) v)) =
      τ g ((toCoinvariantsEquivOfTrivial ρ N hN) (Representation.Coinvariants.mk _ v))
    rw [map_smul, map_smul, toCoinvariantsEquivOfTrivial_mk, toCoinvariantsEquivOfTrivial_mk,
      hτ, mul_smul]

end Coinvariants

section Compact

/-- A positive character with open kernel is trivial on a subgroup that is a limit of compact
subgroups. -/
theorem positiveCharacter_eq_one_of_isLimitOfCompactSubgroups {K : Type*} [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K] {N : Subgroup K}
    (hN : Jacquet.Localization.IsLimitOfCompactSubgroups N) (χ : N →* ℝ≥0ˣ)
    (hχ : IsOpen (χ.ker : Set N)) (u : N) : χ u = 1 := by
  obtain ⟨C, hC, huC⟩ := hN {u} isCompact_singleton
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let ψ := χ.comp C.subtype
  have hopen : IsOpen (ψ.ker : Set C) := hχ.preimage continuous_subtype_val
  have : Finite (C ⧸ ψ.ker) := Subgroup.quotient_finite_of_isOpen _ hopen
  let k : C := ⟨u, huC rfl⟩
  have hk : k ^ Nat.card (C ⧸ ψ.ker) ∈ ψ.ker := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact pow_card_eq_one'
  have hpow : ((ψ k : ℝ≥0)) ^ Nat.card (C ⧸ ψ.ker) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, MonoidHom.mem_ker.mp hk, Units.val_one]
  exact Units.ext ((pow_eq_one_iff_of_nonneg (by positivity) Nat.card_pos.ne').mp hpow)

end Compact

section Survivor

variable {A : Type u} [Group A]
  {P M U Q L V : Subgroup A}
  (dQ : IsSemidirectDecomposition Q L V)

/-- The stage subgroup `{q ∈ Q : pr_L q ∈ R}` of a subgroup `R` of the Levi `L`. -/
def survivorStage (R : Subgroup L) : Subgroup Q := R.comap dQ.projection

theorem ker_le_survivorStage (R : Subgroup L) :
    dQ.projection.ker ≤ survivorStage dQ R := fun q hq => by
  change dQ.projection q ∈ R
  rw [MonoidHom.mem_ker.mp hq]
  exact R.one_mem

theorem survivorStage_comap (R : Subgroup L) :
    (survivorStage dQ R).comap (Subgroup.inclusion dQ.levi_le) = R := by
  ext l
  change dQ.projection ⟨l, dQ.levi_le l.2⟩ ∈ R ↔ l ∈ R
  rw [dQ.projection_levi]

variable (w : A) {R : Subgroup L} (hR : ∀ l : L, l ∈ R ↔ w⁻¹ * (l : A) * w ∈ P)

include hR in
theorem survivor_section_mem
    (l : (survivorStage dQ R).comap (Subgroup.inclusion dQ.levi_le)) :
    Subgroup.inclusion dQ.levi_le (l : L) ∈
      (Q ⊓ P.map (MulAut.conj w).toMonoidHom).subgroupOf Q := by
  have hl : (l : L) ∈ R := by
    have h := l.2
    change dQ.projection ⟨(l : L), dQ.levi_le (l : L).2⟩ ∈ R at h
    rwa [dQ.projection_levi] at h
  refine ⟨dQ.levi_le (l : L).2, ?_⟩
  change ((l : L) : A) ∈ P.map (MulAut.conj w).toMonoidHom
  rw [Subgroup.mem_map_equiv]
  simpa only [MulAut.conj_symm_apply] using (hR l).mp hl

include hR in
theorem geometricTarget_le_survivorStage
    (hproj : ∀ q : Q, w⁻¹ * (q : A) * w ∈ P → w⁻¹ * ((dQ.projection q : L) : A) * w ∈ P) :
    (Q ⊓ P.map (MulAut.conj w).toMonoidHom).subgroupOf Q ≤ survivorStage dQ R := by
  intro q hq
  have hq' : (q : A) ∈ P.map (MulAut.conj w).toMonoidHom := hq.2
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply] at hq'
  exact (hR _).mpr (hproj q hq')

include hR in
theorem mem_conjMap_of_mem (l : L) (hl : l ∈ R) :
    (l : A) ∈ P.map (MulAut.conj w).toMonoidHom := by
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  exact (hR l).mp hl

include dQ hR in
/-- Elements of `R` normalize the correction subgroup `V ∩ w P w⁻¹`. -/
theorem survivor_mem_normalizer (l : L) (hl : l ∈ R) :
    (l : A) ∈ Subgroup.normalizer
      ((V ⊓ P.map (MulAut.conj w).toMonoidHom : Subgroup A) : Set A) :=
  Induction.splitStagesAmbient_normalizes dQ (P.map (MulAut.conj w).toMonoidHom)
    ⟨l.2, mem_conjMap_of_mem w hR l hl⟩

variable [TopologicalSpace A] [IsTopologicalGroup A]

include hR in
theorem isClosed_survivorLevi (hP : IsClosed (P : Set A)) : IsClosed (R : Set L) := by
  have h : (R : Set L) = (fun l : L => w⁻¹ * (l : A) * w) ⁻¹' (P : Set A) :=
    Set.ext fun l => hR l
  rw [h]
  exact hP.preimage (by fun_prop)

theorem isClosed_conjMap (hP : IsClosed (P : Set A)) :
    IsClosed ((P.map (MulAut.conj w).toMonoidHom : Subgroup A) : Set A) := by
  have h : ((P.map (MulAut.conj w).toMonoidHom : Subgroup A) : Set A) =
      (fun x : A => w⁻¹ * x * w) ⁻¹' (P : Set A) := by
    ext x
    change x ∈ P.map (MulAut.conj w).toMonoidHom ↔ _
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    exact Iff.rfl
  rw [h]
  exact hP.preimage (by fun_prop)

theorem isClosed_geometricTarget (hP : IsClosed (P : Set A)) (hQ : IsClosed (Q : Set A)) :
    IsClosed (((Q ⊓ P.map (MulAut.conj w).toMonoidHom).subgroupOf Q : Subgroup Q) : Set Q) :=
  (hQ.inter (isClosed_conjMap w hP)).preimage continuous_subtype_val

end Survivor

section Cover

variable {A : Type u} [Group A] [TopologicalSpace A] [LocallyCompactSpace A]
  [NonarchimedeanGroup A]
  {Q L V : Subgroup A} (dQ : IsSemidirectDecomposition Q L V)

/-- If the radical is a limit of compact subgroups, the kernel of the Levi projection is
covered by its compact open subgroups. -/
theorem projectionKer_compactOpenCover (hQ : IsClosed (Q : Set A))
    (hV : IsClosed (V : Set A))
    (hVc : Jacquet.Localization.IsLimitOfCompactSubgroups (V.subgroupOf Q))
    (x : dQ.projection.ker) :
    ∃ K : OpenSubgroup dQ.projection.ker, IsCompact (K : Set dQ.projection.ker) ∧ x ∈ K := by
  have : LocallyCompactSpace Q := hQ.locallyCompactSpace
  have hN : IsClosed (dQ.projection.ker : Set Q) :=
    CorrectedFiltration.isClosed_projection_ker dQ hV
  have : LocallyCompactSpace dQ.projection.ker := hN.locallyCompactSpace
  have hlim : Jacquet.Localization.IsLimitOfCompactSubgroups dQ.projection.ker := by
    rw [IsSemidirectDecomposition.ker_projection_eq]
    exact hVc
  obtain ⟨K₀, hK₀, -⟩ := Langlands.compactOpenSubgroupBasis dQ.projection.ker Set.univ
    Filter.univ_mem
  obtain ⟨K, hK, hsub⟩ := hlim ((K₀ : Set dQ.projection.ker) ∪ {x})
    (hK₀.union isCompact_singleton)
  have hopen : IsOpen (K : Set dQ.projection.ker) :=
    Subgroup.isOpen_mono (H₁ := K₀.toSubgroup) (fun y hy => hsub (Or.inl hy)) K₀.isOpen
  exact ⟨⟨K, hopen⟩, hK, hsub (Or.inr rfl)⟩

end Cover

section Scalar

/-- The scalar identity behind the surviving coefficient: if
`δ_V · δ_U = δ_X² · δ_{U'}` for positive reals, then
`δ_V^{-1/2} · (δ_V / δ_X) · δ_U^{1/2} = δ_{U'}^{1/2}`. -/
theorem survivor_scalar_identity (mV mU mX mU' : ℝ≥0ˣ)
    (h : (mV : ℝ≥0) * mU = (mX : ℝ≥0) ^ 2 * mU') :
    (((NNReal.sqrt (mV : ℝ≥0) : ℝ) : ℂ))⁻¹ * ((((mV / mX : ℝ≥0ˣ) : ℝ≥0) : ℝ) : ℂ) *
        ((NNReal.sqrt (mU : ℝ≥0) : ℝ) : ℂ) =
      ((NNReal.sqrt (mU' : ℝ≥0) : ℝ) : ℂ) := by
  have hX : (mX : ℝ≥0) ≠ 0 := mX.ne_zero
  have key : (NNReal.sqrt (mV : ℝ≥0))⁻¹ * ((mV : ℝ≥0) / mX) * NNReal.sqrt (mU : ℝ≥0) =
      NNReal.sqrt (mU' : ℝ≥0) := by
    have h' : (mU' : ℝ≥0) = (mV : ℝ≥0) * mU / (mX : ℝ≥0) ^ 2 := by
      rw [h, mul_div_cancel_left₀ _ (pow_ne_zero 2 hX)]
    rw [h', NNReal.sqrt_div, NNReal.sqrt_mul, NNReal.sqrt_sq]
    have ha : NNReal.sqrt (mV : ℝ≥0) ≠ 0 := by
      rw [Ne, NNReal.sqrt_eq_zero]
      exact mV.ne_zero
    set a := NNReal.sqrt (mV : ℝ≥0) with ha_def
    have hv : (mV : ℝ≥0) = a * a := (NNReal.mul_self_sqrt _).symm
    rw [hv]
    field_simp
  rw [← key]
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
  (hR : ∀ l : L, l ∈ R ↔ w⁻¹ * (l : A) * w ∈ P)

/-- The inducing covariance of the orbit piece on the target intersection
`Q ∩ w P w⁻¹`: `x ↦ δ_U^{1/2} σ` at the Levi projection of `w⁻¹ x w`. -/
abbrev survivorInducingCoefficient (σ : SmoothRep.{0, u, uV} ℂ M) :
    Representation ℂ ((Q ⊓ P.map (MulAut.conj w).toMonoidHom).subgroupOf Q) σ :=
  (twist (HaarModulus.closedHalfCharacter U hU M dP.levi_le_normalizer) σ.representation).comp
    (geometricCoefficientProjection Q P M U dP w)

omit [IsTopologicalGroup A] [LocallyCompactSpace A] in
include dQ in
/-- On `R`, the coefficient projection `x ↦ pr_M(w⁻¹ x w)` is `c ∘ pr_{M'}`. -/
theorem survivor_coefficientProjection (c : M' ≃ₜ* M)
    (hc : ∀ m : M', ((c m : M) : A) = w⁻¹ * ((m : L) : A) * w)
    (hU'U : ∀ u : L, u ∈ U' → w⁻¹ * (u : A) * w ∈ U) (l : L) (hl : l ∈ R)
    (hH : Subgroup.inclusion dQ.levi_le l ∈ (Q ⊓ P.map (MulAut.conj w).toMonoidHom).subgroupOf Q) :
    geometricCoefficientProjection Q P M U dP w ⟨Subgroup.inclusion dQ.levi_le l, hH⟩ =
      c (dR.projection ⟨l, hl⟩) := by
  rw [geometricCoefficientProjection_apply, dP.projection_eq_iff, hc]
  have h1 := dR.projection_inv_mul_mem ⟨l, hl⟩
  have h2 := hU'U _ h1
  convert h2 using 1
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inclusion]
  group

/-- The coefficient of the inducing covariance is trivial on the kernel of the Levi
projection when `w⁻¹ (V ∩ w P w⁻¹) w ⊆ U`. -/
theorem survivorInducingCoefficient_trivial
    (hrad : ∀ x ∈ V, w⁻¹ * x * w ∈ P → w⁻¹ * x * w ∈ U) (σ : SmoothRep.{0, u, uV} ℂ M) :
    ∀ x ∈ dQ.projection.ker.comap
        ((Q ⊓ P.map (MulAut.conj w).toMonoidHom).subgroupOf Q).subtype,
      survivorInducingCoefficient dP hU w σ x = 1 := by
  intro x hx
  have hxV : ((x : Q) : A) ∈ V := (dQ.projection_eq_one_iff _).mp hx
  have hfx : geometricCoefficientProjection Q P M U dP w x = 1 := by
    have e := geometricCoefficientProjection_apply Q P M U dP w x
    rw [e, dP.projection_eq_one_iff]
    exact hrad _ hxV ((mem_geometricTargetIntersection Q P w _).mp x.2).2
  change (twist (HaarModulus.closedHalfCharacter U hU M dP.levi_le_normalizer)
    σ.representation) (geometricCoefficientProjection Q P M U dP w x) = 1
  rw [hfx, map_one]

end Coefficient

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
  (hR : ∀ l : L, l ∈ R ↔ w⁻¹ * (l : A) * w ∈ P)
  (hproj : ∀ q : Q, w⁻¹ * (q : A) * w ∈ P → w⁻¹ * ((dQ.projection q : L) : A) * w ∈ P)
  (hrad : ∀ x ∈ V, w⁻¹ * x * w ∈ P → w⁻¹ * x * w ∈ U)
  (c : M' ≃ₜ* M) (hc : ∀ m : M', ((c m : M) : A) = w⁻¹ * ((m : L) : A) * w)
  (hU'U : ∀ u : L, u ∈ U' → w⁻¹ * (u : A) * w ∈ U)
  (hχ : ∀ l : R,
    (closedRestrictCharacter V hV L dQ.levi_le_normalizer (l : L) : ℝ≥0) *
        closedRestrictCharacter U hU M dP.levi_le_normalizer (c (dR.projection l)) =
      (closedNormalizerCharacter (V ⊓ P.map (MulAut.conj w).toMonoidHom)
          (hV.inter (isClosed_conjMap w hP))
          ⟨((l : L) : A), survivor_mem_normalizer dQ w hR (l : L) l.2⟩ : ℝ≥0) ^ 2 *
        closedRestrictCharacter U' hU' R dR.le_normalizer l)

set_option maxHeartbeats 1600000 in
include hp hUc hq hQ hVc hproj hrad hc hU'U hχ in
/-- **Surviving orbits, compact form.** Under the survivor hypotheses, the normalized
`V`-coinvariants of the orbit piece of the inducing covariance `δ_U^{1/2} σ` at `w` are the
compact induction from `R` of `δ_{U'}^{1/2} (σ ∘ c ∘ pr_{M'})`. -/
theorem nonempty_orbitPiece_compactInduced_iso (σ : SmoothRep.{0, u, uV} ℂ M) :
    Nonempty ((smoothParabolicInducingFunctor.{u, uV} dP hU hp ⋙
        Geometric.orbitPiece.{0, u, uV} P Q w ⋙ parabolicCoinvariantsFunctor dQ hV).obj σ ≅
      Rep.of (Induction.compactInduced R (twist (closedHalfCharacter U' hU' R dR.le_normalizer)
        (σ.representation.comp (c.toMonoidHom.comp dR.projection))))) := by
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
  let τ := twist (closedHalfCharacter U' hU' R dR.le_normalizer)
    (σ.representation.comp (c.toMonoidHom.comp dR.projection))
  have hτ (g : Stg.comap s) (v : σ) :
      (τ.comp (Subgroup.inclusion hSR)) g v =
        ((χ₁ g : ℂ) * (χ₂ g : ℂ)) • survivorInducingCoefficient dP hU w σ (a g) v := by
    let l : R := ⟨g, hSR g.2⟩
    let m := c (dR.projection l)
    let mV := closedRestrictCharacter V hV L dQ.levi_le_normalizer (g : L)
    let mX := closedNormalizerCharacter (V ⊓ F) (hV.inter (isClosed_conjMap w hP))
      ⟨((g : L) : A), survivor_mem_normalizer dQ w hR (g : L) l.2⟩
    let mU := closedRestrictCharacter U hU M dP.levi_le_normalizer m
    let mU' := closedRestrictCharacter U' hU' R dR.le_normalizer l
    have hf := survivor_coefficientProjection dP dQ w dR c hc hU'U (g : L) l.2 (hsH g)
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
        (closedHalfCharacter U hU M dP.levi_le_normalizer x : ℂ) • σ.representation x v) hf
    have hscal : (χ₁ g : ℂ) * (χ₂ g : ℂ) * ((NNReal.sqrt (mU : ℝ≥0) : ℝ) : ℂ) =
        ((NNReal.sqrt (mU' : ℝ≥0) : ℝ) : ℂ) :=
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) h₁ h₂) rfl).trans
        (survivor_scalar_identity mV mU mX mU' (hχ l))
    calc
      (τ.comp (Subgroup.inclusion hSR)) g v =
          ((NNReal.sqrt (mU' : ℝ≥0) : ℝ) : ℂ) • σ.representation m v := rfl
      _ = ((χ₁ g : ℂ) * (χ₂ g : ℂ) * ((NNReal.sqrt (mU : ℝ≥0) : ℝ) : ℂ)) •
          σ.representation m v := congrArg (· • σ.representation m v) hscal.symm
      _ = ((χ₁ g : ℂ) * (χ₂ g : ℂ)) •
          (((NNReal.sqrt (mU : ℝ≥0) : ℝ) : ℂ) • σ.representation m v) := mul_smul _ _ _
      _ = _ := congrArg (((χ₁ g : ℂ) * (χ₂ g : ℂ)) • ·) hcoeff.symm
  exact ⟨e2 ≪≫ Rep.mkIso ((twistEquiv _ E1).trans
    ((Induction.compactInductionTwistEquiv (Stg.comap s) (parabolicInverseHalfCharacter dQ hV)
      _).trans ((Induction.Coefficient.compactInducedEquiv (Stg.comap s)
        (twistCoinvariantsEquivOfTrivial (survivorInducingCoefficient dP hU w σ)
          (dQ.projection.ker.comap H.subtype)
          (survivorInducingCoefficient_trivial dP hU dQ w hrad σ)
          a χ₁ χ₂ (τ.comp (Subgroup.inclusion hSR)) hτ)).trans
        (compactInducedSubgroupEqEquiv (survivorStage_comap dQ R) _ _
          (fun _ _ _ => rfl)))))⟩

set_option maxHeartbeats 800000 in
include hp hUc hq hQ hVc hproj hrad hc hU'U hχ in
/-- On a compact parabolic quotient the surviving orbit term is normalized smooth induction,
with the inducing representation carried from `M` to `M'` along `c`. -/
theorem nonempty_orbitPiece_normalizedInduction_iso [CompactSpace (Induction.LeftQuotient R)]
    (σ : SmoothRep.{0, u, uV} ℂ M) :
    Nonempty ((smoothParabolicInducingFunctor.{u, uV} dP hU hp ⋙
        Geometric.orbitPiece.{0, u, uV} P Q w ⋙ parabolicCoinvariantsFunctor dQ hV).obj σ ≅
      SmoothRep.toRep.obj ((normalizedInductionFunctor dR hU').obj
        ((SmoothRep.pullbackFunctor c).obj σ))) := by
  let σ' := (SmoothRep.pullbackFunctor c).obj σ
  obtain ⟨e⟩ := nonempty_orbitPiece_compactInduced_iso dP hU hp hUc dQ hV hq hP hQ hVc w
    dR hU' hR hproj hrad c hc hU'U hχ σ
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

set_option maxHeartbeats 800000 in
include hp hUc hq hQ hVc in
/-- **Surviving grades.** The grade at a surviving orbit is the normalized induction from its
target parabolic intersection, with the inducing representation carried by conjugation. -/
theorem nonempty_jacquetSupportFiltration_graded_normalizedInduction_iso {m : ℕ}
    (s : Geometric.OrderedDoubleCosets P Q m) (i : Fin m)
    (hR : ∀ l : L, l ∈ R ↔ (s.representative i)⁻¹ * (l : A) * s.representative i ∈ P)
    (hproj : ∀ q : Q, (s.representative i)⁻¹ * (q : A) * s.representative i ∈ P →
      (s.representative i)⁻¹ * ((dQ.projection q : L) : A) * s.representative i ∈ P)
    (hrad : ∀ x ∈ V, (s.representative i)⁻¹ * x * s.representative i ∈ P →
      (s.representative i)⁻¹ * x * s.representative i ∈ U)
    (c : M' ≃ₜ* M)
    (hc : ∀ m : M', ((c m : M) : A) = (s.representative i)⁻¹ * ((m : L) : A) * s.representative i)
    (hU'U : ∀ u : L, u ∈ U' → (s.representative i)⁻¹ * (u : A) * s.representative i ∈ U)
    (hχ : ∀ l : R,
      (closedRestrictCharacter V hV L dQ.levi_le_normalizer (l : L) : ℝ≥0) *
          closedRestrictCharacter U hU M dP.levi_le_normalizer (c (dR.projection l)) =
        (closedNormalizerCharacter (V ⊓ P.map (MulAut.conj (s.representative i)).toMonoidHom)
            (hV.inter (isClosed_conjMap (s.representative i) hP))
            ⟨((l : L) : A), survivor_mem_normalizer dQ (s.representative i) hR (l : L) l.2⟩ :
              ℝ≥0) ^ 2 *
          closedRestrictCharacter U' hU' R dR.le_normalizer l)
    (σ : SmoothRep.{0, u, uV} ℂ M) :
    Nonempty ((((jacquetSupportFiltration.{u, uV} dP hU dQ hV s).graded i).obj σ) ≅
      SmoothRep.toRep.obj ((normalizedInductionFunctor dR hU').obj
        ((SmoothRep.pullbackFunctor c).obj σ))) := by
  obtain ⟨e⟩ := nonempty_orbitPiece_normalizedInduction_iso dP hU hp hUc dQ hV hq hP hQ hVc
    (s.representative i) dR hU' hR hproj hrad c hc hU'U hχ σ
  exact ⟨(jacquetSupportOrbitIso.{u, uV} dP hU hp dQ hV hP hQ hVc s i).app σ ≪≫ e⟩

end Grade

end Langlands.Aubert.General
