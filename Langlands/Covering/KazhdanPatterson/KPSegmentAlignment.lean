import Langlands.Covering.KazhdanPatterson.KPReducibilityExponentTwist
import Langlands.Covering.KazhdanPatterson.KPSegmentIntervalSupport
import Langlands.Covering.KazhdanPatterson.KPSegmentPresentation
import Langlands.Covering.KazhdanPatterson.KPSegmentWeakBase
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCentralCharacters
import Langlands.Covering.KazhdanPatterson.KPTensorExistence

/-! # Aligning genuine cuspidal segments on a common line -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

section Uniqueness

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ r : ℕ, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- Every irreducible genuine representation of positive rank has at most one positive
reducibility exponent in the sense of Kaplan, Lapid and Zou, Proposition 6.10(2). -/
def KPReducibilityExponentUnique : Prop :=
  ∀ {r : ℕ} (hr : 0 < r)
    {V : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c)) (D r).topology ε}
    {s t : ℝ},
    (letI := (D r).topology; V.obj.IsIrreducible) →
    IsKPReducibilityExponent hn hA K H c D ε hr V s →
    IsKPReducibilityExponent hn hA K H c D ε hr V t → s = t

end Uniqueness

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r : ℕ, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "Cover" r => CentralTwoCocycle.pointwiseMul (K r) (determinantTwist H c)

set_option maxHeartbeats 1000000 in
/-- A comparison on two equal blocks and the torus formulas force uniqueness of
the reducibility exponent of an irreducible base. -/
theorem reducibilityExponent_eq_of_leviComparison {r : ℕ} (hr : 0 < r)
    {V : KPGenuineSmoothRep.{u, u} (Cover r) (D r).topology ε} {s t : ℝ}
    (hV : letI := (D r).topology; V.obj.IsIrreducible)
    (hs : IsKPReducibilityExponent hn hA K H c D ε hr V s)
    (ht : IsKPReducibilityExponent hn hA K H c D ε hr V t)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ w, w ^ n = a)
    (hdiag : ∀ q (x y : Fin q → Fˣ), (Cover q) (diagonalUnits x, diagonalUnits y) =
      torusPairing H c x y) :
    let B := Shahidi.twoBlocks r r hr hr
    NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      (Cover (r + r)) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F) → s = t := by
  intro B m
  let := (D r).topology
  let W := (kpRealPowerTwist (inl (Cover r)) (projection (Cover r)) (D r).continuous_projection
      (projection_inl (Cover r)) ε s).obj V
  let Rep := fun i => KPGenuineSmoothRep.{u, u} (Cover i) (D i).topology ε
  let factors := twoBlocksFamily (T := Rep) hr hr V W
  have hW : W.obj.IsIrreducible :=
    (SmoothRep.isIrreducible_twist_iff (kpRealPowerCharacter (projection (Cover r)) s)
      (isOpen_ker_kpRealPowerCharacter (projection (Cover r)) (D r).continuous_projection s)
      V.obj).mpr hV
  have hirr (i : Fin 2) : letI := (D (B.size i)).topology; (factors i).obj.IsIrreducible := by
    fin_cases i
    · exact hV
    · exact hW
  obtain ⟨ω, hω⟩ := exists_compatible_coveredLeviBlockPowerTensor B n (Cover (r + r)) hn
    (D (r + r)) ε (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two
    factors hirr (by omega) hskew hrad (hdiag (r + r)) (fun i => hdiag (B.size i))
  obtain ⟨τ, hτ⟩ := exists_isGenuineMetaplecticTensorProduct B n (Cover (r + r)) hn
    (D (r + r)) ε (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two
    factors hirr ω hω
  exact hs.eq_of_tensor_at_first ht m ω τ hτ


/-- The positive reducibility exponent is unique once each covered Levi of two equal blocks
has a comparison with the block cocycle and the cocycles have the torus formulas. -/
theorem kpReducibilityExponentUnique_of_leviComparison
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ w, w ^ n = a)
    (hdiag : ∀ q (x y : Fin q → Fˣ), (Cover q) (diagonalUnits x, diagonalUnits y) =
      torusPairing H c x y)
    (hm : ∀ (r : ℕ) (hr : 0 < r), Nonempty (NormalizedTwoCocycle.MapData
      (blockLeviCocycle (Shahidi.twoBlocks r r hr hr)
        (fun i => K ((Shahidi.twoBlocks r r hr hr).size i)) H c)
      (Cover (r + r)) (MonoidHom.id (rootsOfUnity n F))
      ((Shahidi.twoBlocks r r hr hr).leviEmbedding F))) :
    KPReducibilityExponentUnique hn hA K H c D ε := by
  intro r hr V s t hV hs ht
  obtain ⟨m⟩ := hm r hr
  exact reducibilityExponent_eq_of_leviComparison hr hV hs ht hskew hrad hdiag m

namespace KPCuspidalSegment

set_option maxHeartbeats 600000 in
/-- Advancing by `j` positions is twisting the member by `ν` to the power `j` times the step. -/
def memberAddTwistIso (Δ : (KPCuspidalSegment.{u, u} hn hA K H c D ε)) (i j : ℕ) :
    let r := Δ.val.rank
    letI := (D r).topology
    (kpRealPowerTwist (inl (Cover r)) (projection (Cover r)) (D r).continuous_projection
      (projection_inl (Cover r)) ε (Δ.val.exponent * j)).obj (Δ.val.member i) ≅ Δ.val.member (i + j) := by
  let r := Δ.val.rank
  let := (D r).topology
  let s := Δ.val.exponent
  let a := Δ.val.start
  change (kpRealPowerTwist (inl (Cover r)) (projection (Cover r)) (D r).continuous_projection
      (projection_inl (Cover r)) ε (s * j)).obj ((kpRealPowerTwist (inl (Cover r)) (projection (Cover r)) (D r).continuous_projection
      (projection_inl (Cover r)) ε (s * ((a : ℝ) + i))).obj Δ.val.base) ≅
    (kpRealPowerTwist (inl (Cover r)) (projection (Cover r)) (D r).continuous_projection
      (projection_inl (Cover r)) ε (s * ((a : ℝ) + ((i + j : ℕ) : ℝ)))).obj Δ.val.base
  have h : s * (j : ℝ) + s * ((a : ℝ) + i) = s * ((a : ℝ) + ((i + j : ℕ) : ℝ)) := by
    push_cast
    ring
  simpa only [h] using kpRealPowerTwistAddIso (inl (Cover r)) (projection (Cover r))
    (D r).continuous_projection (projection_inl (Cover r)) ε
    (s * j) (s * ((a : ℝ) + i)) Δ.val.base

private theorem transport_trans {P : ℕ → Sort*} {i j k : ℕ}
    (h₁ : i = j) (h₂ : j = k) (v : P i) :
    Eq.ndrec (motive := P) (Eq.ndrec (motive := P) v h₁) h₂ =
      Eq.ndrec (motive := P) v (h₁.trans h₂) := by
  subst j
  subst k
  rfl

set_option maxHeartbeats 1500000 in
/-- Weakly equivalent segments give the same predicates for constituents at the
degree-transported central character when the positive step is unique. -/
theorem IsWeaklyEquivalent.constituents
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    {Δ Γ : (KPCuspidalSegment.{u, u} hn hA K H c D ε)} (h : IsWeaklyEquivalent Δ Γ) :
    let Rep := fun i => KPGenuineSmoothRep.{u, u} (Cover i) (D i).topology ε
    let Center := fun i => Subgroup.center (Cover i).Extension →* ℂˣ
    ∀ (ω : Center Δ.val.degree) (X : Rep Δ.val.degree),
      (IsKPSegmentSocle hn hA K H c D ε Δ.val ω X →
        IsKPSegmentSocle hn hA K H c D ε Γ.val
          (Eq.ndrec (motive := Center) ω h.degree_eq) (Eq.ndrec (motive := Rep) X h.degree_eq)) ∧
      (IsKPSegmentHead hn hA K H c D ε Δ.val ω X →
        IsKPSegmentHead hn hA K H c D ε Γ.val
          (Eq.ndrec (motive := Center) ω h.degree_eq) (Eq.ndrec (motive := Rep) X h.degree_eq)) := by
  intro Rep Center ω X
  obtain ⟨A, B, hr, hAΔ, hBΓ, ha, hl, hweak⟩ := h
  have hs : A.val.exponent = B.val.exponent := by
    obtain ⟨⟨r, hr₀, ρ, s, a, k, hk⟩, hA⟩ := A
    obtain ⟨⟨r', hr₀', π, t, b, l, hl⟩, hB⟩ := B
    change r = r' at hr
    subst r'
    exact hUnique hr₀' hB.1.1 (hA.2.of_weakEquivalence hweak) hB.2
  have hrΔ := KPSegment.rank_eq_of_support_subset hAΔ.symm.le
  have hrΓ := KPSegment.rank_eq_of_support_subset hBΓ.le
  have hlΔ : Δ.val.length = A.val.length := by
    simpa only [support_ncard] using congrArg Set.ncard hAΔ.symm
  have hlΓ : B.val.length = Γ.val.length := by
    simpa only [support_ncard] using congrArg Set.ncard hBΓ
  let d₁ : Δ.val.degree = A.val.degree := congrArg₂ Nat.mul hlΔ hrΔ
  let d₂ : A.val.degree = B.val.degree := congrArg₂ Nat.mul hl hr
  let ωA := Eq.ndrec (motive := Center) ω d₁
  let XA := Eq.ndrec (motive := Rep) X d₁
  let ωB := Eq.ndrec (motive := Center) ωA d₂
  let XB := Eq.ndrec (motive := Rep) XA d₂
  have h₁ := Δ.constituents_of_support_eq A hrΔ hlΔ hAΔ.symm ω X
  have h₂ := A.constituents_of_weakBase B hr hl ha hs hweak ωA XA
  have h₃ := B.constituents_of_support_eq Γ hrΓ hlΓ hBΓ ωB XB
  exact ⟨fun hZ => by simpa only [ωB, XB, ωA, XA, transport_trans] using h₃.1 (h₂.1 (h₁.1 hZ)),
    fun hL => by simpa only [ωB, XB, ωA, XA, transport_trans] using h₃.2 (h₂.2 (h₁.2 hL))⟩

omit [NeZero n] in
set_option maxHeartbeats 600000 in
/-- Two presentations of the same rank and the same number of positions, with isomorphic
members at every position, have the same support. -/
private theorem support_mk_eq_of_iso {r : ℕ} (hr₀ hr₀' : 0 < r)
    (ρ π : letI := (D r).topology; GenuineSmoothRep.{u, u, u} (inl (Cover r)) ε)
    (s t : ℝ) (a b : ℤ) {l : ℕ} (hl hl' : 0 < l)
    (e : ∀ i : ℕ, letI := (D r).topology;
      Nonempty ((kpRealPowerTwist (inl (Cover r)) (projection (Cover r))
        (D r).continuous_projection (projection_inl (Cover r)) ε (s * ((a : ℝ) + i))).obj ρ ≅
        (kpRealPowerTwist (inl (Cover r)) (projection (Cover r))
          (D r).continuous_projection (projection_inl (Cover r)) ε (t * ((b : ℝ) + i))).obj π)) :
    (⟨r, hr₀, ρ, s, a, l, hl⟩ : KPSegment.{u, u, u} (fun q => Cover q) D ε).support =
      (⟨r, hr₀', π, t, b, l, hl'⟩ : KPSegment.{u, u, u} (fun q => Cover q) D ε).support := by
  unfold KPSegment.support
  apply congrArg Set.range
  funext i
  let := (D r).topology
  obtain ⟨f⟩ := e i.val
  exact congrArg (Sigma.mk r) ((SmoothRep.isoClass_eq_iff _ _).mpr
    ⟨(genuineSmoothProperty (inl (Cover r)) ε).ι.mapIso f⟩)

set_option maxHeartbeats 1800000 in
/-- With uniqueness of the positive step, a segment supported in the support of another
segment occupies an integer interval on the latter's line. -/
theorem exists_interval_of_support_subset
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    (Δ Γ : (KPCuspidalSegment.{u, u} hn hA K H c D ε))
    (hsub : Γ.val.support ⊆ Δ.val.support) :
    ∃ b : ℤ, (Δ.interval b Γ.val.length Γ.val.length_pos).val.support = Γ.val.support := by
  have hr := KPSegment.rank_eq_of_support_subset hsub
  obtain ⟨⟨r, hr₀, ρ, s, a, k, hk⟩, hΔ⟩ := Δ
  obtain ⟨⟨r', hr₀', π, t, b, l, hl⟩, hΓ⟩ := Γ
  change r' = r at hr
  subst r'
  let Δ : (KPCuspidalSegment.{u, u} hn hA K H c D ε) := ⟨⟨r, hr₀, ρ, s, a, k, hk⟩, hΔ⟩
  let Γ : (KPCuspidalSegment.{u, u} hn hA K H c D ε) := ⟨⟨r, hr₀', π, t, b, l, hl⟩, hΓ⟩
  let := (D r).topology
  let zero : Fin l := ⟨0, hl⟩
  have hfirst := hsub (Γ.supportEquiv zero).property
  obtain ⟨j, hj⟩ := hfirst
  have hc : (Δ.val.member j.val).obj.isoClass = (Γ.val.member 0).obj.isoClass :=
    eq_of_heq (Sigma.mk.inj_iff.mp hj).2
  obtain ⟨iso⟩ := (SmoothRep.isoClass_eq_iff _ _).mp hc
  let e : Δ.val.member j.val ≅ Γ.val.member 0 := ObjectProperty.isoMk _ iso
  have hs : IsKPReducibilityExponent hn hA K H c D ε hr₀ (Δ.val.member j.val) s :=
    hΔ.2.realPowerTwist (s * ((a : ℝ) + j.val))
  have ht : IsKPReducibilityExponent hn hA K H c D ε hr₀ (Γ.val.member 0) t :=
    hΓ.2.realPowerTwist (t * ((b : ℝ) + (0 : ℕ)))
  have he := isKPWeaklyEquivalent_of_iso (inl (Cover r)) (projection (Cover r))
    (D r).continuous_projection (projection_inl (Cover r)) n hn ε e
  have hirr : (Γ.val.member 0).obj.IsIrreducible :=
    (SmoothRep.isIrreducible_twist_iff (kpRealPowerCharacter (projection (Cover r)) _)
      (isOpen_ker_kpRealPowerCharacter (projection (Cover r)) (D r).continuous_projection _)
      π.obj).mpr hΓ.1.1
  have hst : s = t := hUnique hr₀ hirr (hs.of_weakEquivalence he) ht
  have hIso (i : ℕ) : Δ.val.member (j.val + i) ≅ Γ.val.member i := by
    have e₀ : (kpRealPowerTwist (inl (Cover r)) (projection (Cover r)) (D r).continuous_projection
      (projection_inl (Cover r)) ε (t * i)).obj (Γ.val.member 0) ≅ Γ.val.member i := by
      simpa only [Nat.zero_add] using Γ.memberAddTwistIso 0 i
    have e₁ : (kpRealPowerTwist (inl (Cover r)) (projection (Cover r)) (D r).continuous_projection
      (projection_inl (Cover r)) ε (t * i)).obj (Δ.val.member j.val) ≅ Δ.val.member (j.val + i) := by
      have e' : (kpRealPowerTwist (inl (Cover r)) (projection (Cover r)) (D r).continuous_projection
      (projection_inl (Cover r)) ε (s * i)).obj (Δ.val.member j.val) ≅ Δ.val.member (j.val + i) :=
        Δ.memberAddTwistIso j.val i
      rw [← hst]
      exact e'
    exact e₁.symm ≪≫ (kpRealPowerTwist (inl (Cover r)) (projection (Cover r)) (D r).continuous_projection
      (projection_inl (Cover r)) ε (t * i)).mapIso e ≪≫ e₀
  refine ⟨a + (j.val : ℤ), ?_⟩
  refine support_mk_eq_of_iso hr₀ hr₀' ρ π s t (a + (j.val : ℤ)) b hl hl (fun i => ?_)
  have hx : s * (((a + (j.val : ℤ) : ℤ) : ℝ) + (i : ℝ)) = s * ((a : ℝ) + ((j.val + i : ℕ) : ℝ)) := by
    push_cast
    ring
  rw [hx]
  exact ⟨hIso i⟩

private theorem interval_support_subset (U : (KPCuspidalSegment.{u, u} hn hA K H c D ε)) {a b : ℤ} {k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hstart : b ≤ a) (hend : a + (k : ℤ) ≤ b + (l : ℤ)) :
    (U.interval a k hk).val.support ⊆ (U.interval b l hl).val.support := by
  rw [U.interval_support_eq_image_Ico a k hk, U.interval_support_eq_image_Ico b l hl]
  exact Set.image_mono fun _ hx => ⟨hstart.trans hx.1, hx.2.trans_le hend⟩

set_option maxHeartbeats 1200000 in
private theorem precedes_of_interval_supports (Δ Γ U : (KPCuspidalSegment.{u, u} hn hA K H c D ε)) (h : IsLinked Δ Γ)
    (hU : U.val.support = Δ.val.support ∪ Γ.val.support) {a b : ℤ}
    (ha : (U.interval a Δ.val.length Δ.val.length_pos).val.support = Δ.val.support)
    (hb : (U.interval b Γ.val.length Γ.val.length_pos).val.support = Γ.val.support)
    (hab : a ≤ b) : Precedes Δ Γ := by
  let a' : ℤ := a + (Δ.val.length : ℤ)
  let b' : ℤ := b + (Γ.val.length : ℤ)
  have hend : a' < b' := lt_of_not_ge (fun he => h.2.1 (by
    rw [← hb, ← ha]
    exact interval_support_subset U Γ.val.length_pos Δ.val.length_pos hab he))
  have hstart : a < b := lt_of_le_of_ne hab (fun he => h.1 (by
    rw [← ha, ← hb]
    exact interval_support_subset U Δ.val.length_pos Γ.val.length_pos he.ge hend.le))
  have hV : (U.interval U.val.start U.val.length U.val.length_pos).val.support = U.val.support := by
    cases U
    rfl
  have hcover : Set.Ico U.val.start (U.val.start + (U.val.length : ℤ)) =
      Set.Ico a a' ∪ Set.Ico b b' := by
    apply (Set.image_injective.mpr U.lineClass_injective)
    rw [Set.image_union, ← U.interval_support_eq_image_Ico a _ Δ.val.length_pos,
      ← U.interval_support_eq_image_Ico b _ Γ.val.length_pos,
      ← U.interval_support_eq_image_Ico U.val.start _ U.val.length_pos, hV, ha, hb]
    exact hU
  have hgap : b ≤ a' := by
    by_contra! hgap
    have hk := Δ.val.length_pos
    have hl := Γ.val.length_pos
    have haU : a ∈ Set.Ico U.val.start (U.val.start + (U.val.length : ℤ)) := by
      rw [hcover]
      exact Or.inl ⟨le_rfl, by dsimp only [a']; omega⟩
    have hbU : b ∈ Set.Ico U.val.start (U.val.start + (U.val.length : ℤ)) := by
      rw [hcover]
      exact Or.inr ⟨le_rfl, by dsimp only [b']; omega⟩
    have hmid : a' ∈ Set.Ico U.val.start (U.val.start + (U.val.length : ℤ)) :=
      ⟨haU.1.trans (by dsimp only [a']; omega), hgap.trans hbU.2⟩
    rw [hcover] at hmid
    exact hmid.elim (fun hleft => (lt_irrefl a') hleft.2) (fun hright => (not_le_of_gt hgap) hright.1)
  exact ⟨h, U.interval a Δ.val.length Δ.val.length_pos, b, Γ.val.length,
    Γ.val.length_pos, ha, hb, hstart, hend, hgap⟩

set_option maxHeartbeats 1200000 in
/-- Linked segments occur in one of the two precedence orders when the positive step is unique. -/
theorem IsLinked.precedes_or_precedes
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    {Δ Γ : (KPCuspidalSegment.{u, u} hn hA K H c D ε)} (h : IsLinked Δ Γ) :
    Precedes Δ Γ ∨ Precedes Γ Δ := by
  obtain ⟨U, hU⟩ := h.2.2
  have hΔ : Δ.val.support ⊆ U.val.support := hU ▸ Set.subset_union_left
  have hΓ : Γ.val.support ⊆ U.val.support := hU ▸ Set.subset_union_right
  obtain ⟨a, ha⟩ := exists_interval_of_support_subset hUnique U Δ hΔ
  obtain ⟨b, hb⟩ := exists_interval_of_support_subset hUnique U Γ hΓ
  by_cases hab : a ≤ b
  · exact Or.inl (precedes_of_interval_supports Δ Γ U h hU ha hb hab)
  · have hU' := hU.trans (Set.union_comm _ _)
    have hr : IsLinked Γ Δ := ⟨h.2.1, h.1, U, hU'⟩
    exact Or.inr (precedes_of_interval_supports Γ Δ U hr hU' hb ha (le_of_not_ge hab))

end KPCuspidalSegment

end Langlands.KazhdanPatterson
