import Langlands.Stabilization.Elliptic.SL2.Matching
import Langlands.Stabilization.Elliptic.SL2.DeterminantProof
import Langlands.Stabilization.Elliptic.SL2.RealizationProof
import Langlands.Stabilization.Elliptic.SL2.StrongIndexProof
import Langlands.Stabilization.Elliptic.GlobalObstructionProof

/-! # Proof of the two matching equations on regular elliptic classes of SL₂

The split datum of a rational representative is regular elliptic, its Kottwitz group has
order two, and the obstruction character at the nonidentity element is the quadratic sign
of the determinant class, since both are `1` exactly on the rationally represented adelic
classes. The two matching equations then agree term by term.
-/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open _root_.CategoryTheory _root_.AlgebraicGeometry Global
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.EllipticSL2
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section OrderTwo

variable {K : Type*} [Group K]

/-- A group of order two has a unique nonidentity element. -/
theorem existsUnique_ne_one_of_card_eq_two (h : Nat.card K = 2) : ∃! κ : K, κ ≠ 1 :=
  (Nat.card_eq_two_iff' 1).mp h

/-- On a group of order two a character is trivial exactly when it is trivial at the
nonidentity element. -/
theorem eq_one_iff_apply_eq_one_of_card_eq_two (h : Nat.card K = 2) (χ : K →* ℂˣ) {κ : K}
    (hκ : κ ≠ 1) : χ = 1 ↔ χ κ = 1 := by
  constructor
  · rintro rfl
    rfl
  · intro hχ
    ext κ'
    by_cases h' : κ' = 1
    · subst h'
      simp
    · obtain ⟨κ₀, -, huniq⟩ := existsUnique_ne_one_of_card_eq_two h
      obtain rfl : κ' = κ := (huniq κ' h').trans (huniq κ hκ).symm
      simp [hχ]

/-- On a group of order two a character takes only the values `±1`. -/
theorem apply_eq_neg_one_of_card_eq_two (h : Nat.card K = 2) (χ : K →* ℂˣ) (κ : K)
    (hχ : χ κ ≠ 1) : (χ κ : ℂ) = -1 := by
  have h2 : χ κ ^ 2 = 1 := by
    rw [← map_pow, ← h, pow_card_eq_one', map_one]
  have h3 : (χ κ : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, h2, Units.val_one]
  rcases sq_eq_one_iff.mp h3 with h4 | h4
  · exact absurd (Units.ext h4) hχ
  · exact h4

end OrderTwo

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
/-- The identity inner twisting has discrepancy `1` at every Galois element. -/
theorem splitDatum_isDiscrepancy (R : StrongRepresentative F (group F))
    (σ : Gal(AlgebraicClosure F/F)) : (splitDatum R).IsDiscrepancy σ 1 := by
  intro x
  simp only [map_one, one_mul, mul_one, inv_one]
  rfl

omit [NumberField F] in
/-- A rational representative in the split group gives a regular elliptic datum, once the
derived group of its choice is simply connected. -/
theorem splitDatum_isRegularElliptic (R : StrongRepresentative F (group F))
    (hsc : IsSimplyConnected R.a.derived) : (splitDatum R).IsRegularElliptic :=
  ⟨isQuasiSplit_group, R.a.isCover.isConnectedReductive, hsc,
    (SpecialLinear.isSimplyConnectedDerivedCover_id (Fin 2) F).isDerivedSubgroup,
    SpecialLinear.isSimplyConnected (Fin 2) F, R.centralizer, R.elliptic,
    fun σ => ⟨1, splitDatum_isDiscrepancy R σ⟩⟩

/-- Rational representation of an adelic class is unchanged under the identification of
equal geometric fibres. -/
theorem mem_range_localize_cast {b b' : GeometricClass F (group F)} (h : b = b')
    (a : AdelicClasses F (group F) b) :
    Equiv.cast (congrArg (AdelicClasses F (group F)) h) a ∈
        Set.range (localize F (group F) b') ↔
      a ∈ Set.range (localize F (group F) b) := by
  subst h
  rfl

open Classical in
/-- On a regular elliptic datum whose Kottwitz group has order two, the obstruction at
the nonidentity element is `1` on rationally represented classes and `-1` otherwise. -/
theorem obstruction_apply_of_card_eq_two (hO : GlobalObstructionStatement)
    (hT : GlobalTorusTateNakayamaStatement) {G : GroupScheme (Spec (CommRingCat.of F))}
    (D : RegularDatum F G) (hD : D.IsRegularElliptic) (hk : Nat.card (kottwitzGroup D.a) = 2)
    (a : AdelicClasses F G D.geometricClass) (χ : kottwitzGroup D.a →* ℂˣ)
    (hχ : D.HasObstruction a χ) {κ : kottwitzGroup D.a} (hκ : κ ≠ 1) :
    (χ κ : ℂ) = if a ∈ Set.range (localize F G D.geometricClass) then 1 else -1 := by
  have hrange := (((hO hT D hD).2 a).2 χ hχ).2.1
  split_ifs with hmem
  · rw [hrange.mpr hmem, MonoidHom.one_apply, Units.val_one]
  · refine apply_eq_neg_one_of_card_eq_two hk χ κ fun h => hmem (hrange.mp ?_)
    exact (eq_one_iff_apply_eq_one_of_card_eq_two hk χ hκ).mpr h

open Classical in
/-- The quadratic sign of the determinant class is `1` on rationally represented classes
and `-1` otherwise. -/
theorem sign_adelic_eq {d : F} [Fact (¬ IsSquare d)] (z : Torus d) (hz : z.val.val.im ≠ 0)
    (L : Labels z) (b : AdelicClasses F (group F) (geometric z)) :
    sign d (L.adelic b) = if b ∈ Set.range (localize F (group F) (geometric z)) then 1 else -1 := by
  obtain ⟨-, -, -, hdet⟩ := determinant F d
  obtain ⟨-, -, hinj, hL⟩ := hdet z hz
  obtain ⟨-, hsign, -, hind⟩ := hL L
  split_ifs with hmem
  · obtain ⟨c, hc⟩ := hmem
    exact (hsign b).mpr ⟨c, hc, fun c' hc' => hinj (hc'.trans hc.symm)⟩
  · have h3 := hind b
    rw [Set.indicator_of_notMem hmem] at h3
    linear_combination (2 : ℂ) * h3

variable {p : ∀ E : Quadratics F, Presentation E} {I : TraceIndex p}

/-- Every nonsplit trace has a rational representative. -/
theorem representatives_nonempty (hS : StrongIndexStatement) (I : TraceIndex p) :
    Nonempty (Representatives I) := by
  obtain ⟨⟨e, he⟩, -, -⟩ := hS F p I
  exact ⟨fun t => ⟨(e t).rep, (e t).property.choose_spec.trans (he t)⟩⟩

/-- The Kottwitz group of a rational representative of a nonsplit trace has order two. -/
theorem card_kottwitzGroup (hS : StrongIndexStatement) (I : TraceIndex p) (t : EllipticTrace F)
    (R : StrongRepresentative F (group F)) (hR : R.stable = I.cl t) :
    Nat.card (kottwitzGroup R.a) = 2 := by
  obtain ⟨-, -, htorus⟩ := hS F p I
  have hv := (I.above t).property
  rw [← hv] at hR
  exact (htorus (I.above t).val.1 (I.above t).val.2 R (hR.trans (I.cl_spec _ _))).2

/-- Every rational representative gives a regular elliptic split datum. -/
theorem splitDatum_isRegularElliptic_of (hS : StrongIndexStatement) (I : TraceIndex p)
    (R : StrongRepresentative F (group F)) : (splitDatum R).IsRegularElliptic :=
  splitDatum_isRegularElliptic R ((hS F p I).2.1 R.a).1

variable (r : Representatives I)

/-- The obstruction characters exist and are unique. -/
theorem existsUnique_isObstructionFamily (hO : GlobalObstructionStatement)
    (hT : GlobalTorusTateNakayamaStatement)
    (hreg : ∀ t, (splitDatum (r t).val).IsRegularElliptic) :
    ∃! χ : Characters r, IsObstructionFamily r χ := by
  have hob : ∀ t a, ∃! χ, (splitDatum (r t).val).HasObstruction a χ :=
    fun t a => ((hO hT (splitDatum (r t).val) (hreg t)).2 a).1
  refine ⟨fun t a => (hob t (relabel (r t).property.symm a)).exists.choose,
    fun t a => (hob t _).exists.choose_spec, ?_⟩
  intro χ hχ
  funext t a
  exact (hob t _).unique (hχ t a) (hob t _).exists.choose_spec

open Classical in
/-- The value of an obstruction character at the nonidentity element is the quadratic
sign of the determinant class. -/
theorem obstructionFamily_apply (hO : GlobalObstructionStatement)
    (hT : GlobalTorusTateNakayamaStatement)
    (hreg : ∀ t, (splitDatum (r t).val).IsRegularElliptic)
    (hk : ∀ t, Nat.card (kottwitzGroup (r t).val.a) = 2)
    (χ : Characters r) (hχ : IsObstructionFamily r χ)
    (E : Quadratics F) (z : RegularPoints (p E).d) [Fact (¬ IsSquare (p E).d)]
    (L : Labels z.val) (a : AdelicClasses F (group F) (I.cl (I.tr ⟨E, z⟩)))
    (κ : kottwitzGroup (r (I.tr ⟨E, z⟩)).val.a) (hκ : κ ≠ 1) :
    (χ (I.tr ⟨E, z⟩) a κ : ℂ) = sign (p E).d (L.adelic (I.atPoint E z a)) := by
  have h1 := obstruction_apply_of_card_eq_two hO hT (splitDatum (r (I.tr ⟨E, z⟩)).val)
    (hreg _) (hk _) (relabel (r (I.tr ⟨E, z⟩)).property.symm a) (χ _ a) (hχ _ a) hκ
  have htr : relabel (r (I.tr ⟨E, z⟩)).property.symm a ∈
        Set.range (localize F (group F) (splitDatum (r (I.tr ⟨E, z⟩)).val).geometricClass) ↔
      I.atPoint E z a ∈ Set.range (localize F (group F) (geometric z.val)) :=
    (mem_range_localize_cast (r (I.tr ⟨E, z⟩)).property.symm a).trans
      (mem_range_localize_cast (I.cl_spec E z) a).symm
  rw [sign_adelic_eq z.val z.property L]
  exact h1.trans (if_congr htr rfl rfl)

/-- Substituting the obstruction values term by term gives the determinant form of the
two matching equations. -/
theorem matchesByObstruction_iff
    (hk : ∀ t, Nat.card (kottwitzGroup (r t).val.a) = 2) (χ : Characters r)
    (hval : ∀ (E : Quadratics F) (z : RegularPoints (p E).d) [Fact (¬ IsSquare (p E).d)]
      (L : Labels z.val) (a : AdelicClasses F (group F) (I.cl (I.tr ⟨E, z⟩)))
      (κ : kottwitzGroup (r (I.tr ⟨E, z⟩)).val.a), κ ≠ 1 →
      (χ (I.tr ⟨E, z⟩) a κ : ℂ) = sign (p E).d (L.adelic (I.atPoint E z a)))
    {dg : AdelicVolume F (group F)} (M : OrbitalData I dg)
    (f f₀ : AdelicGroupPoints F (group F) → ℂ) (h : TorusFunctions p) :
    MatchesByObstruction r χ M f f₀ h ↔
      (∀ t, M.stable f₀ t = M.stable f t) ∧ M.MatchesTori f h := by
  have hone : ∀ t, ∑' a, (χ t a 1 : ℂ) * M.value f t a = M.stable f t := by
    intro t
    simp only [map_one, Units.val_one, one_mul]
    rfl
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun t => (h1 t).trans (hone t), ?_⟩
    intro E z
    have : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
    intro L
    obtain ⟨κ, hκ, -⟩ := existsUnique_ne_one_of_card_eq_two (hk (I.tr ⟨E, z⟩))
    rw [h2 E z κ hκ]
    exact tsum_congr fun a => by rw [hval E z L a κ hκ]
  · rintro ⟨h1, h2⟩
    refine ⟨fun t => (h1 t).trans (hone t).symm, ?_⟩
    intro E z _ κ hκ
    have : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
    obtain ⟨L⟩ := ((determinant F (p E).d).2.2.2 z.val z.property).1
    rw [h2 E z L]
    exact tsum_congr fun a => by rw [hval E z L a κ hκ]

/-- The matching statement, given the strongly regular elliptic classes of SL₂ in trace
coordinates and the global obstruction with κ-inversion. -/
theorem matching_of (hS : StrongIndexStatement) (hO : GlobalObstructionStatement) :
    MatchingStatement := by
  intro hT F _ _ p I
  refine ⟨representatives_nonempty hS I, fun r => ?_⟩
  have hreg : ∀ t, (splitDatum (r t).val).IsRegularElliptic :=
    fun t => splitDatum_isRegularElliptic_of hS I (r t).val
  have hk : ∀ t, Nat.card (kottwitzGroup (r t).val.a) = 2 :=
    fun t => card_kottwitzGroup hS I t _ (r t).property
  refine ⟨fun t => ⟨hreg t, existsUnique_ne_one_of_card_eq_two (hk t)⟩,
    existsUnique_isObstructionFamily r hO hT hreg, fun χ hχ => ?_⟩
  have hval := obstructionFamily_apply r hO hT hreg hk χ hχ
  refine ⟨?_, fun dg M f f₀ h => matchesByObstruction_iff r hk χ hval M f f₀ h⟩
  intro E z
  have : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
  intro _ L a κ hκ
  exact hval E z L a κ hκ

/-- For arbitrary strong coordinates on SL₂, the obstruction characters recover the
quadratic determinant signs and hence the two matching equations. -/
theorem matching : MatchingStatement :=
  matching_of strongIndex globalObstruction

end Langlands.Stabilization.Elliptic.SL2
