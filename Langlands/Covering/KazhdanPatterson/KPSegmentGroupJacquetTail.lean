import Langlands.Covering.KazhdanPatterson.KPMultisegmentWordRecognition
import Langlands.Covering.KazhdanPatterson.KPSupportMatrixCut
import Langlands.Covering.KazhdanPatterson.CoverCuspidalEmbedding
import Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryReduction
import Langlands.Covering.KazhdanPatterson.CoverLeviParabolicGeometryProof
import Langlands.Covering.KazhdanPatterson.KPLeviQuasicuspidalOfStandard
import Langlands.Covering.KazhdanPatterson.KPWeakCuspidalSupportUniform
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductComparison
import Langlands.Representation.Parabolic.FlattenedTensorOccurrences

/-! # Jacquet tails of products of segments with a common final member

Let `P = Z(Δ₁) × ⋯ × Z(Δ_k)` be an irreducible product of socles of segments of one cuspidal
rank `d₀` along an ordering `d` with `k` segments, all of which end with a member of the same
weak class `x` (`KPMultisegmentOrdering.HasCommonLastClass`). This module shows that `P`
satisfies the tail condition `KPJacquetTailAvoids` of Kaplan, Lapid and Zou, Lemma 5.8, against
every multiset of weak classes that does not contain `x`
(`KPMultisegmentOrdering.kpJacquetTailAvoids_of_isSocleProduct`). This is the input of that lemma
for one group in the weak-class form of the grouping of a multisegment by final extremities in
Mínguez and Sécherre, *Représentations banales de GL_m(D)*, §5.3, (5.3).

The steps are:

* `exists_cuspidalRefinement_of_isSubquotient_kpNormalizedJacquet`: below an irreducible
  subquotient `τ` of a normalized Jacquet module of an irreducible `π` there are a refinement of
  the block shape and an irreducible quasicuspidal `X` such that the finer Jacquet module of `π`
  maps nonzero to `X` and `τ` maps nonzero to the induction of `X`;
* `KPMultisegmentOrdering.getLast?_eq_of_kpNormalizedJacquet_hom`: the last factor of a
  quasicuspidal quotient of a Jacquet module of `P` along blocks of size `d₀` has class `x`, by the
  interleaving of segment words `KPMultisegmentOrdering.cuspidalJacquetWord_isWordInterleaving`;
* `KPMultisegmentOrdering.isKPWeakCuspidalSupport_eq_of_isSocleProduct`: every weak cuspidal
  support of `P` is the multiset of the classes of the members of the segments of `d`;
* `KPMultisegmentOrdering.mem_of_isKPWeakCuspidalSupport_of_isSubquotient`: for a subquotient
  `(σ₁ ⊗ σ₂)_ω` of a Jacquet module of `P` along a composition `(b, t)`, the class `x` lies in
  every weak cuspidal support of `σ₂`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open Geometric (BlockRefinement blockIndex)
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Combinatorics (IsWordInterleaving)

attribute [local instance] trivialCoefficientAction

universe u

/-- Only the empty family of words interleaves to the empty word. -/
theorem _root_.Langlands.Combinatorics.IsWordInterleaving.eq_nil_of_nil {α : Type*}
    {words : List (List α)} (h : IsWordInterleaving words []) : words = [] := by
  cases h
  rfl

/-- If every word of an interleaving ends with the letter `x`, then so does a nonempty
interleaved word. -/
theorem _root_.Langlands.Combinatorics.IsWordInterleaving.getLast?_eq {α : Type*}
    {words : List (List α)} {w : List α} (h : IsWordInterleaving words w) {x : α}
    (hx : ∀ u ∈ words, u.getLast? = some x) (hw : w ≠ []) : w.getLast? = some x := by
  induction h with
  | nil => exact absurd rfl hw
  | @cons a v w rest words hp hw' ih =>
    have hmem : ∀ u ∈ (if v.isEmpty then rest else v :: rest), u.getLast? = some x := by
      intro u hu
      by_cases hv : v.isEmpty
      · rw [ite_eq_left hv] at hu
        exact hx u (hp.symm.subset (List.mem_cons_of_mem _ hu))
      · rw [ite_eq_right hv] at hu
        rcases List.mem_cons.mp hu with rfl | hu
        · have h1 := hx _ (hp.symm.subset List.mem_cons_self)
          have hv' : u ≠ [] := fun h => hv (by rw [h]; rfl)
          obtain ⟨b, u', rfl⟩ := List.exists_cons_of_ne_nil hv'
          rwa [List.getLast?_cons_cons] at h1
        · exact hx u (hp.symm.subset (List.mem_cons_of_mem _ hu))
    by_cases hw0 : w = []
    · subst hw0
      have hnil := hw'.eq_nil_of_nil
      have hv : v = [] := by
        by_contra hv
        have hv' : v.isEmpty = false := by
          cases v with
          | nil => exact absurd rfl hv
          | cons _ _ => rfl
        rw [hv'] at hnil
        simp at hnil
      subst hv
      simpa using hx _ (hp.symm.subset List.mem_cons_self)
    · obtain ⟨b, w', rfl⟩ := List.exists_cons_of_ne_nil hw0
      rw [List.getLast?_cons_cons]
      exact ih hmem hw0

/-- If the concatenation of a nonempty family of words has last letter `x` and the last word of
the family is nonempty, then `x` is a letter of the last word. -/
private theorem mem_last_of_getLast?_flatten_ofFn {α : Type*} {m : ℕ}
    (L : Fin (m + 1) → List α) (hL : L (Fin.last m) ≠ []) {x : α}
    (hx : (List.ofFn L).flatten.getLast? = some x) : x ∈ L (Fin.last m) := by
  rw [List.ofFn_succ_last, List.flatten_concat, List.getLast?_append] at hx
  cases hy : (L (Fin.last m)).getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hy) hL
  | some y =>
    rw [hy, Option.some_or, Option.some.injEq] at hx
    subst hx
    exact List.mem_of_getLast? hy

/-- Listing a function along the flattening of a refinement of a two-block shape `(b, t)`: if the
list has last letter `x`, then `x` is the value at a position inside the second block. -/
private theorem exists_second_block_of_getLast?_ofFn {β : Type*} {r b t : ℕ} (hb : 0 < b)
    (ht : 0 < t) (h : b + t = r) (S : BlockRefinement (BlockShape.ofPair b t hb ht h))
    (G : Fin ((BlockShape.ofPair b t hb ht h).flatten S).length → β) {x : β}
    (hx : (List.ofFn G).getLast? = some x) :
    ∃ j : Fin (S (Fin.last 1)).length,
      G ((BlockShape.ofPair b t hb ht h).flattenBlockEquiv S ⟨Fin.last 1, j⟩) = x := by
  have hsplit := ofFn_comp_flattenBlockEquiv_symm (BlockShape.ofPair b t hb ht h) S
    (fun q => G ((BlockShape.ofPair b t hb ht h).flattenBlockEquiv S q))
  simp only [Equiv.apply_symm_apply] at hsplit
  rw [hsplit] at hx
  have hL : (List.ofFn fun j : Fin (S (Fin.last 1)).length =>
      G ((BlockShape.ofPair b t hb ht h).flattenBlockEquiv S ⟨Fin.last 1, j⟩)) ≠ [] := by
    rw [ne_eq, List.ofFn_eq_nil_iff]
    exact Nat.pos_iff_ne_zero.mp
      (CuspidalSupport.length_pos_of_pos (S (Fin.last 1))
        ((BlockShape.ofPair b t hb ht h).positive (Fin.last 1)))
  exact List.mem_ofFn.mp (mem_last_of_getLast?_flatten_ofFn (m := 1)
    (fun i => List.ofFn fun j : Fin (S i).length =>
      G ((BlockShape.ofPair b t hb ht h).flattenBlockEquiv S ⟨i, j⟩)) hL hx)

section OneCover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- Composing a nonzero morphism with isomorphisms on both sides gives a nonzero morphism. -/
private theorem iso_comp_comp_iso_ne_zero_tail {G : Type u} [Group G] [TopologicalSpace G]
    {A A' X X' : SmoothRep.{0, u, u} ℂ G} (e : A' ≅ A) (φ : A ⟶ X) (e' : X ≅ X')
    (hφ : φ ≠ 0) : e.hom ≫ φ ≫ e'.hom ≠ 0 := by
  intro h
  apply hφ
  have h' : e.inv ≫ (e.hom ≫ φ ≫ e'.hom) ≫ e'.inv = 0 := by
    rw [h, Limits.zero_comp, Limits.comp_zero]
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] using h'

/-- A surjective morphism onto an irreducible representation is not zero. -/
theorem SmoothRep.ne_zero_of_surjective_of_isIrreducible {G : Type u} [Group G]
    [TopologicalSpace G] {A X : SmoothRep.{0, u, u} ℂ G} (hX : X.IsIrreducible) (q : A ⟶ X)
    (hq : Function.Surjective (SmoothRep.hom q)) : q ≠ 0 := by
  let _ : X.representation.IsIrreducible := hX
  let _ : Nontrivial X := CuspidalSupport.nontrivial_of_isIrreducible X.representation
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  obtain ⟨v, hv⟩ := hq x
  apply hx
  rw [← hv, h]
  rfl

/-- An injective morphism out of an irreducible representation is not zero. -/
theorem SmoothRep.ne_zero_of_injective_of_isIrreducible {G : Type u} [Group G]
    [TopologicalSpace G] {A X : SmoothRep.{0, u, u} ℂ G} (hA : A.IsIrreducible) (i : A ⟶ X)
    (hi : Function.Injective (SmoothRep.hom i)) : i ≠ 0 := by
  let _ : A.representation.IsIrreducible := hA
  let _ : Nontrivial A := CuspidalSupport.nontrivial_of_isIrreducible A.representation
  intro h
  exact LinearMap.ne_zero_of_injective hi (congrArg (fun f => (SmoothRep.hom f).toLinearMap) h)

set_option maxHeartbeats 4000000 in
/-- **A cuspidal refinement below an irreducible Jacquet subquotient.** Let `π` be an irreducible
genuine representation of the cover and `τ` an irreducible genuine representation of the covered
Levi of a block shape `B` that is a subquotient of the normalized Jacquet module of `π` along `B`.
Then there are a refinement `S` of `B` and an irreducible quasicuspidal genuine representation
`X` of the covered Levi of the flattening `B.flatten S` such that the normalized Jacquet module of
`π` along `B.flatten S` has a nonzero morphism to `X`, and `τ` has a nonzero morphism to the
normalized induction of `X` from the covered Levi of `B.flatten S` to that of `B`. -/
theorem exists_cuspidalRefinement_of_isSubquotient_kpNormalizedJacquet
    (B : BlockShape r) (π : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (hπ : letI := D.topology; π.obj.IsIrreducible)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (hτ : letI := D.topology; τ.obj.IsIrreducible)
    (hsq : letI := D.topology
      τ.obj.IsSubquotient ((kpNormalizedJacquet σ D hn ε B).obj π).obj) :
    letI := D.topology
    ∃ (S : BlockRefinement B) (X : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε (B.flatten S)),
      X.obj.IsIrreducible ∧ IsKPLeviQuasicuspidal σ D hn (B.flatten S) X.obj.representation ∧
      (∃ f : ((kpNormalizedJacquet σ D hn ε (B.flatten S)).obj π).obj ⟶ X.obj, f ≠ 0) ∧
      ∃ ι : τ.obj ⟶ (refinedCoveredInductionFunctor.{u, u} B S σ D hn).obj X.obj, ι ≠ 0 := by
  classical
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨I, rfl⟩ : ∃ I, kpRootShape r I = B := ⟨_, kpRootShape_leviRootSubsetEquiv r B⟩
  let πU := SmoothRep.pullback (kpWholeLeviEquiv σ D) π.obj
  have hπU : πU.IsIrreducible := (smoothPullback_isIrreducible_iff _ π.obj).mpr hπ
  let rB := (kpNormalizedJacquet σ D hn ε (kpRootShape r I)).obj π
  let eB := kpNormalizedJacquetShapeIso σ D hn ε I rfl π
  have hsqI : SmoothRep.IsSubquotient (τ.obj : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
      ((kpLeviJacquet.{u, u} σ D hn (Finset.subset_univ I)).obj πU) :=
    (hsq.of_iso_right (CuspidalSupport.smoothRepPullbackReflIso rB.obj).symm).of_iso_right eB
  obtain ⟨J, hJI, ρ, hρ, hρc, q, hq, hemb⟩ := exists_kpLeviCuspidalQuotient_and_embedding
    kpLeviParabolicGeometry kpLeviParabolicStages F r n σ D hn I τ.obj hτ
  -- `ρ` is a quotient of the Jacquet module of `π` along `J`.
  have hρsq₀ := isSubquotient_kpLeviJacquet_of_isSubquotient σ D hn kpLeviParabolicGeometry hJI
    τ.obj _ ρ q hq hsqI
  obtain ⟨est⟩ := (kpLeviParabolicStages F r n σ D hn).1 J I Finset.univ hJI
    (Finset.subset_univ I)
  have hρsq : SmoothRep.IsSubquotient ρ
      ((kpLeviJacquet.{u, u} σ D hn (Finset.subset_univ J)).obj πU) :=
    hρsq₀.of_iso_right (est.app πU)
  have hfin := kpLeviJacquet_hasFiniteLength_of_isIrreducible σ D hn (Finset.subset_univ J) πU
    hπU
  obtain ⟨q', hq'⟩ := exists_surjective_of_isSubquotient_kpLevi σ D hn J _ ρ hfin hρ hρc hρsq
  -- The block shape of `J` refines that of `I`.
  obtain ⟨S, hS⟩ := Aubert.exists_refinement_of_cuts_subset (kpRootShape r I) (kpRootShape r J)
    (kpRootShape_cuts_subset hJI)
  let eJ := kpShapeLeviEquiv σ D J hS.symm
  let X₀ : SmoothRep.{0, u, u} ℂ (leviPreimage ((kpRootShape r I).flatten S) σ) :=
    SmoothRep.pullback eJ.symm ρ
  let eρ : SmoothRep.pullback eJ X₀ ≅ ρ := SmoothRep.pullbackSymmIso eJ.symm ρ
  have hX₀ : X₀.IsIrreducible := (smoothPullback_isIrreducible_iff _ ρ).mpr hρ
  let jJ := kpNormalizedJacquetShapeIso σ D hn ε J hS.symm π
  have hq'0 : q' ≠ 0 := SmoothRep.ne_zero_of_surjective_of_isIrreducible hρ q' hq'
  obtain ⟨f, hf⟩ := exists_ne_zero_of_kpShapeLeviEquiv_pullback σ D J hS.symm _ X₀
    (jJ.hom ≫ q' ≫ eρ.inv) (iso_comp_comp_iso_ne_zero_tail jJ q' eρ.symm hq'0)
  have hfs : Function.Surjective (SmoothRep.hom f) := by
    let _ : X₀.representation.IsIrreducible := hX₀
    have hf0 : SmoothRep.hom f ≠ 0 := by
      intro h
      apply hf
      apply SmoothRep.hom_ext'
      rw [h]
      rfl
    exact (Representation.IsIrreducible.surjective_or_eq_zero (SmoothRep.hom f)).resolve_right hf0
  let rJ := (kpNormalizedJacquet σ D hn ε ((kpRootShape r I).flatten S)).obj π
  let X : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε ((kpRootShape r I).flatten S) :=
    ⟨X₀, GenuineSmoothRep.property_of_subquotient _ ε
      (SmoothRep.IsQuotient.isSubquotient ⟨f, hfs⟩) rJ.property⟩
  have hXc : IsKPLeviQuasicuspidal σ D hn ((kpRootShape r I).flatten S) X₀.representation :=
    isKPLeviQuasicuspidal_of_isKPStandardCuspidal_shape σ D hn J hS.symm X₀
      (IsKPStandardCuspidal.of_surjective σ D hn eρ.inv (SmoothRep.hom_hom_surjective eρ.symm)
        hρc)
  -- `τ` maps to the induction of `X` from the refinement.
  obtain ⟨ι₀, hι₀⟩ := hemb
  let eR := refinedCoveredInductionKPLeviIso σ D hn (kpRootShape r I) S hJI hS.symm rfl X₀
  let eInd := (kpLeviInduction.{u, u} σ D hn hJI).mapIso eρ
  let eRefl := CuspidalSupport.smoothRepPullbackReflIso
    ((refinedCoveredInductionFunctor.{u, u} (kpRootShape r I) S σ D hn).obj X₀)
  let ι : τ.obj ⟶ (refinedCoveredInductionFunctor.{u, u} (kpRootShape r I) S σ D hn).obj X.obj :=
    ι₀ ≫ eInd.inv ≫ eR.inv ≫ eRefl.hom
  have hι : Function.Injective (SmoothRep.hom ι) :=
    (SmoothRep.hom_hom_injective eRefl).comp ((SmoothRep.hom_hom_injective eR.symm).comp
      ((SmoothRep.hom_hom_injective eInd.symm).comp hι₀))
  exact ⟨S, X, hX₀, hXc, ⟨f, hf⟩, ι, SmoothRep.ne_zero_of_injective_of_isIrreducible hτ ι hι⟩

end OneCover

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" => fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- All segments of the ordering `d` end with a member of the weak class `x`: for every segment
`Δ` of `d`, the last member of `Δ` has weak class `x`. This is the weak-class form of the
grouping of the segments of a multisegment by their final extremity in Mínguez and Sécherre,
*Représentations banales de GL_m(D)*, §5.3, (5.3). -/
def KPMultisegmentOrdering.HasCommonLastClass {r : ℕ}
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) (x : KPWeakClass hn K H c D ε) : Prop :=
  ∀ i, (d.segments i).memberWeakClass ((d.segments i).val.length - 1) = x

/-- The word of a cuspidal segment ends with the class of its last member. -/
theorem KPCuspidalSegment.weakWord_getLast? (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    Δ.weakWord.getLast? = some (Δ.memberWeakClass (Δ.val.length - 1)) := by
  unfold KPCuspidalSegment.weakWord
  rw [List.getLast?_eq_some_getLast (by
      rw [ne_eq, List.ofFn_eq_nil_iff]
      exact Nat.pos_iff_ne_zero.mp Δ.val.length_pos), List.getLast_ofFn]

set_option maxHeartbeats 4000000 in
/-- **The last letter of a cuspidal Jacquet word.** Let `P` be the product of the socles `Z(Δᵢ)`
along an ordering `d` of rank `N * d₀` whose segments have cuspidal rank `d₀` and all end with a
member of weak class `x`. If the normalized Jacquet module of `P` along the uniform shape
`(d₀, …, d₀)` has a nonzero morphism to a metaplectic tensor product of irreducible
quasicuspidal `π i`, then the last of the `π i` has weak class `x`. -/
theorem KPMultisegmentOrdering.cuspidalJacquetWord_getLast?_eq
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (𝒢 k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    {N d₀ : ℕ} (hd : 0 < d₀) (hN : 0 < N)
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε (N * d₀))
    (hrank : ∀ i, (d.segments i).val.rank = d₀)
    (x : KPWeakClass hn K H c D ε)
    (hx : d.HasCommonLastClass x)
    (ω : Subgroup.center (𝒢 (N * d₀)).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε)
    (hP : d.IsSocleProduct ω P)
    (m : KPShapeComparison (K := K) (H := H) (c := c) (BlockShape.uniform N d₀ hd))
    (ω' : Subgroup.center (𝒢 (N * d₀)).Extension →* ℂˣ)
    (π : ∀ i : Fin (BlockShape.uniform N d₀ hd).length,
      KPGenuineSmoothRep.{u, u} (𝒢 ((BlockShape.uniform N d₀ hd).size i))
        (D ((BlockShape.uniform N d₀ hd).size i)).topology ε)
    (hπ : ∀ i, letI := (D ((BlockShape.uniform N d₀ hd).size i)).topology
      (π i).obj.IsIrreducible)
    (hπq : ∀ i, letI := (D ((BlockShape.uniform N d₀ hd).size i)).topology
      IsKPQuasicuspidal (𝒢 ((BlockShape.uniform N d₀ hd).size i))
        (D ((BlockShape.uniform N d₀ hd).size i)) hn (π i).obj.representation)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε
      (BlockShape.uniform N d₀ hd))
    (hτ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform N d₀ hd) n (𝒢 (N * d₀)) hn
      (D (N * d₀)) ε (fun i => K ((BlockShape.uniform N d₀ hd).size i)) H c m hA
      (fun i => D ((BlockShape.uniform N d₀ hd).size i)) hN π ω' τ)
    (f : letI := (D (N * d₀)).topology
      ((kpNormalizedJacquet (𝒢 (N * d₀)) (D (N * d₀)) hn ε (BlockShape.uniform N d₀ hd)).obj
        P).obj ⟶ τ.obj)
    (hf : f ≠ 0) :
    (List.ofFn fun i => kpWeakClassOf hn K H c D ε (π i) (hπ i)).getLast? = some x := by
  have h := d.cuspidalJacquetWord_isWordInterleaving hfac hskew hrad hdiag hmap hcochain hd hN
    hrank ω P hP m ω' π hπ hπq τ hτ f hf
  refine h.getLast?_eq ?_ ?_
  · intro u hu
    unfold segmentWords at hu
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
    rw [KPCuspidalSegment.weakWord_getLast?, hx i]
  · rw [ne_eq, List.ofFn_eq_nil_iff]
    exact Nat.pos_iff_ne_zero.mp hN

set_option maxHeartbeats 4000000 in
/-- **The last letter on a shape of blocks of size `d₀`.** Under the hypotheses of
`KPMultisegmentOrdering.cuspidalJacquetWord_getLast?_eq`, let `C` be any block shape of `N * d₀`
all of whose blocks have size `d₀`. If the normalized Jacquet module of `P` along `C` has a nonzero
morphism to a metaplectic tensor product of irreducible quasicuspidal `α k`, then the last of the
`α k` has weak class `x`. -/
theorem KPMultisegmentOrdering.getLast?_eq_of_kpNormalizedJacquet_hom
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (𝒢 k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    {N d₀ : ℕ} (hd : 0 < d₀) (hN : 0 < N)
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε (N * d₀))
    (hrank : ∀ i, (d.segments i).val.rank = d₀)
    (x : KPWeakClass hn K H c D ε)
    (hx : d.HasCommonLastClass x)
    (ω : Subgroup.center (𝒢 (N * d₀)).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε)
    (hP : d.IsSocleProduct ω P)
    (C : BlockShape (N * d₀)) (hC : 0 < C.length) (hCd : ∀ k, C.size k = d₀)
    (m : KPShapeComparison (K := K) (H := H) (c := c) C)
    (ω' : Subgroup.center (𝒢 (N * d₀)).Extension →* ℂˣ)
    (α : ∀ k : Fin C.length, KPGenuineSmoothRep.{u, u} (𝒢 (C.size k)) (D (C.size k)).topology ε)
    (hα : ∀ k, letI := (D (C.size k)).topology; (α k).obj.IsIrreducible)
    (hαq : ∀ k, letI := (D (C.size k)).topology
      IsKPQuasicuspidal (𝒢 (C.size k)) (D (C.size k)) hn (α k).obj.representation)
    (X : KPGenuineLeviSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε C)
    (hX : IsGenuineMetaplecticTensorProduct C n (𝒢 (N * d₀)) hn (D (N * d₀)) ε
      (fun k => K (C.size k)) H c m hA (fun k => D (C.size k)) hC α ω' X)
    (f : letI := (D (N * d₀)).topology
      ((kpNormalizedJacquet (𝒢 (N * d₀)) (D (N * d₀)) hn ε C).obj P).obj ⟶ X.obj)
    (hf : f ≠ 0) :
    (List.ofFn fun k => kpWeakClassOf hn K H c D ε (α k) (hα k)).getLast? = some x := by
  have hCU := Classification.SegmentSocleJacquetReduction.eq_uniform_of_size_eq hd C hCd
  subst hCU
  exact d.cuspidalJacquetWord_getLast?_eq hfac hskew hrad hdiag hmap hcochain hd hN hrank x hx ω
    P hP m ω' α hα hαq X hX f hf

set_option maxHeartbeats 4000000 in
/-- **Weak cuspidal supports of an irreducible product of segment socles.** Let `d` be an
ordering of positive rank `r` whose segments all have cuspidal rank `d₀ > 0`, and let `P` be the
product `Z(Δ₁) × ⋯ × Z(Δₖ)` along `d` for the central character `ω`. If `P` is irreducible, then
every weak cuspidal support of `P` is the multiset of the weak classes of the members of the
segments of `d`. -/
theorem KPMultisegmentOrdering.isKPWeakCuspidalSupport_eq_of_isSocleProduct
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (𝒢 k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    {r d₀ : ℕ} (hr : 0 < r) (hd : 0 < d₀)
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (hrank : ∀ i, (d.segments i).val.rank = d₀)
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (𝒢 r) (D r).topology ε)
    (hP : d.IsSocleProduct ω P)
    (hPirr : letI := (D r).topology; P.obj.IsIrreducible)
    {S : Multiset (KPWeakClass hn K H c D ε)}
    (hS : IsKPWeakCuspidalSupport hn hA K H c D ε P S) :
    S = Multiset.map (fun k => kpWeakClassOf hn K H c D ε (d.cuspidalFactors k)
      (d.cuspidalFamily_isIrreducible k)) Finset.univ.val := by
  classical
  let _ : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let I := BlockShape.leviRootSubsetEquiv r (d.shape.flatten d.cuspidalRefinement)
  have hI : kpRootShape r I = d.shape.flatten d.cuspidalRefinement :=
    kpRootShape_leviRootSubsetEquiv _ _
  have hIJ : I ⊆ BlockShape.leviRootSubsetEquiv r d.shape :=
    leviRootSubsetEquiv_flatten_subset d.shape d.cuspidalRefinement
  have hC : 0 < (d.shape.flatten d.cuspidalRefinement).length :=
    CuspidalSupport.length_pos_of_pos _ hr
  obtain ⟨X, hX, g, hg⟩ := exists_injective_kpLeviInduction_of_isSocleProduct hskew hrad hdiag
    hmap hcochain hr d I hI hIJ hC ω P hP
  let k := kpWholeLeviEquiv (𝒢 r) (D r)
  let eInd := kpNormalizedInductionShapeIso (𝒢 r) (D r) hn ε I hI X
  let g' := g ≫ eInd.inv
  have hg' : Function.Injective (SmoothRep.hom g') :=
    (SmoothRep.hom_hom_injective eInd.symm).comp hg
  have hsub : P.obj.IsSubrepresentation
      ((kpNormalizedInduction (𝒢 r) (D r) hn ε (d.shape.flatten d.cuspidalRefinement)).obj X).obj :=
    ⟨(SmoothRep.pullbackSymmIso k P.obj).inv ≫ (SmoothRep.pullbackFunctor k.symm).map g' ≫
      (SmoothRep.pullbackSymmIso k _).hom,
      (SmoothRep.hom_hom_injective (SmoothRep.pullbackSymmIso k _)).comp
        ((show Function.Injective (SmoothRep.hom ((SmoothRep.pullbackFunctor k.symm).map g'))
          from hg').comp (SmoothRep.hom_hom_injective (SmoothRep.pullbackSymmIso k P.obj).symm))⟩
  have hsizeC : ∀ k, (d.shape.flatten d.cuspidalRefinement).size k = d₀ := by
    intro k
    obtain ⟨q, rfl⟩ := (d.shape.flattenBlockEquiv d.cuspidalRefinement).surjective k
    rw [d.shape.flatten_size_flattenBlockEquiv d.cuspidalRefinement q]
    exact hrank q.1
  exact IsKPWeakCuspidalSupport.eq_of_size_eq hn hA K H c D ε hfac hd _ hC hsizeC P hPirr
    (hmap r hr _) ω d.cuspidalFactors d.cuspidalFamily_isIrreducible X hX
    (kpMetaplecticTensor_quasicuspidal (hτ := hX)
      (hFactors := d.cuspidalFamily_isKPQuasicuspidal)) hsub hS

set_option maxHeartbeats 8000000 in
/-- **The common last member lies in the support of every Jacquet tail.** Let `P` be the product
`Z(Δ₁) × ⋯ × Z(Δ_k)` of the socles of the `k` segments of an ordering `d` of rank `N * d₀` whose
segments have cuspidal rank `d₀` (so `N` is the total number of members of the segments) and all
end with a member of weak class `x`, and assume that `P` is irreducible. Let `σ` be an
irreducible subquotient of the normalized Jacquet module of `P` along a composition `(b, t)`
that is a metaplectic tensor product `(σ₁ ⊗ σ₂)_ω'` of irreducible representations. Then `x` belongs to every
weak cuspidal support of `σ₂`. -/
theorem KPMultisegmentOrdering.mem_of_isKPWeakCuspidalSupport_of_isSubquotient
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (𝒢 k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    {N d₀ : ℕ} (hd : 0 < d₀) (hN : 0 < N)
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε (N * d₀))
    (hrank : ∀ i, (d.segments i).val.rank = d₀)
    (x : KPWeakClass hn K H c D ε)
    (hx : d.HasCommonLastClass x)
    (ω : Subgroup.center (𝒢 (N * d₀)).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε)
    (hP : d.IsSocleProduct ω P)
    (hPirr : letI := (D (N * d₀)).topology; P.obj.IsIrreducible)
    {b t : ℕ} (hb : 0 < b) (ht : 0 < t) (h : b + t = N * d₀)
    (σ : KPGenuineLeviSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε
      (BlockShape.ofPair b t hb ht h))
    (hσ : letI := (D (N * d₀)).topology
      σ.obj.IsSubquotient
        ((kpNormalizedJacquet (𝒢 (N * d₀)) (D (N * d₀)) hn ε
          (BlockShape.ofPair b t hb ht h)).obj P).obj)
    (σ₁ : KPGenuineSmoothRep.{u, u} (𝒢 b) (D b).topology ε)
    (σ₂ : KPGenuineSmoothRep.{u, u} (𝒢 t) (D t).topology ε)
    (hσ₁ : letI := (D b).topology; σ₁.obj.IsIrreducible)
    (hσ₂ : letI := (D t).topology; σ₂.obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.ofPair b t hb ht h)
        (fun i => K ((BlockShape.ofPair b t hb ht h).size i)) H c)
      (𝒢 (N * d₀)) (MonoidHom.id (rootsOfUnity n F))
      ((BlockShape.ofPair b t hb ht h).leviEmbedding F))
    (ω' : Subgroup.center (𝒢 (N * d₀)).Extension →* ℂˣ)
    (hMTP : IsGenuineMetaplecticTensorProduct (BlockShape.ofPair b t hb ht h) n (𝒢 (N * d₀)) hn
      (D (N * d₀)) ε (fun i => K ((BlockShape.ofPair b t hb ht h).size i)) H c m hA
      (fun i => D ((BlockShape.ofPair b t hb ht h).size i)) Nat.zero_lt_two
      (blockPairFamily (T := fun k => KPGenuineSmoothRep.{u, u} (𝒢 k) (D k).topology ε)
        hb ht h σ₁ σ₂) ω' σ)
    {S : Multiset (KPWeakClass hn K H c D ε)}
    (hS : IsKPWeakCuspidalSupport hn hA K H c D ε σ₂ S) :
    x ∈ S := by
  classical
  let _ : TopologicalSpace (𝒢 (N * d₀)).Extension := (D (N * d₀)).topology
  have hr : 0 < N * d₀ := Nat.mul_pos hN hd
  -- A cuspidal refinement of `(b, t)` below `σ`.
  obtain ⟨S', X, hX, hXc, ⟨f, hf⟩, ι, hι⟩ :=
    exists_cuspidalRefinement_of_isSubquotient_kpNormalizedJacquet (𝒢 (N * d₀)) (D (N * d₀)) hn
      ε (BlockShape.ofPair b t hb ht h) P hPirr σ hMTP.1 hσ
  -- Factor data of `σ` along the refinement.
  have hMTP₂ := (isGenuineMetaplecticTensorProduct_iff_of_comparison
    (BlockShape.ofPair b t hb ht h) n (𝒢 (N * d₀)) hn (D (N * d₀)) ε _ H c m
    (hmap (N * d₀) hr (BlockShape.ofPair b t hb ht h)) hA _ Nat.zero_lt_two _ ω' σ).mp hMTP
  have hπ₂ : ∀ i, letI := (D ((BlockShape.ofPair b t hb ht h).size i)).topology
      (blockPairFamily (T := fun k => KPGenuineSmoothRep.{u, u} (𝒢 k) (D k).topology ε)
        hb ht h σ₁ σ₂ i).obj.IsIrreducible
    | ⟨0, _⟩ => hσ₁
    | ⟨1, _⟩ => hσ₂
    | ⟨k + 2, hk⟩ => absurd hk (by change ¬ k + 2 < 2; omega)
  have hS'pos : ∀ i, 0 < (S' i).length := fun i =>
    CuspidalSupport.length_pos_of_pos (S' i) ((BlockShape.ofPair b t hb ht h).positive i)
  have hC : 0 < ((BlockShape.ofPair b t hb ht h).flatten S').length :=
    CuspidalSupport.length_pos_of_pos _ hr
  have hdat := exists_kpNormalizedInduction_factorData_of_refinedCoveredInduction
    (BlockShape.ofPair b t hb ht h) S' K hn H c ε D
    (hmap (N * d₀) hr (BlockShape.ofPair b t hb ht h)) Nat.zero_lt_two
    (blockPairFamily (T := fun k => KPGenuineSmoothRep.{u, u} (𝒢 k) (D k).topology ε)
      hb ht h σ₁ σ₂) σ
    (fun i => hmap _ ((BlockShape.ofPair b t hb ht h).positive i) (S' i))
    (hmap (N * d₀) hr ((BlockShape.ofPair b t hb ht h).flatten S')) hS'pos hC
    (hcochain _ hr _) (fun i => hcochain _ _ (S' i)) (hcochain _ hr _) ω' hMTP₂ hπ₂
    (fun i => kpNormalizedJacquet_hasFiniteLength_of_isIrreducible _ (D _) hn ε (S' i) _
      (hπ₂ i))
    (fun i => leviPreimage_isAdmissible_of_isIrreducible _ (D _) hn (S' i))
    X hX (leviPreimage_isAdmissible_of_isIrreducible (𝒢 (N * d₀)) (D (N * d₀)) hn _ X.obj hX)
    hXc ι hι
  obtain ⟨α, hα, ω₀, hXα, hdata⟩ := hdat
  -- `P` embeds in the induction of `X`, so the classes of `α` are those of the members of `d`.
  have hf' : SmoothRep.hom f ≠ 0 := fun h0 => hf (by
    apply SmoothRep.hom_ext'
    rw [h0]
    rfl)
  have hsub := isSubrepresentation_kpNormalizedInduction_of_jacquet_hom (𝒢 (N * d₀))
    (D (N * d₀)) hn ε _ P hPirr X f hf'
  have hwP : IsKPWeakCuspidalSupport hn hA K H c D ε P
      (Multiset.map (fun k => kpWeakClassOf hn K H c D ε (α k) (hα k)) Finset.univ.val) :=
    ⟨_, hC, hmap (N * d₀) hr ((BlockShape.ofPair b t hb ht h).flatten S'), ω₀, α, hα, X, hXα,
      hXc, hsub, rfl⟩
  have hPS := d.isKPWeakCuspidalSupport_eq_of_isSocleProduct hfac hskew hrad hdiag hmap hcochain
    hr hd hrank ω P hP hPirr hwP
  have hCd : ∀ k, ((BlockShape.ofPair b t hb ht h).flatten S').size k = d₀ := by
    intro k
    have hmem : kpWeakClassOf hn K H c D ε (α k) (hα k) ∈
        Multiset.map (fun q => kpWeakClassOf hn K H c D ε (d.cuspidalFactors q)
          (d.cuspidalFamily_isIrreducible q)) Finset.univ.val := by
      rw [← hPS]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val k)
    obtain ⟨q, -, hq⟩ := Multiset.mem_map.mp hmem
    have h1 : d.cuspidalShape.size q = ((BlockShape.ofPair b t hb ht h).flatten S').size k :=
      congrArg Sigma.fst hq
    rw [← h1]
    exact hrank (d.cuspidalIndex q).1
  -- The last member of `α` has class `x`, and it lies in the second block.
  have hαq : ∀ k, letI := (D (((BlockShape.ofPair b t hb ht h).flatten S').size k)).topology
      IsKPQuasicuspidal (𝒢 (((BlockShape.ofPair b t hb ht h).flatten S').size k))
        (D (((BlockShape.ofPair b t hb ht h).flatten S').size k)) hn (α k).obj.representation :=
    fun k => isKPQuasicuspidal_factor_of_kpMetaplecticTensor hn _ (𝒢 (N * d₀)) (D (N * d₀)) _ H c
      _ (fun k => D (((BlockShape.ofPair b t hb ht h).flatten S').size k)) ε hA hC α ω₀ X hXα hXc
      k (hα k)
  have hlast := d.getLast?_eq_of_kpNormalizedJacquet_hom hfac hskew hrad hdiag hmap hcochain hd hN
    hrank x hx ω P hP _ hC hCd _ ω₀ α hα hαq X hXα f hf
  obtain ⟨j, hj⟩ := exists_second_block_of_getLast?_ofFn hb ht h S'
    (fun k => kpWeakClassOf hn K H c D ε (α k) (hα k)) hlast
  -- The second block gives a weak cuspidal support of `σ₂` with blocks of size `d₀`.
  obtain ⟨ω₂, Z, hZ, hZc, hZsub⟩ := hdata (Fin.last 1)
  have hsize : ∀ l, (S' (Fin.last 1)).size l = d₀ := fun l =>
    ((BlockShape.ofPair b t hb ht h).flatten_size_flattenBlockEquiv S' ⟨Fin.last 1, l⟩).symm.trans
      (hCd _)
  have hSeq := IsKPWeakCuspidalSupport.eq_of_size_eq hn hA K H c D ε hfac hd (S' (Fin.last 1))
    (hS'pos _) hsize _ hσ₂ _ ω₂ _ (isIrreducible_nestedRankRep _ S' K H c ε D α hα _) Z hZ hZc
    hZsub hS
  rw [hSeq]
  refine Multiset.mem_map.mpr ⟨j, Finset.mem_univ_val j, ?_⟩
  rw [← hj]
  exact (kpWeakClassOf_congr ((BlockShape.ofPair b t hb ht h).flatten_size_flattenBlockEquiv S'
    ⟨Fin.last 1, j⟩) (nestedRankRep_heq _ S' K H c ε D α _ j).symm _ _).symm

set_option maxHeartbeats 4000000 in
/-- **The tail condition for a group of segments with a common last member.** Let `P` be the
product `Z(Δ₁) × ⋯ × Z(Δ_k)` of the socles of the `k` segments of an ordering `d` of rank
`N * d₀` whose segments have cuspidal rank `d₀` (so `N` is the total number of members of the
segments) and all end with a member of weak class `x`, and assume that `P` is irreducible. If
`x` does not belong to the multiset `T`, then `P` satisfies the tail condition of Kaplan, Lapid
and Zou, Lemma 5.8, against `T`. -/
theorem KPMultisegmentOrdering.kpJacquetTailAvoids_of_isSocleProduct
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (𝒢 k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    {N d₀ : ℕ} (hd : 0 < d₀) (hN : 0 < N)
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε (N * d₀))
    (hrank : ∀ i, (d.segments i).val.rank = d₀)
    (x : KPWeakClass hn K H c D ε)
    (hx : d.HasCommonLastClass x)
    (ω : Subgroup.center (𝒢 (N * d₀)).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε)
    (hP : d.IsSocleProduct ω P)
    (hPirr : letI := (D (N * d₀)).topology; P.obj.IsIrreducible)
    {T : Multiset (KPWeakClass hn K H c D ε)} (hxT : x ∉ T) :
    KPJacquetTailAvoids hn hA K H c D ε P T := by
  refine ⟨fun S hS hST => ?_,
    fun b t hb ht h σ hσ σ₁ σ₂ hσ₁ hσ₂ m ω' hMTP S hS hST => hxT (Multiset.mem_of_le hST
      (d.mem_of_isKPWeakCuspidalSupport_of_isSubquotient hfac hskew hrad hdiag hmap hcochain hd
        hN hrank x hx ω P hP hPirr hb ht h σ hσ σ₁ σ₂ hσ₁ hσ₂ m ω' hMTP hS))⟩
  have hr : 0 < N * d₀ := Nat.mul_pos hN hd
  have hlen : 0 < d.length := CuspidalSupport.length_pos_of_pos d.shape hr
  have hSeq := d.isKPWeakCuspidalSupport_eq_of_isSocleProduct hfac hskew hrad hdiag hmap
    hcochain hr hd hrank ω P hP hPirr hS
  apply hxT
  apply Multiset.mem_of_le hST
  rw [hSeq, Fin.univ_val_map, Multiset.mem_coe]
  change x ∈ d.cuspidalWord
  rw [d.cuspidalWord_eq_flatten, List.mem_flatten]
  refine ⟨(d.segments ⟨0, hlen⟩).weakWord, List.mem_ofFn.mpr ⟨⟨0, hlen⟩, rfl⟩, ?_⟩
  rw [← hx ⟨0, hlen⟩]
  exact List.mem_of_getLast? (KPCuspidalSegment.weakWord_getLast? _)

end Family

end Langlands.KazhdanPatterson
