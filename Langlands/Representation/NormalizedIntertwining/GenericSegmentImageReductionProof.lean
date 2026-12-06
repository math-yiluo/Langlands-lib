import Langlands.Representation.NormalizedIntertwining.GenericSegmentImageReduction
import Langlands.Representation.NormalizedIntertwining.GenericSegmentImageHead
import Langlands.Representation.NormalizedIntertwining.GenericSegmentImageOrdering
import Langlands.Representation.NormalizedIntertwining.SegmentDiagramImage
import Langlands.Representation.Unramified.UnitaryPrincipalSeriesBlocks

/-!
# Reduction of the generic segment image

Group the repeated square-integrable factors into segments and identify the
product of their centered heads at the translated parameters.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 2000000 in
/-- The product of centered heads at the segment midpoints is irreducible and
identifies with induction of any heads at the translated parameters. -/
private theorem exists_centeredProduct (hL : LanglandsQuotientImageStatement.{uF, uV})
    (hI : SegmentHeadProductIrreducibleStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {r : ℕ} (C : BlockShape r) (δ : Blocks.{uF, max uF uV} F.canonicalTopologicalData C)
    (v : Fin C.length → ℝ)
    (hδ : ∀ l, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ l).representation ∧ IsUnitarizable (δ l).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (δ l).representation)
    (hvabs : ∀ l, |v l| < 1 / 2) (a : ℝ) (k : ℕ) :
    letI := F.canonicalTopologicalData.topology
    let T := F.canonicalTopologicalData
    let B := scaledShape C (k + 1) k.succ_pos
    let s : Fin C.length → ℝ := fun l => v l + a + (k : ℝ) / 2
    ∃ J : Blocks.{uF, max uF uV} T B,
      (∀ l, ∃ A, IsNormalizedValue F ψ ν
          (B := BlockShape.uniform (k + 1) (C.size l) (C.positive l))
          Fin.revPerm (fun _ => δ l) (fun j => (((k : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
        Nonempty (A.range.toRepresentation.Equiv (J l).representation)) ∧
      Representation.IsIrreducible (induced T B J (fun l => (s l : ℂ))).representation ∧
      ∀ J' : Blocks.{uF, max uF uV} T B,
        (∀ l, Classification.IsIrreducibleHead
          (T.twistedProductInduced (BlockShape.uniform (k + 1) (C.size l) (C.positive l))
            (fun _ => δ l) (fun j => v l + a + k - j)).representation (J' l).representation) →
        Nonempty ((induced T B J (fun l => (s l : ℂ))).representation.Equiv
          ((T.normalizedProductInductionFunctor B).obj J').representation) := by
  intro T B s
  let := T.topology
  choose J hJ hhead using fun l => exists_centeredSegmentHead (F := F)
    hL ψ ν (C.positive l) k (δ l) (hδ l)
  let Jv : Blocks.{uF, max uF uV} T B := fun l => T.segmentFactor (J l) (s l)
  have hJv (l : Fin C.length) : Classification.IsIrreducibleHead
      (T.twistedProductInduced (BlockShape.uniform (k + 1) (C.size l) (C.positive l))
        (fun _ => δ l) (fun j => v l + a + k - j)).representation
      (Jv l).representation := by
    let Cₗ := BlockShape.uniform (k + 1) (C.size l) (C.positive l)
    let δₗ : Blocks.{uF, max uF uV} T Cₗ := fun _ => δ l
    let u : Fin Cₗ.length → ℝ := fun j => (k : ℝ) / 2 - (j : ℕ)
    have hs : (fun j => s l + u j) = (fun j : Fin Cₗ.length => v l + a + k - j) := by
      funext j
      dsimp [s, u]
      ring
    have h := isIrreducibleHead_translate T Cₗ δₗ u (s l) (J l) (hhead l)
    exact (congrArg (fun z => Classification.IsIrreducibleHead
      (T.twistedProductInduced Cₗ δₗ z).representation (Jv l).representation) hs).mp h
  have hprod : induced T B J (fun l => (s l : ℂ)) =
      (T.normalizedProductInductionFunctor B).obj Jv := induced_ofReal T B J s
  refine ⟨J, hJ, ?_, ?_⟩
  · rw [hprod]
    exact hI p F r C δ v hδ hvabs a k Jv hJv
  · intro J' hJ'
    rw [hprod]
    let e (l : Fin C.length) : (Jv l).representation.Equiv (J' l).representation :=
      (Classical.choice (hJv l).nonempty_headEquiv).symm.trans
        (Classical.choice (hJ' l).nonempty_headEquiv)
    exact ⟨T.normalizedProductInducedEquiv B e⟩

private def HasNormalizedImage
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B C : BlockShape N} (σ : Equiv.Perm (Fin B.length))
    (D : Blocks.{uF, max uF uV} F.canonicalTopologicalData B) (t : Fin B.length → ℂ)
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData C) (s : Fin C.length → ℂ) : Prop :=
  letI := F.canonicalTopologicalData.topology
  let T := F.canonicalTopologicalData
  IsNormalizedHolomorphicAt F ψ ν σ D t ∧
    ∀ A, IsNormalizedValue F ψ ν σ D t A →
      Nonempty (A.range.toRepresentation.Equiv (induced T C J s).representation)

set_option maxHeartbeats 800000 in
/-- In decreasing parameter order, the full operator in the square-integrable
diagram is holomorphic as a family in all the block parameters. -/
private theorem segmentDiagram_holomorphic_image
    (hD : SquareIntegrableSegmentDiagramStatement.{uF, uV})
    (hT : TemperedHolomorphyStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {m : ℕ} (n k : Fin m → ℕ)
    (δ : letI := F.canonicalTopologicalData.topology
      ∀ l, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n l + 1) F.Carrier))
    (hδ : ∀ l, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ l).representation ∧ IsUnitarizable (δ l).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (δ l).representation)
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData (segmentBlockShape n k))
    (hJ : ∀ l, ∃ A, IsNormalizedValue F ψ ν
          (B := BlockShape.uniform (k l + 1) (n l + 1) (n l).succ_pos)
          Fin.revPerm (fun _ => δ l) (fun j => (((k l : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
        letI := F.canonicalTopologicalData.topology
        Nonempty (A.range.toRepresentation.Equiv (J l).representation))
    (σ w' : Equiv.Perm (Fin (∑ l, (k l + 1)))) (s : Fin m → ℂ) :
    letI := F.canonicalTopologicalData.topology
    let T := F.canonicalTopologicalData
    let S := segmentShape n k
    let D := permutedBlocks (B := S) w'⁻¹ (segmentBlocks T k δ)
    let t := permutedParameter (B := S) w'⁻¹ (segmentParameter k s)
    let τ := σ * segmentReversal k * w'
    Antitone (fun j => (t j).re) →
    (∀ (i : Fin m) (c d : Fin (k i + 1)), c < d →
      σ (segmentPosition k ⟨i, c⟩) < σ (segmentPosition k ⟨i, d⟩)) →
    (∀ i j : Fin m, i < j → -1 < (s i - s j).re) →
    Representation.IsIrreducible (induced T (segmentBlockShape n k) J s).representation →
    HasNormalizedImage ψ ν τ D t J s := by
  intro T S D t τ ht hb hc hprod
  let := T.topology
  have htemp (i : Fin S.length) :
      Representation.IsIrreducible (D i).representation ∧ (D i).IsAdmissible ∧
        T.IsTempered (D i).representation := by
    let l := ((segmentPosition k).symm (w' i)).1
    change Representation.IsIrreducible (δ l).representation ∧ (δ l).IsAdmissible ∧
      T.IsTempered (δ l).representation
    exact ⟨(hδ l).1, Classification.TwoFactorCommutativity.isAdmissible_of_isIrreducible
      F T (δ l).representation (δ l).isSmooth (hδ l).1,
      Unramified.isTempered_of_isSquareIntegrable F T (hδ l).2.2⟩
  have horder : ∀ ij ∈ permutationInversions S.length τ, 0 ≤ (t ij.1 - t ij.2).re := by
    intro ij hij
    unfold permutationInversions at hij
    have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2.1
    exact sub_nonneg.mpr (ht hlt.le)
  unfold TemperedHolomorphyStatement at hT
  have hTempered := @hT p ‹Fact p.Prime› F ψ ν _ (permutedShape S w'⁻¹) D htemp τ t
  have hhol := (hTempered horder).1
  unfold HasNormalizedImage
  refine ⟨hhol, ?_⟩
  have ha (i j : Fin S.length) (hij : i < j) : -1 < (t i - t j).re := by
    have h : 0 ≤ (t i - t j).re := sub_nonneg.mpr (ht hij.le)
    linarith
  have hDiagram := @segmentDiagram_image.{uF, uV} p ‹Fact p.Prime› F hD ψ ν m n k
    δ hδ J hJ σ w' s
  have hRange := hDiagram ha hb hc hprod
  with_reducible exact hRange

private theorem blockShape_heq {N M : ℕ} (h : N = M)
    {B : BlockShape N} {B' : BlockShape M} (hl : B.length = B'.length)
    (hs : ∀ i, B.size i = B'.size (Fin.cast hl i)) :
    HEq B B' := by
  subst M
  exact heq_of_eq (BlockShape.ext_of_size hl hs)

private theorem blocks_heq {T : F.TopologicalData} {N M : ℕ} (h : N = M)
    {B : BlockShape N} {B' : BlockShape M} (hB : HEq B B') (hl : B.length = B'.length)
    {D : Blocks.{uF, uV} T B} {D' : Blocks.{uF, uV} T B'}
    (hD : ∀ i, HEq (D i) (D' (Fin.cast hl i))) : HEq D D' := by
  subst M
  obtain rfl := eq_of_heq hB
  exact heq_of_eq (funext fun i => eq_of_heq (hD i))

private theorem finFunction_heq {N M : ℕ} (h : N = M) {α : Type*}
    {s : Fin N → α} {t : Fin M → α} (hst : ∀ i, s i = t (Fin.cast h i)) :
    HEq s t := by
  subst M
  exact heq_of_eq (funext hst)

private theorem finPermutation_heq {N M : ℕ} (h : N = M)
    {σ : Equiv.Perm (Fin N)} {τ : Equiv.Perm (Fin M)}
    (hστ : ∀ i, Fin.cast h (σ i) = τ (Fin.cast h i)) : HEq σ τ := by
  subst M
  exact heq_of_eq (Equiv.ext hστ)

set_option maxHeartbeats 800000 in
private theorem inducedImageAt_transport
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N M : ℕ} (h : N = M) {B C : BlockShape N} {B' C' : BlockShape M}
    {D : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {D' : Blocks.{uF, max uF uV} F.canonicalTopologicalData B'}
    {J : Blocks.{uF, max uF uV} F.canonicalTopologicalData C}
    {J' : Blocks.{uF, max uF uV} F.canonicalTopologicalData C'}
    {σ : Equiv.Perm (Fin B.length)} {σ' : Equiv.Perm (Fin B'.length)}
    {t : Fin B.length → ℂ} {t' : Fin B'.length → ℂ}
    {s : Fin C.length → ℂ} {s' : Fin C'.length → ℂ}
    (hB : HEq B B') (hD : HEq D D') (hσ : HEq σ σ') (ht : HEq t t')
    (hC : HEq C C') (hJ : HEq J J') (hs : HEq s s') :
    letI := F.canonicalTopologicalData.topology
    let T := F.canonicalTopologicalData
    Representation.IsIrreducible (induced T C J s).representation →
    (Representation.IsIrreducible (induced T C' J' s').representation →
      HasNormalizedImage ψ ν σ' D' t' J' s') →
    HasNormalizedImage ψ ν σ D t J s := by
  subst M
  obtain rfl := eq_of_heq hB
  obtain rfl := eq_of_heq hC
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hσ
  obtain rfl := eq_of_heq ht
  obtain rfl := eq_of_heq hJ
  obtain rfl := eq_of_heq hs
  exact fun hirr hI => hI hirr

set_option maxHeartbeats 1400000 in
/-- The diagram value for the flattened list, in the order of the repeated products. -/
private theorem flatUniform_image
    (hD : SquareIntegrableSegmentDiagramStatement.{uF, uV})
    (hI : SegmentHeadProductIrreducibleStatement.{uF, uV})
    (hT : TemperedHolomorphyStatement.{uF, uV})
    (hL : LanglandsQuotientImageStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {r : ℕ} (C : BlockShape r) (hr : 0 < r)
    (δ : Blocks.{uF, max uF uV} F.canonicalTopologicalData C)
    (v : Fin C.length → ℝ)
    (hδ : ∀ l, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ l).representation ∧ IsUnitarizable (δ l).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (δ l).representation)
    (hv : Antitone v) (hvabs : ∀ l, |v l| < 1 / 2) (a : ℝ) (k : ℕ) :
    letI := F.canonicalTopologicalData.topology
    let T := F.canonicalTopologicalData
    let B := BlockShape.uniform (k + 1) r hr
    let S : BlockRefinement B := fun _ => C
    let e := B.flattenBlockEquiv S
    let D := Parabolic.flattenedSmoothFamily F T B S (fun _ => δ)
    let τ := refinedPermutation B S Fin.revPerm
    let t : Fin (B.flatten S).length → ℂ := fun j =>
      let q := e.symm j
      ((a + k - (q.1 : ℕ) : ℝ) : ℂ) + (v q.2 : ℂ)
    IsNormalizedHolomorphicAt F ψ ν τ D t ∧
      ∀ (A : InducedMap T (B.flatten S) D t (permutedBlocks τ D) (permutedParameter τ t)),
        IsNormalizedValue F ψ ν τ D t A →
        Representation.IsIrreducible A.range.toRepresentation ∧
          ∀ J' : Blocks.{uF, max uF uV} T (scaledShape C (k + 1) k.succ_pos),
            (∀ l, Classification.IsIrreducibleHead
              (T.twistedProductInduced (BlockShape.uniform (k + 1) (C.size l) (C.positive l))
                (fun _ => δ l) (fun j => v l + a + k - j)).representation
              (J' l).representation) →
            Nonempty (A.range.toRepresentation.Equiv
              ((T.normalizedProductInductionFunctor (scaledShape C (k + 1) k.succ_pos)).obj
                J').representation) := by
  rcases C with ⟨m, size, pos, hsum⟩
  subst r
  obtain ⟨n, hn⟩ : ∃ n : Fin m → ℕ, size = fun l => n l + 1 := by
    refine ⟨fun l => size l - 1, funext fun l => ?_⟩
    exact (Nat.sub_add_cancel (pos l)).symm
  subst size
  intro T B S e D τ t
  let := T.topology
  let C : BlockShape (∑ l, (n l + 1)) := ⟨m, fun l => n l + 1, pos, rfl⟩
  let K : Fin m → ℕ := fun _ => k
  let w' := segmentTranspose m k
  let Bδ := permutedShape (segmentShape n K) w'⁻¹
  let Dδ : Blocks.{uF, max uF uV} T Bδ := permutedBlocks w'⁻¹ (segmentBlocks T K δ)
  let τδ := w'⁻¹ * segmentReversal K * w'
  let s : Fin m → ℂ := fun l => ((v l + a + (k : ℝ) / 2 : ℝ) : ℂ)
  let tδ := permutedParameter (B := segmentShape n K) w'⁻¹ (segmentParameter K s)
  have hrank : (k + 1) * (∑ l, (n l + 1)) = ∑ l, (K l + 1) * (n l + 1) :=
    Finset.mul_sum ..
  have hlen : (B.flatten S).length = Bδ.length := repeatedFlatten_length (k := k) C hr
  let cst := Fin.cast hlen
  have hpos (j : Fin (B.flatten S).length) :
      (segmentPosition K).symm (w' (cst j)) = ⟨(e.symm j).2, (e.symm j).1⟩ := by
    obtain ⟨⟨c, l⟩, rfl⟩ := e.surjective j
    rw [e.symm_apply_apply]
    have hc : cst (e ⟨c, l⟩) = copyPosition m k ⟨c, l⟩ :=
      cast_flattenBlockEquiv_repeated C hr c l
    rw [hc, segmentTranspose_copyPosition, Equiv.symm_apply_apply]
  have hflat : HEq (B.flatten S) Bδ := by
    refine blockShape_heq hrank (B := B.flatten S) (B' := Bδ) hlen fun j => ?_
    change n (e.symm j).2 + 1 = n ((segmentPosition K).symm (w' (cst j))).1 + 1
    rw [hpos j]
  have hblocks : HEq D Dδ := by
    refine blocks_heq (T := T) hrank hflat hlen (D := D) (D' := Dδ) fun j => ?_
    change HEq (δ (e.symm j).2) (δ ((segmentPosition K).symm (w' (cst j))).1)
    rw [hpos j]
  have hperm : HEq τ τδ :=
    finPermutation_heq hlen (σ := τ) (τ := τδ)
      fun j => (segmentTranspose_conjugate (k := k) C hr j).symm
  have hparams (j : Fin (B.flatten S).length) : t j = tδ (cst j) := by
    change ((a + k - ((e.symm j).1 : ℕ) : ℝ) : ℂ) + (v (e.symm j).2 : ℂ) =
      segmentParameter K s (w' (cst j))
    simp only [segmentParameter, hpos, K, s, ← Complex.ofReal_add]
    congr 1
    ring
  have htδ : Antitone (fun j => (tδ j).re) := by
    intro i j hij
    obtain ⟨i, rfl⟩ := (finCongr hlen).surjective i
    obtain ⟨j, rfl⟩ := (finCongr hlen).surjective j
    change (tδ (cst j)).re ≤ (tδ (cst i)).re
    rw [← hparams j, ← hparams i]
    have h := antitone_copyExponents (k := k) C hr a v hv hvabs (show i ≤ j from hij)
    change a + k - ((e.symm j).1 : ℕ) + v (e.symm j).2 ≤
      a + k - ((e.symm i).1 : ℕ) + v (e.symm i).2 at h
    simpa only [t, Complex.add_re, Complex.ofReal_re] using h
  have hb (l : Fin m) (c d : Fin (K l + 1)) (h : c < d) :
      w'⁻¹ (segmentPosition K ⟨l, c⟩) < w'⁻¹ (segmentPosition K ⟨l, d⟩) :=
    segmentTranspose_symm_increasing l h
  have hc (i j : Fin m) (_ : i < j) : -1 < (s i - s j).re := by
    have hi := (abs_lt.mp (hvabs i)).1
    have hj := (abs_lt.mp (hvabs j)).2
    simp only [s, Complex.sub_re, Complex.ofReal_re]
    linarith
  obtain ⟨J, hJ, hirr, hheads⟩ := exists_centeredProduct hL hI ψ ν C δ v hδ hvabs a k
  let H := scaledShape C (k + 1) k.succ_pos
  let Hδ := segmentBlockShape n K
  let Jδ : Blocks.{uF, max uF uV} T Hδ := fun l => J l
  have hH : HEq H Hδ := blockShape_heq hrank rfl fun _ => rfl
  have hHH : HEq J Jδ := blocks_heq hrank hH rfl (D := J) (D' := Jδ) fun _ => HEq.rfl
  have hDiagram := @segmentDiagram_holomorphic_image.{uF, uV} p ‹Fact p.Prime› F
    hD hT ψ ν m n K δ hδ Jδ hJ w'⁻¹ w' s
  have hSquare := hDiagram htδ hb hc
  have hTransport := inducedImageAt_transport.{uF, uV} ψ ν hrank
    (D := D) (D' := Dδ) (J := J) (J' := Jδ) (σ := τ) (σ' := τδ)
    (t := t) (t' := tδ)
    (s := fun l => ((v l + a + (k : ℝ) / 2 : ℝ) : ℂ)) (s' := s)
    hflat hblocks hperm (finFunction_heq hlen hparams) hH hHH HEq.rfl
  have hImage := hTransport hirr hSquare
  unfold HasNormalizedImage at hImage
  obtain ⟨hhol, hRange⟩ := hImage
  refine ⟨hhol, ?_⟩
  intro A hA
  with_reducible have hE := hRange A hA
  obtain ⟨E⟩ := hE
  with_reducible refine ⟨(Weil.IsomorphismInvariance.irreducible_iff E).mpr hirr, ?_⟩
  intro J' hJ'
  with_reducible have hE' := hheads J' hJ'
  obtain ⟨E'⟩ := hE'
  with_reducible_and_instances exact ⟨E.trans E'⟩

/-- A commuting square with equivalences on its vertical sides identifies the ranges. -/
private theorem nonempty_rangeEquiv_of_commuting
    {G : Type*} [Monoid G] {U U' W W' : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
    [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {ρ : Representation ℂ G U} {ρ' : Representation ℂ G U'}
    {σ : Representation ℂ G W} {σ' : Representation ℂ G W'}
    (A : ρ.IntertwiningMap σ) (A' : ρ'.IntertwiningMap σ')
    (src : ρ.Equiv ρ') (dst : σ.Equiv σ')
    (h : ∀ x, A' (src x) = dst (A x)) :
    Nonempty (A.range.toRepresentation.Equiv A'.range.toRepresentation) := by
  have hmem (z : A.range.toSubmodule) : dst (z : W) ∈ A'.range.toSubmodule := by
    obtain ⟨x, hx⟩ : ∃ x, A x = (z : W) := z.property
    exact ⟨src x, (h x).trans (congrArg dst hx)⟩
  let e : A.range.toRepresentation.IntertwiningMap A'.range.toRepresentation :=
    { toLinearMap := LinearMap.codRestrict A'.range.toSubmodule
        (dst.toLinearEquiv.toLinearMap.comp A.range.toSubmodule.subtype) hmem
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro z
        apply Subtype.ext
        exact Representation.IntertwiningMap.isIntertwining σ σ' dst.toIntertwiningMap g
          (z : W) }
  refine ⟨e.ofBijective ⟨?_, ?_⟩⟩
  · intro x y hxy
    exact Subtype.ext (dst.injective (congrArg Subtype.val hxy))
  · intro y
    obtain ⟨z, hz⟩ : ∃ z, A' z = (y : W') := y.property
    obtain ⟨x, rfl⟩ := src.surjective z
    exact ⟨⟨A x, ⟨x, rfl⟩⟩, Subtype.ext ((h x).symm.trans hz)⟩

set_option maxHeartbeats 800000 in
private theorem refinedIntertwining_range_equiv
    (hR : RefinedIntertwiningAtPointStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} (B : BlockShape N) (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (S : BlockRefinement B)
    (δ : ∀ i, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S i))
    (v : ∀ i, Fin (S i).length → ℝ)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (hδ : ∀ i j, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i j).representation ∧ (δ i j).IsAdmissible)
    (hIso : ∀ i, Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced (S i) (δ i) (v i)))
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ) :
    letI := F.canonicalTopologicalData.topology
    let T := F.canonicalTopologicalData
    let D := Parabolic.flattenedSmoothFamily F T B S δ
    let e := B.flattenBlockEquiv S
    let t : Fin (B.flatten S).length → ℂ := fun j => s (e.symm j).1 + (v _ (e.symm j).2 : ℂ)
    let τ := refinedPermutation B S σ
    IsNormalizedHolomorphicAt F ψ ν τ D t →
      IsNormalizedHolomorphicAt F ψ ν σ π s ∧
      ∀ (A : InducedMap T B π s (permutedBlocks σ π) (permutedParameter σ s)),
        IsNormalizedValue F ψ ν σ π s A →
        ∃ (A' : InducedMap T (B.flatten S) D t (permutedBlocks τ D) (permutedParameter τ t)),
          IsNormalizedValue F ψ ν τ D t A' ∧
            Nonempty (A.range.toRepresentation.Equiv A'.range.toRepresentation) := by
  intro T D e t τ hhol
  let := T.topology
  unfold RefinedIntertwiningAtPointStatement at hR
  have hRefine := @hR p ‹Fact p.Prime› F ψ ν N B π S δ v hπ hδ hIso σ s
  obtain ⟨hcoarse, hcomm⟩ := hRefine hhol
  obtain ⟨P, hP, hreg⟩ := hhol
  let A' := P.value t
  have hA' : IsNormalizedValue F ψ ν τ D t A' := ⟨P, hP, hreg, rfl⟩
  refine ⟨hcoarse, ?_⟩
  intro A hA
  obtain ⟨src, dst, hsq⟩ := hcomm A A' hA hA'
  exact ⟨A', hA', nonempty_rangeEquiv_of_commuting A A' src dst hsq⟩

set_option maxHeartbeats 800000 in
/-- Induction in stages carries the flattened image identification to the operator
for the repeated generic representation. -/
theorem genericSegmentImageReduction : GenericSegmentImageReductionStatement.{uF, uV} := by
  intro hD hI hT hL hR p hp F ψ ν n π hπ _ C δ v hδ hv hvabs hIso a k
  let T := F.canonicalTopologicalData
  let := T.topology
  let B := BlockShape.uniform (k + 1) (n + 1) n.succ_pos
  let S : BlockRefinement B := fun _ => C
  let s : Fin B.length → ℂ := fun j => ((a + k - j : ℝ) : ℂ)
  let πs : Blocks.{uF, max uF uV} T B := fun _ => π
  let δs (i : Fin B.length) : Blocks.{uF, max uF uV} T (S i) := δ
  let v' (i : Fin B.length) : Fin (S i).length → ℝ := v
  let D := Parabolic.flattenedSmoothFamily F T B S δs
  let e := B.flattenBlockEquiv S
  let t (j : Fin (B.flatten S).length) : ℂ := s (e.symm j).1 + (v' _ (e.symm j).2 : ℂ)
  let τ := refinedPermutation B S Fin.revPerm
  let CoarseMap := InducedMap T B πs s (permutedBlocks Fin.revPerm πs)
    (permutedParameter Fin.revPerm s)
  have hFlat := @flatUniform_image.{uF, uV} p hp F hD hI hT hL
    ψ ν (n + 1) C n.succ_pos δ v hδ hv hvabs a k
  obtain ⟨hflatHol, hflatRange⟩ := hFlat
  have hπs (i : Fin B.length) :
      Representation.IsIrreducible (πs i).representation ∧ (πs i).IsAdmissible :=
    ⟨hπ.1, hπ.2.1⟩
  have hδs (i : Fin B.length) (j : Fin (S i).length) :
      Representation.IsIrreducible (δs i j).representation ∧ (δs i j).IsAdmissible :=
    ⟨(hδ j).1, Classification.TwoFactorCommutativity.isAdmissible_of_isIrreducible
      F T (δ j).representation (δ j).isSmooth (hδ j).1⟩
  have hiso (i : Fin B.length) : Nonempty (πs i ≅ T.twistedProductInduced (S i) (δs i) (v' i)) :=
    hIso
  have hRefine := @refinedIntertwining_range_equiv.{uF, uV} p hp F hR
    ψ ν ((k + 1) * (n + 1)) B πs S δs v' hπs hδs hiso Fin.revPerm s
  change IsNormalizedHolomorphicAt F ψ ν (B := B.flatten S) τ D t at hflatHol
  change IsNormalizedHolomorphicAt F ψ ν (B := B.flatten S) τ D t → _ at hRefine
  obtain ⟨hhol, hvalues⟩ := hRefine hflatHol
  refine ⟨hhol, ?_⟩
  intro A hA
  change CoarseMap at A
  change IsNormalizedValue F ψ ν (B := B) Fin.revPerm πs s A at hA
  change ∀ (Ac : CoarseMap), IsNormalizedValue F ψ ν (B := B) Fin.revPerm πs s Ac → _
    at hvalues
  obtain ⟨A', hA', ⟨E⟩⟩ := hvalues A hA
  with_reducible have hImage := hflatRange A' hA'
  obtain ⟨hirr, hheads⟩ := hImage
  with_reducible refine ⟨(Weil.IsomorphismInvariance.irreducible_iff E).mpr hirr, ?_⟩
  intro J hJ
  change Blocks.{uF, max uF uV} T (scaledShape C (k + 1) k.succ_pos) at J
  with_reducible_and_instances have hE' := hheads J hJ
  obtain ⟨E'⟩ := hE'
  with_reducible_and_instances exact ⟨E.trans E'⟩

end Langlands.NormalizedIntertwining
