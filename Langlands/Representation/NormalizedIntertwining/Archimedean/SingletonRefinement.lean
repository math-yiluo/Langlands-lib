import Langlands.Representation.NormalizedIntertwining.Archimedean.WeylRadicalTransport
import Langlands.Group.GL.TriangularParabolic
import Langlands.Representation.Geometric.WeylMinimalRepresentativeProof
import Langlands.Group.GL.BlockScalarRadicalMeasure

/-! # Block radical coordinates read in singleton coordinates -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear MeasureTheory BlockShape

variable {N : ℕ} {F : Type} [RCLike F]

/-- The singleton pattern of a pattern `P` of the blocks of `A`: the entries `(p, q)` lying in
an upper block `(i, j) ∈ P` of `A`. -/
def liftPattern (A : BlockShape N) (P : A.UpperPair → Prop) (pq : (singletons N).UpperPair) :
    Prop :=
  ∃ h : (A.indexEquiv.symm pq.val.1).1 < (A.indexEquiv.symm pq.val.2).1,
    P ⟨((A.indexEquiv.symm pq.val.1).1, (A.indexEquiv.symm pq.val.2).1), h⟩

instance (A : BlockShape N) (P : A.UpperPair → Prop) : DecidablePred (liftPattern A P) :=
  Classical.decPred _

/-- The pairs of block coordinates in the upper blocks of `P`. -/
def entryPairEquiv (A : BlockShape N) (P : A.UpperPair → Prop) :
    A.RadicalPatternEntries P ≃
      {x : A.Index × A.Index // ∃ h : x.1.1 < x.2.1, P ⟨(x.1.1, x.2.1), h⟩} where
  toFun := fun ⟨⟨⟨(i, j), hij⟩, hP⟩, (a, b)⟩ => ⟨(⟨i, a⟩, ⟨j, b⟩), hij, hP⟩
  invFun x := ⟨⟨⟨(x.val.1.1, x.val.2.1), x.property.1⟩, x.property.2⟩, (x.val.1.2, x.val.2.2)⟩
  left_inv := fun ⟨⟨⟨(_, _), _⟩, _⟩, (_, _)⟩ => rfl
  right_inv _ := rfl

private theorem lt_of_liftPattern (A : BlockShape N) (_P : A.UpperPair → Prop) (p q : Fin N)
    (h : (A.indexEquiv.symm p).1 < (A.indexEquiv.symm q).1) : p < q := by
  have := A.index_lt_index_of_block_lt h (A.indexEquiv.symm p).2 (A.indexEquiv.symm q).2
  have e (r : Fin N) : A.index (A.indexEquiv.symm r).1 (A.indexEquiv.symm r).2 = r := by
    change A.indexEquiv ⟨(A.indexEquiv.symm r).1, (A.indexEquiv.symm r).2⟩ = r
    rw [Sigma.eta, Equiv.apply_symm_apply]
  rwa [e, e] at this

/-- The singleton pairs in the lifted pattern. -/
def singletonPairEquiv (A : BlockShape N) (P : A.UpperPair → Prop) :
    (singletons N).RadicalPatternEntries (liftPattern A P) ≃
      {pq : Fin N × Fin N // ∃ h : (A.indexEquiv.symm pq.1).1 < (A.indexEquiv.symm pq.2).1,
        P ⟨((A.indexEquiv.symm pq.1).1, (A.indexEquiv.symm pq.2).1), h⟩} where
  toFun q := ⟨q.1.val.val, q.1.property⟩
  invFun pq := ⟨⟨⟨pq.val, lt_of_liftPattern A P pq.val.1 pq.val.2 pq.property.1⟩, pq.property⟩,
    (0, 0)⟩
  left_inv q := by
    obtain ⟨⟨⟨pq, hlt⟩, hP⟩, ⟨a, b⟩⟩ := q
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    subst ha hb
    rfl
  right_inv _ := rfl

/-- Block entries of a pattern of `A` correspond to singleton entries of the lifted pattern. -/
def liftEntryEquiv (A : BlockShape N) (P : A.UpperPair → Prop) :
    A.RadicalPatternEntries P ≃ (singletons N).RadicalPatternEntries (liftPattern A P) :=
  (entryPairEquiv A P).trans
    (((A.indexEquiv.prodCongr A.indexEquiv).subtypeEquiv fun x => by
      simp only [Equiv.prodCongr_apply, Prod.map, Equiv.symm_apply_apply]).trans
      (singletonPairEquiv A P).symm)

theorem liftEntryEquiv_apply (A : BlockShape N) (P : A.UpperPair → Prop) (i j : Fin A.length)
    (hij : i < j) (hP : P ⟨(i, j), hij⟩) (a : Fin (A.size i)) (b : Fin (A.size j)) :
    (liftEntryEquiv A P ⟨⟨⟨(i, j), hij⟩, hP⟩, (a, b)⟩).1.val.val = (A.index i a, A.index j b) := by
  rfl


theorem liftEntryEquiv_symm_apply (A : BlockShape N) (P : A.UpperPair → Prop) (i j : Fin A.length)
    (hij : i < j) (hP : P ⟨(i, j), hij⟩) (a : Fin (A.size i)) (b : Fin (A.size j))
    (q : (singletons N).RadicalPatternEntries (liftPattern A P))
    (hq : q.1.val.val = (A.index i a, A.index j b)) :
    (liftEntryEquiv A P).symm q = ⟨⟨⟨(i, j), hij⟩, hP⟩, (a, b)⟩ := by
  rw [Equiv.symm_apply_eq]
  obtain ⟨⟨⟨pq, hlt⟩, hl⟩, ⟨c, d⟩⟩ := q
  have hc : c = 0 := Subsingleton.elim _ _
  have hd : d = 0 := Subsingleton.elim _ _
  subst hc hd
  change pq = _ at hq
  subst hq
  rfl

/-- Entries of a singleton pattern point. -/
theorem singleton_scalarRadicalPattern_apply (Q : (singletons N).UpperPair → Prop)
    [DecidablePred Q] (y : (singletons N).RadicalPatternEntries Q → F) (p q : Fin N) :
    (scalarRadicalPattern (singletons N) Q y : Langlands.GeneralLinear N F) p q =
      if h : ∃ hpq : p < q, Q ⟨(p, q), hpq⟩ then y ⟨⟨⟨(p, q), h.1⟩, h.2⟩, (0, 0)⟩
      else if p = q then 1 else 0 := by
  have hp : (singletons N).index p 0 = p := singletons_index p 0
  have hq : (singletons N).index q 0 = q := singletons_index q 0
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · have h := (singletons N).radicalMatrix_apply_upper F
      (fun ij a b => if h : Q ij then y ⟨⟨ij, h⟩, (a, b)⟩ else 0) hpq 0 0
    rw [hp, hq] at h
    change (singletons N).radicalMatrix F _ p q = _
    rw [h, ite_eq_right hpq.ne]
    by_cases hQ : Q ⟨(p, q), hpq⟩
    · rw [dite_eq_left hQ, dite_eq_left ⟨hpq, hQ⟩]
    · rw [dite_eq_right hQ, dite_eq_right (fun h => hQ h.2)]
  · have h := (singletons N).radicalMatrix_apply_same F
      (fun ij a b => if h : Q ij then y ⟨⟨ij, h⟩, (a, b)⟩ else 0) p 0 0
    rw [hp] at h
    change (singletons N).radicalMatrix F _ p p = _
    rw [h, dite_eq_right (fun h => lt_irrefl p h.1)]
    simp
  · have h := (singletons N).radicalMatrix_apply_lower F
      (fun ij a b => if h : Q ij then y ⟨⟨ij, h⟩, (a, b)⟩ else 0) hqp 0 0
    rw [hp, hq] at h
    change (singletons N).radicalMatrix F _ p q = _
    rw [h, dite_eq_right (fun h => lt_asymm hqp h.1), ite_eq_right hqp.ne']

/-- **Block pattern points are singleton pattern points.** -/
theorem scalarRadicalPattern_eq_lift (A : BlockShape N) (P : A.UpperPair → Prop)
    [DecidablePred P] (x : A.RadicalPatternEntries P → F) :
    scalarRadicalPattern A P x =
      scalarRadicalPattern (singletons N) (liftPattern A P)
        (fun q => x ((liftEntryEquiv A P).symm q)) := by
  apply Units.ext
  ext p q
  rw [singleton_scalarRadicalPattern_apply]
  obtain ⟨⟨i, a⟩, rfl⟩ := A.indexEquiv.surjective p
  obtain ⟨⟨j, b⟩, rfl⟩ := A.indexEquiv.surjective q
  change A.radicalMatrix F _ (A.index i a) (A.index j b) = _
  have hix : ∀ (k : Fin A.length) (c : Fin (A.size k)), A.indexEquiv ⟨k, c⟩ = A.index k c :=
    fun _ _ => rfl
  simp only [hix]
  rcases lt_trichotomy i j with hij | rfl | hji
  · refine (A.radicalMatrix_apply_upper F _ hij a b).trans ?_
    have hlt := A.index_lt_index_of_block_lt hij a b
    have hsymm (k : Fin A.length) (c : Fin (A.size k)) :
        A.indexEquiv.symm (A.index k c) = ⟨k, c⟩ := A.indexEquiv.symm_apply_apply _
    by_cases hP : P ⟨(i, j), hij⟩
    · have hl : ∃ hpq : A.index i a < A.index j b,
          liftPattern A P ⟨(A.index i a, A.index j b), hpq⟩ := by
        refine ⟨hlt, ?_⟩
        simp only [liftPattern, hsymm]
        exact ⟨hij, hP⟩
      change (if h : P ⟨(i, j), hij⟩ then x ⟨⟨⟨(i, j), hij⟩, h⟩, (a, b)⟩ else 0) = _
      rw [dite_eq_left hP, dite_eq_left hl]
      congr 1
      exact (liftEntryEquiv_symm_apply A P i j hij hP a b _ rfl).symm
    · have hl : ¬ ∃ hpq : A.index i a < A.index j b,
          liftPattern A P ⟨(A.index i a, A.index j b), hpq⟩ := by
        rintro ⟨_, h⟩
        simp only [liftPattern, hsymm] at h
        exact hP h.2
      change (if h : P ⟨(i, j), hij⟩ then x ⟨⟨⟨(i, j), hij⟩, h⟩, (a, b)⟩ else 0) = _
      rw [dite_eq_right hP, dite_eq_right hl, ite_eq_right hlt.ne]
  · refine (A.radicalMatrix_apply_same F _ i a b).trans ?_
    have hsymm (c : Fin (A.size i)) : A.indexEquiv.symm (A.index i c) = ⟨i, c⟩ :=
      A.indexEquiv.symm_apply_apply _
    have hl : ¬ ∃ hpq : A.index i a < A.index i b,
        liftPattern A P ⟨(A.index i a, A.index i b), hpq⟩ := by
      rintro ⟨_, h⟩
      simp only [liftPattern, hsymm] at h
      exact lt_irrefl i h.1
    rw [dite_eq_right hl]
    simp only [(Geometric.index_strictMono A i).injective.eq_iff]
  · refine (A.radicalMatrix_apply_lower F _ hji a b).trans ?_
    have hlt := A.index_lt_index_of_block_lt hji b a
    rw [dite_eq_right (fun h => lt_asymm hlt h.1), ite_eq_right hlt.ne']


/-! ### The block diagonal unipotent part -/

/-- The singleton pattern of the entries inside the diagonal blocks of `A`. -/
abbrev sameBlockPattern (A : BlockShape N) (pq : (singletons N).UpperPair) : Prop :=
  ¬ liftPattern A (fun _ => True) pq


/-- Entries of the upper unitriangular groups of the blocks of `A`. -/
abbrev BlockUnipotentEntries (A : BlockShape N) :=
  Σ i : Fin A.length, (singletons (A.size i)).RadicalPatternEntries (fun _ => True)

theorem sameBlockPattern_index (A : BlockShape N) (i : Fin A.length) (a b : Fin (A.size i))
    (h : A.index i a < A.index i b) :
    sameBlockPattern A ⟨(A.index i a, A.index i b), h⟩ := by
  rintro ⟨hlt, -⟩
  have e (c : Fin (A.size i)) : A.indexEquiv.symm (A.index i c) = ⟨i, c⟩ :=
    A.indexEquiv.symm_apply_apply _
  simp only [e] at hlt
  exact lt_irrefl i hlt

/-- The entry `(a, b)` of block `i` as a singleton entry of `A`'s coordinates. -/
def blockEntryToSingleton (A : BlockShape N) :
    BlockUnipotentEntries A → (singletons N).RadicalPatternEntries (sameBlockPattern A) :=
  fun q => ⟨⟨⟨(A.index q.1 q.2.1.val.val.1, A.index q.1 q.2.1.val.val.2),
      (Geometric.index_strictMono A q.1) q.2.1.val.property⟩,
    sameBlockPattern_index A q.1 _ _ _⟩, (0, 0)⟩

theorem blockEntryToSingleton_bijective (A : BlockShape N) :
    Function.Bijective (blockEntryToSingleton A) := by
  constructor
  · rintro ⟨i, ⟨⟨⟨⟨a, b⟩, hab⟩, _⟩, ⟨c, d⟩⟩⟩ ⟨i', ⟨⟨⟨⟨a', b'⟩, hab'⟩, _⟩, ⟨c', d'⟩⟩⟩ h
    have h1 := congrArg (fun q => q.1.val.val) h
    simp only [blockEntryToSingleton, Prod.mk.injEq] at h1
    obtain ⟨ha, hb⟩ := h1
    have ha' := A.indexEquiv.injective ha
    have hb' := A.indexEquiv.injective hb
    obtain rfl : i = i' := congrArg Sigma.fst ha'
    obtain rfl : a = a' := eq_of_heq (Sigma.mk.inj_iff.mp ha').2
    obtain rfl : b = b' := eq_of_heq (Sigma.mk.inj_iff.mp hb').2
    have hc : c = c' := Subsingleton.elim _ _
    have hd : d = d' := Subsingleton.elim _ _
    subst hc hd
    rfl
  · rintro ⟨⟨⟨⟨p, q⟩, hpq⟩, hsame⟩, ⟨c, d⟩⟩
    obtain ⟨⟨i, a⟩, rfl⟩ := A.indexEquiv.surjective p
    obtain ⟨⟨j, b⟩, rfl⟩ := A.indexEquiv.surjective q
    have e (k : Fin A.length) (x : Fin (A.size k)) : A.indexEquiv.symm (A.indexEquiv ⟨k, x⟩) =
        ⟨k, x⟩ := A.indexEquiv.symm_apply_apply _
    have hij : i = j := by
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact (hsame ⟨by simpa only [e] using hlt, trivial⟩).elim
      · exact heq
      · have := A.index_lt_index_of_block_lt hgt b a
        exact (lt_asymm hpq this).elim
    subst hij
    have hab : a < b := (Geometric.index_strictMono A i).lt_iff_lt.mp hpq
    refine ⟨⟨i, ⟨⟨⟨(a, b), hab⟩, trivial⟩, (0, 0)⟩⟩, ?_⟩
    have hc : c = 0 := Subsingleton.elim _ _
    have hd : d = 0 := Subsingleton.elim _ _
    subst hc hd
    rfl

/-- Block-diagonal unitriangular entries and singleton entries inside the diagonal blocks. -/
noncomputable def blockEntryEquiv (A : BlockShape N) :
    BlockUnipotentEntries A ≃ (singletons N).RadicalPatternEntries (sameBlockPattern A) :=
  Equiv.ofBijective _ (blockEntryToSingleton_bijective A)

/-- The block-diagonal unitriangular element with the given block entries. -/
def blockUnipotent (A : BlockShape N) (z : BlockUnipotentEntries A → F) : A.Levi F :=
  fun i => scalarRadicalPattern (singletons (A.size i)) (fun _ => True)
    (fun q => z ⟨i, q⟩)

/-- **The block-diagonal unipotent part in singleton coordinates.** -/
theorem leviEmbedding_blockUnipotent (A : BlockShape N) (z : BlockUnipotentEntries A → F) :
    A.leviEmbedding F (blockUnipotent A z) =
      scalarRadicalPattern (singletons N) (sameBlockPattern A)
        (fun q => z ((blockEntryEquiv A).symm q)) := by
  apply Units.ext
  ext p q
  rw [singleton_scalarRadicalPattern_apply]
  obtain ⟨⟨i, a⟩, rfl⟩ := A.indexEquiv.surjective p
  obtain ⟨⟨j, b⟩, rfl⟩ := A.indexEquiv.surjective q
  have hix : ∀ (k : Fin A.length) (c : Fin (A.size k)), A.indexEquiv ⟨k, c⟩ = A.index k c :=
    fun _ _ => rfl
  simp only [hix]
  by_cases hij : i = j
  · subst hij
    rw [A.leviEmbedding_apply_same F (blockUnipotent A z) i a b]
    simp only [blockUnipotent]
    rw [singleton_scalarRadicalPattern_apply]
    by_cases hab : a < b
    · have hlt : A.index i a < A.index i b := (Geometric.index_strictMono A i) hab
      have hP : ∃ hpq : A.index i a < A.index i b,
          sameBlockPattern A ⟨(A.index i a, A.index i b), hpq⟩ :=
        ⟨hlt, sameBlockPattern_index A i a b hlt⟩
      rw [dite_eq_left ⟨hab, trivial⟩, dite_eq_left hP]
      congr 1
      rw [Equiv.eq_symm_apply]
      rfl
    · have hlt : ¬ A.index i a < A.index i b := fun h =>
        hab ((Geometric.index_strictMono A i).lt_iff_lt.mp h)
      rw [dite_eq_right (fun h => hab h.1), dite_eq_right (fun h => hlt h.1)]
      simp only [(Geometric.index_strictMono A i).injective.eq_iff]
  · rw [A.leviEmbedding_apply_ne F (blockUnipotent A z) a b hij]
    have hne : A.index i a ≠ A.index j b := fun h =>
      hij (congrArg Sigma.fst (A.indexEquiv.injective h))
    have hP : ¬ ∃ hpq : A.index i a < A.index j b,
        sameBlockPattern A ⟨(A.index i a, A.index j b), hpq⟩ := by
      rintro ⟨hpq, hs⟩
      apply hs
      have e (k : Fin A.length) (x : Fin (A.size k)) : A.indexEquiv.symm (A.index k x) =
          ⟨k, x⟩ := A.indexEquiv.symm_apply_apply _
      refine ⟨?_, trivial⟩
      simp only [e]
      rcases lt_or_gt_of_ne hij with h | h
      · exact h
      · exact (lt_asymm hpq (A.index_lt_index_of_block_lt h b a)).elim
    rw [dite_eq_right hP, ite_eq_right hne]


/-! ### The unipotent radical of the Borel subgroup as a product -/

section Measure

variable [MeasurableSpace F] [BorelSpace F]

/-- **Block-diagonal times block-radical coordinates of the upper unitriangular group.** The
product of the block-diagonal unitriangular element with entries `z` and the radical element of
`A` with entries `x` pushes the product of scalar Haar measures to the singleton coordinate
measure of the upper unitriangular group. -/
theorem map_blockUnipotent_mul_radical (A : BlockShape N) (μ : Measure F) [μ.IsAddHaarMeasure] :
    letI : MeasurableSpace (Langlands.GeneralLinear N F) := borel _
    ((Measure.pi fun _ : BlockUnipotentEntries A => μ).prod
        (Measure.pi fun _ : A.RadicalPatternEntries (fun _ => True) => μ)).map
      (fun p => A.leviEmbedding F (blockUnipotent A p.1) *
        scalarRadicalPattern A (fun _ => True) p.2) =
      ((singletons N).radicalEntryMeasure F μ).map
        (fun u => (u.val.val : Langlands.GeneralLinear N F)) := by
  let : MeasurableSpace (Langlands.GeneralLinear N F) := borel _
  have : BorelSpace (Langlands.GeneralLinear N F) := ⟨rfl⟩
  let S := singletons N
  let P := liftPattern A (fun _ => True)
  have hmp := S.measurePreserving_radicalEntryPattern_mul F P true μ
  let e₁ := MeasurableEquiv.piCongrLeft (fun _ => F) (liftEntryEquiv A (fun _ => True))
  let e₂ := MeasurableEquiv.piCongrLeft (fun _ => F) (blockEntryEquiv A)
  have h₁ : MeasurePreserving e₁ (Measure.pi fun _ : A.RadicalPatternEntries (fun _ => True) => μ)
      (Measure.pi fun _ : S.RadicalPatternEntries P => μ) :=
    measurePreserving_piCongrLeft (fun _ => μ) _
  have h₂ : MeasurePreserving e₂ (Measure.pi fun _ : BlockUnipotentEntries A => μ)
      (Measure.pi fun _ : S.RadicalPatternEntries (fun ij => ¬P ij) => μ) :=
    measurePreserving_piCongrLeft (fun _ => μ) _
  have hswap : MeasurePreserving (fun p : _ × _ => (e₁ p.2, e₂ p.1))
      ((Measure.pi fun _ : BlockUnipotentEntries A => μ).prod
        (Measure.pi fun _ : A.RadicalPatternEntries (fun _ => True) => μ))
      ((Measure.pi fun _ : S.RadicalPatternEntries P => μ).prod
        (Measure.pi fun _ : S.RadicalPatternEntries (fun ij => ¬P ij) => μ)) :=
    (h₁.prod h₂).comp (Measure.measurePreserving_swap)
  have hval : Measurable fun u : S.unipotentRadical F => (u.val.val : Langlands.GeneralLinear N F) :=
    (continuous_subtype_val.comp continuous_subtype_val).measurable
  have hcomp := (hmp.comp hswap).map_eq
  rw [← hcomp, Measure.map_map hval (hmp.comp hswap).measurable]
  congr 1
  funext p
  simp only [Function.comp_apply, Bool.cond_true]
  have he₁ : (e₁ p.2 : S.RadicalPatternEntries P → F) =
      fun q => p.2 ((liftEntryEquiv A (fun _ => True)).symm q) := by
    funext q
    obtain ⟨a, rfl⟩ := (liftEntryEquiv A (fun _ => True)).surjective q
    rw [Equiv.symm_apply_apply]
    exact Equiv.piCongrLeft_apply_apply (fun _ => F) _ p.2 a
  have he₂ : (e₂ p.1 : S.RadicalPatternEntries (fun ij => ¬P ij) → F) =
      fun q => p.1 ((blockEntryEquiv A).symm q) := by
    funext q
    obtain ⟨a, rfl⟩ := (blockEntryEquiv A).surjective q
    rw [Equiv.symm_apply_apply]
    exact Equiv.piCongrLeft_apply_apply (fun _ => F) _ p.1 a
  rw [leviEmbedding_blockUnipotent, scalarRadicalPattern_eq_lift A (fun _ => True) p.2,
    ← he₁, ← he₂, scalarRadicalPattern_eq_radicalPattern, scalarRadicalPattern_eq_radicalPattern]
  rfl

end Measure

end Langlands.NormalizedIntertwining.Archimedean
