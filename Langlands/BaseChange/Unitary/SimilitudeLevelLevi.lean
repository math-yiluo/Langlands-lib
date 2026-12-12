import Langlands.BaseChange.Unitary.SimilitudeRootSigns
import Langlands.BaseChange.Unitary.SimilitudeLeviDecomposition
import Langlands.Group.GL.BlockShapeLabels

/-! # The standard Levi subgroup of the absolute value of an antidominant character

See `SimilitudeLevelLevi.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open Langlands.Group.RelativeWeyl Langlands.GeneralLinear

/-! ### Weyl elements represented in a subgroup -/

namespace PrincipalSeries.BorelData.BorelEmbedding

universe u

variable {L G : Type u} [Group L] [TopologicalSpace L] [Group G] [TopologicalSpace G]
  {BL : BorelData L} {B : BorelData G} (e : BL.BorelEmbedding B)

/-- For an injective embedding, the class of a normalizer element in the image of the embedding
is the image of a Weyl element of `L`. -/
theorem mk_mem_range_weylMap (hinj : Function.Injective e.hom) (m : normalizer B.borel.M)
    {l : L} (hl : e.hom l = m) :
    (QuotientGroup.mk m : B.W) ∈ Set.range e.weylMap := by
  have hM (y : L) : y ∈ BL.borel.M ↔ e.hom y ∈ B.borel.M := by
    refine ⟨e.hom_mem_torus y, fun hy => ?_⟩
    obtain ⟨t, ht⟩ := e.exists_hom_eq _ hy
    rw [← hinj ht]
    exact t.2
  have hln : l ∈ normalizer BL.borel.M := by
    rw [Subgroup.mem_normalizer_iff]
    intro y
    rw [hM, hM, map_mul, map_mul, map_inv, hl]
    exact Subgroup.mem_normalizer_iff.mp m.2 _
  refine ⟨QuotientGroup.mk ⟨l, hln⟩, ?_⟩
  rw [e.weylMap_mk]
  congr 1
  exact Subtype.ext hl

end PrincipalSeries.BorelData.BorelEmbedding

/-! ### Refining a standard Levi shape by the level sets of a parameter -/

namespace StandardLeviShape

variable {n : ℕ} {D : UnramifiedUnitaryDatum n}

/-- The block of a coordinate in an optional standard Levi shape; without a shape all
coordinates lie in the block `0`. -/
def blockLabel (P : Option (StandardLeviShape D)) (w : D.W) (a : Fin n) : ℕ :=
  match P with
  | none => 0
  | some Q => (Q.blocks w).coordinateBlock a

theorem blockLabel_mono (P : Option (StandardLeviShape D)) (w : D.W) {a b : Fin n}
    (h : a ≤ b) : blockLabel P w a ≤ blockLabel P w b := by
  cases P with
  | none => exact le_rfl
  | some Q => exact Fin.le_def.mp ((Q.blocks w).coordinateBlock_mono h)

theorem blockLabel_bar_eq_iff (P : Option (StandardLeviShape D)) (w : D.W) (a b : Fin n) :
    blockLabel P (D.bar w) a = blockLabel P (D.bar w) b ↔
      blockLabel P w a.rev = blockLabel P w b.rev := by
  cases P with
  | none => exact Iff.rfl
  | some Q =>
    change ((Q.blocks (D.bar w)).coordinateBlock a : ℕ) = (Q.blocks (D.bar w)).coordinateBlock b ↔
      ((Q.blocks w).coordinateBlock a.rev : ℕ) = (Q.blocks w).coordinateBlock b.rev
    rw [Fin.val_inj, Fin.val_inj, Q.reverseBlocks w]
    exact (Q.blocks w).coordinateBlock_reverse_eq_iff a b

/-- A real parameter of the coordinates that changes sign under conjugation and is
non-increasing along each block of the optional shape. -/
structure IsLevelParameter (P : Option (StandardLeviShape D)) (lam : D.W × Fin n → ℝ) :
    Prop where
  bar_rev : ∀ w a, lam (D.bar w, a.rev) = -lam (w, a)
  antitone : ∀ w (a b : Fin n), a ≤ b → blockLabel P w a = blockLabel P w b →
    lam (w, b) ≤ lam (w, a)

/-- The label of a coordinate: its block in the optional shape and its parameter. -/
def levelLabel (P : Option (StandardLeviShape D)) (lam : D.W × Fin n → ℝ) (w : D.W)
    (a : Fin n) : ℕ × ℝ :=
  (blockLabel P w a, lam (w, a))

variable {P : Option (StandardLeviShape D)} {lam : D.W × Fin n → ℝ}

theorem levelLabel_convex (hlam : IsLevelParameter P lam) (w : D.W) (x y z : Fin n)
    (hxz : x ≤ z) (hzy : z ≤ y) (h : levelLabel P lam w x = levelLabel P lam w y) :
    levelLabel P lam w z = levelLabel P lam w x := by
  simp only [levelLabel, Prod.mk.injEq] at h ⊢
  have h1 := blockLabel_mono P w hxz
  have h2 := blockLabel_mono P w hzy
  have hb1 : blockLabel P w z = blockLabel P w x := by omega
  have hb2 : blockLabel P w y = blockLabel P w z := by omega
  have l1 := hlam.antitone w x z hxz hb1.symm
  have l2 := hlam.antitone w z y hzy hb2.symm
  exact ⟨hb1, le_antisymm l1 (h.2.trans_le l2)⟩

variable (P lam) in
/-- The standard Levi shape whose blocks in each factor are the runs of coordinates in one
block of the optional shape with one value of the parameter. -/
def levelShape (hlam : IsLevelParameter P lam) : StandardLeviShape D where
  blocks w := BlockShape.ofLabels (levelLabel P lam w)
  reverseBlocks w := by
    apply BlockShape.eq_of_coordinateBlock_iff
    intro x y
    rw [BlockShape.coordinateBlock_reverse_eq_iff,
      BlockShape.coordinateBlock_ofLabels_eq_iff _ (levelLabel_convex hlam _),
      BlockShape.coordinateBlock_ofLabels_eq_iff _ (levelLabel_convex hlam _)]
    simp only [levelLabel, Prod.mk.injEq]
    rw [blockLabel_bar_eq_iff]
    have hx : lam (D.bar w, x) = -lam (w, x.rev) := by
      simpa only [Fin.rev_rev] using hlam.bar_rev w x.rev
    have hy : lam (D.bar w, y) = -lam (w, y.rev) := by
      simpa only [Fin.rev_rev] using hlam.bar_rev w y.rev
    rw [hx, hy, neg_inj]

/-- Two coordinates share a block of the level shape exactly when they share a block of the
optional shape and have the same parameter. -/
theorem coordinateBlock_levelShape_eq_iff (hlam : IsLevelParameter P lam) (w : D.W)
    (a b : Fin n) :
    ((levelShape P lam hlam).blocks w).coordinateBlock a =
        ((levelShape P lam hlam).blocks w).coordinateBlock b ↔
      blockLabel P w a = blockLabel P w b ∧ lam (w, a) = lam (w, b) := by
  change (BlockShape.ofLabels (levelLabel P lam w)).coordinateBlock a =
      (BlockShape.ofLabels (levelLabel P lam w)).coordinateBlock b ↔ _
  rw [BlockShape.coordinateBlock_ofLabels_eq_iff _ (levelLabel_convex hlam w)]
  simp only [levelLabel, Prod.mk.injEq]

end StandardLeviShape

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

theorem isPositiveEntry_iff_blockLabel (P : Option (StandardLeviShape C.unitary))
    (e : C.unitary.W × Fin n × Fin n) :
    C.IsPositiveEntry P e ↔ e.2.1 < e.2.2 ∧
      StandardLeviShape.blockLabel P e.1 e.2.1 = StandardLeviShape.blockLabel P e.1 e.2.2 := by
  cases P with
  | none =>
    simp only [IsPositiveEntry, StandardLeviShape.blockLabel, reduceCtorEq, false_imp_iff,
      Option.mem_def, implies_true, and_true]
  | some Q =>
    simp only [IsPositiveEntry, StandardLeviShape.blockLabel, Option.mem_def, Option.some.injEq,
      forall_eq', Fin.val_inj]

/-- The level shape of an optional shape lies in that shape. -/
theorem standardLevi_levelShape_le (Q : StandardLeviShape C.unitary)
    {lam : C.unitary.W × Fin n → ℝ} (hlam : StandardLeviShape.IsLevelParameter (some Q) lam) :
    C.standardLevi (StandardLeviShape.levelShape (some Q) lam hlam) ≤ C.standardLevi Q := by
  intro g hg
  rw [C.mem_standardLevi_iff_offBlock_eq_zero] at hg ⊢
  intro w i j hij
  apply hg w i j
  rw [Ne, StandardLeviShape.coordinateBlock_levelShape_eq_iff]
  rintro ⟨h, -⟩
  exact hij (Fin.ext h)

section Chart

variable [IsTopologicalRing S] [T2Space S] [NeZero n] {G : Type*} [Group G] [TopologicalSpace G]

namespace MatrixChart

variable {C} {B : PrincipalSeries.BorelData G} (M : C.MatrixChart B)
  (Tc : PrincipalSeries.TorusCoordinates B) (R : PrincipalSeries.RootData Tc)
  {P : Option (StandardLeviShape C.unitary)}

/-- For an antidominant character, the absolute-value parameters of the positions form a level
parameter for the shape of the root data. -/
theorem isLevelParameter_lambda (hR : C.HasMatrixRootData Tc R M.incl P)
    (χ : B.UnramifiedCharacter) (hχ : R.IsAntidominant χ) :
    StandardLeviShape.IsLevelParameter P (M.lambda Tc χ) where
  bar_rev w a := M.lambda_indexConj Tc χ (w, a)
  antitone w a b hab hbl := by
    rcases hab.lt_or_eq with h | h
    · exact M.lambda_le_of_isPositiveEntry Tc R hR χ hχ (e := (w, a, b))
        ((C.isPositiveEntry_iff_blockLabel P (w, a, b)).mpr ⟨h, hbl⟩)
    · rw [h]

/-- A representative of a Weyl element stabilizing the absolute value of an antidominant
character lies in the level shape of the character. -/
theorem hom_out_mem_standardLevi_levelShape (hR : C.HasMatrixRootData Tc R M.incl P)
    (χ : B.UnramifiedCharacter) (hχ : R.IsAntidominant χ) {x : B.W}
    (hx : x ∈ χ.absoluteStabilizer)
    (hP : ∀ Q ∈ P, M.hom ((Quotient.out x : normalizer B.borel.M) : G) ∈ C.standardLevi Q) :
    M.hom ((Quotient.out x : normalizer B.borel.M) : G) ∈
      C.standardLevi (StandardLeviShape.levelShape P (M.lambda Tc χ)
        (M.isLevelParameter_lambda Tc R hR χ hχ)) := by
  refine mem_standardLevi_of_perm _ (M.toPi_out x) fun s j => ?_
  rw [StandardLeviShape.coordinateBlock_levelShape_eq_iff]
  refine ⟨?_, M.lambda_weylIndexPerm Tc R χ hx (s, j)⟩
  cases P with
  | none => rfl
  | some Q =>
    exact congrArg Fin.val
      (coordinateBlock_perm_of_mem_standardLevi Q (M.toPi_out x) (hP Q rfl) s j)

end MatrixChart

/-- The absolute-value stabilizer of an antidominant unramified character of the similitude
group consists of Weyl elements of the standard Levi subgroup of the level shape of the
character. -/
theorem absoluteStabilizer_subset_range_weylMap (h2 : IsUnit (2 : S))
    (Tc : PrincipalSeries.TorusCoordinates C.principalSeriesBorel)
    (R : PrincipalSeries.RootData Tc)
    (hR : C.HasMatrixRootData Tc R (C.fullMatrixChart h2).incl none)
    (χ : C.principalSeriesBorel.UnramifiedCharacter) (hχ : R.IsAntidominant χ) :
    χ.absoluteStabilizer ⊆ Set.range
      (C.principalSeriesBorel.restrictEmbedding
        (C.standardLevi (StandardLeviShape.levelShape none ((C.fullMatrixChart h2).lambda Tc χ)
          ((C.fullMatrixChart h2).isLevelParameter_lambda Tc R hR χ hχ)))
        (C.isClosed_standardLevi _) (C.torus_le_standardLevi _)).weylMap := by
  intro x hx
  have hmem := (C.fullMatrixChart h2).hom_out_mem_standardLevi_levelShape Tc R hR χ hχ hx
    (fun Q hQ => by cases hQ)
  rw [← QuotientGroup.out_eq' x]
  exact PrincipalSeries.BorelData.BorelEmbedding.mk_mem_range_weylMap _ Subtype.val_injective
    _ (l := ⟨_, hmem⟩) rfl

/-- The absolute-value stabilizer of an antidominant unramified character of a standard Levi
subgroup consists of Weyl elements of the standard Levi subgroup of the level shape of the
character. -/
theorem standardLevi_absoluteStabilizer_subset_range_weylMap (h2 : IsUnit (2 : S))
    (Q : StandardLeviShape C.unitary)
    (Tc : PrincipalSeries.TorusCoordinates (C.standardLeviPrincipalSeriesBorel Q))
    (R : PrincipalSeries.RootData Tc)
    (hR : C.HasMatrixRootData Tc R (C.leviMatrixChart h2 Q).incl (some Q))
    (χ : (C.standardLeviPrincipalSeriesBorel Q).UnramifiedCharacter)
    (hχ : R.IsAntidominant χ) {P' : StandardLeviShape C.unitary}
    (hP' : P' = StandardLeviShape.levelShape (some Q) ((C.leviMatrixChart h2 Q).lambda Tc χ)
      ((C.leviMatrixChart h2 Q).isLevelParameter_lambda Tc R hR χ hχ))
    (hle : C.standardLevi P' ≤ C.standardLevi Q) :
    χ.absoluteStabilizer ⊆ Set.range (C.standardLeviEmbedding hle).weylMap := by
  intro x hx
  have hmem : (((Quotient.out x : normalizer _) : C.standardLevi Q) : C.G) ∈ C.standardLevi P' :=
    hP' ▸ (C.leviMatrixChart h2 Q).hom_out_mem_standardLevi_levelShape Tc R hR χ hχ hx
    (fun Q' hQ' => by
      cases hQ'
      exact ((Quotient.out x : normalizer _) : C.standardLevi Q).2)
  rw [← QuotientGroup.out_eq' x]
  exact PrincipalSeries.BorelData.BorelEmbedding.mk_mem_range_weylMap _
    (Subgroup.inclusion_injective hle) _ (l := ⟨_, hmem⟩) rfl

end Chart

end SimilitudeModel

end Langlands.BaseChange.Unitary
