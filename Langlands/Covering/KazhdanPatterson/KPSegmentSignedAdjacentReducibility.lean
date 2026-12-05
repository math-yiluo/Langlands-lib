import Langlands.Covering.KazhdanPatterson.KPSegmentAdjacentReducibility
import Langlands.Covering.KazhdanPatterson.KPSegmentSignedSocle

/-!
# Reducibility of the adjacent relative inductions of a segment tensor, for a step of either sign

Let `Δ = [a, b]_ρ` be a segment whose base `ρ` is an irreducible quasicuspidal genuine
representation of the cover of `GL_r` with reducibility exponent `s₀`, and whose step is `s₀` or
`-s₀`. For a metaplectic tensor product `τ` of `(ρ ν_ρ ^ a, …, ρ ν_ρ ^ b)` on the covered Levi of
the uniform shape `(r, …, r)` and every `k` with `k + 1 < b - a + 1`, the relative induction of
`τ`, read on the covered standard Levi `M̃_I`, to the covered standard Levi `M̃_J` of the merge of
blocks `k` and `k + 1` is not irreducible.

For a positive step this is `KPSegment.adjacentInduction_not_isIrreducible`. The proof here is
the same with two changes: the two-block reducibility criterion is applied at `-s₀` when the
exponents of the adjacent members differ by `-s₀`, and the geometric eigenvalues of the lifted
block scalar powers come from a scalar of absolute value above one when the step is negative.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

section PairLevi

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} (hr : 0 < r) (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ k, CentralTwoCocycle (GeneralLinear k F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ k, LocalSplitData (projection ((K k).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (ρ : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c)) (D r).topology ε)

local notation "G" => fun k => CentralTwoCocycle.pointwiseMul (K k) (determinantTwist H c)

set_option maxHeartbeats 4000000 in
/-- For a metaplectic tensor `A` of `ρ ν ^ t` and `ρ ν ^ t'`, with `t' = t - s₀`, on the covered
Levi of the shape `(r, r)` of `GL_s`, where `s₀` is the reducibility exponent of `ρ`, the relative
induction of the pullback of `A` to a covered standard Levi `M̃_{I₂}` of that shape, to the covered
Levi `M̃_{J₂}` of the set of all simple roots, is not irreducible. -/
theorem kpPairLeviInduction_not_isIrreducible_of_sub
    (s₀ : ℝ) (hred : IsKPReducibilityExponent hn hA K H c D ε hr ρ s₀) (t t' : ℝ)
    (ht' : t' = t - s₀) {s : ℕ} (hs : r + r = s)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.ofPair r r hr hr hs)
        (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c) (G s)
      (MonoidHom.id (rootsOfUnity n F)) ((BlockShape.ofPair r r hr hr hs).leviEmbedding F))
    (ω : Subgroup.center (G s).Extension →* ℂˣ)
    (A : KPGenuineLeviSmoothRep.{u, u} (G s) (D s).topology ε (BlockShape.ofPair r r hr hr hs))
    (hAt : IsGenuineMetaplecticTensorProduct (BlockShape.ofPair r r hr hr hs) n (G s) hn (D s) ε
      (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c m hA
      (fun i => D ((BlockShape.ofPair r r hr hr hs).size i)) Nat.zero_lt_two
      (blockPairFamily (T := fun k => KPGenuineSmoothRep.{u, u} (G k) (D k).topology ε)
        hr hr hs (kpTwoBlockTwistMember K H c D ε ρ t)
        (kpTwoBlockTwistMember K H c D ε ρ t')) ω A)
    {I₂ J₂ : Finset (Fin (s - 1))} (hI₂J₂ : I₂ ⊆ J₂) (hJ₂ : J₂ = Finset.univ)
    (hB₂ : kpRootShape s I₂ = BlockShape.ofPair r r hr hr hs) :
    letI := (D s).topology
    ¬ ((kpLeviInduction (G s) (D s) hn hI₂J₂).obj
      (SmoothRep.pullback (kpShapeLeviEquiv (G s) (D s) I₂ hB₂) A.obj)).IsIrreducible := by
  rw [sub_eq_add_neg] at ht'
  subst hJ₂ ht'
  subst hs
  let : TopologicalSpace (G (r + r)).Extension := (D (r + r)).topology
  have hnot := (kpTwoBlockShiftedProduct_reducible_iff hr hn hA K H c D ε ρ s₀ hred t (-s₀) m ω
    A hAt).mpr (Or.inr rfl)
  intro hirr
  apply hnot
  have h1 := SmoothRep.isIrreducible_of_iso
    (kpNormalizedInductionShapeIso (G (r + r)) (D (r + r)) hn ε I₂ hB₂ A).symm hirr
  exact (CuspidalSupport.isIrreducible_comp_mulEquiv_iff _
    (kpWholeLeviEquiv (G (r + r)) (D (r + r))).toMulEquiv).mp h1

/-- For a metaplectic tensor `A` of `ρ ν ^ t` and `ρ ν ^ t'`, with `t' = t ± s₀`, on the covered
Levi of the shape `(r, r)` of `GL_s`, where `s₀` is the reducibility exponent of `ρ`, the relative
induction of the pullback of `A` to a covered standard Levi `M̃_{I₂}` of that shape, to the covered
Levi `M̃_{J₂}` of the set of all simple roots, is not irreducible. -/
theorem kpPairLeviInduction_not_isIrreducible_signed
    (s₀ : ℝ) (hred : IsKPReducibilityExponent hn hA K H c D ε hr ρ s₀) (t t' : ℝ)
    (ht' : t' = t + s₀ ∨ t' = t - s₀) {s : ℕ} (hs : r + r = s)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.ofPair r r hr hr hs)
        (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c) (G s)
      (MonoidHom.id (rootsOfUnity n F)) ((BlockShape.ofPair r r hr hr hs).leviEmbedding F))
    (ω : Subgroup.center (G s).Extension →* ℂˣ)
    (A : KPGenuineLeviSmoothRep.{u, u} (G s) (D s).topology ε (BlockShape.ofPair r r hr hr hs))
    (hAt : IsGenuineMetaplecticTensorProduct (BlockShape.ofPair r r hr hr hs) n (G s) hn (D s) ε
      (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c m hA
      (fun i => D ((BlockShape.ofPair r r hr hr hs).size i)) Nat.zero_lt_two
      (blockPairFamily (T := fun k => KPGenuineSmoothRep.{u, u} (G k) (D k).topology ε)
        hr hr hs (kpTwoBlockTwistMember K H c D ε ρ t)
        (kpTwoBlockTwistMember K H c D ε ρ t')) ω A)
    {I₂ J₂ : Finset (Fin (s - 1))} (hI₂J₂ : I₂ ⊆ J₂) (hJ₂ : J₂ = Finset.univ)
    (hB₂ : kpRootShape s I₂ = BlockShape.ofPair r r hr hr hs) :
    letI := (D s).topology
    ¬ ((kpLeviInduction (G s) (D s) hn hI₂J₂).obj
      (SmoothRep.pullback (kpShapeLeviEquiv (G s) (D s) I₂ hB₂) A.obj)).IsIrreducible := by
  rcases ht' with ht' | ht'
  · exact kpPairLeviInduction_not_isIrreducible hr hn hA K H c D ε ρ s₀ hred t t' ht' hs m ω A
      hAt hI₂J₂ hJ₂ hB₂
  · exact kpPairLeviInduction_not_isIrreducible_of_sub hr hn hA K H c D ε ρ s₀ hred t t' ht' hs m
      ω A hAt hI₂J₂ hJ₂ hB₂

end PairLevi

section PairInduction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option maxHeartbeats 4000000 in
/-- Let `Y` be a metaplectic tensor of `ρ ν ^ x` and `ρ ν ^ x'` on the covered Levi of `(r, r)`,
with `x' = x ± s₀` for the reducibility exponent `s₀` of the irreducible quasicuspidal `ρ`. If the
lifted block scalar powers of the two blocks act on `Y` by distinct scalars, then the first of
them, read in the whole cover of `GL_{r + r}`, acts by a single scalar on the
`Ũ_{I₂}`-coinvariants of some nonzero invariant subspace of the relative induction of the
pullback of `Y` to `M̃_{I₂}`. -/
theorem exists_pairInduction_coinvariant_scalar_signed {r s : ℕ} (hr : 0 < r) (hs : r + r = s)
    {I₂ : Finset (Fin (s - 1))} (hB₂ : kpRootShape s I₂ = BlockShape.ofPair r r hr hr hs)
    (m₂ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.ofPair r r hr hr hs)
        (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c) (G s)
      (MonoidHom.id (rootsOfUnity n F)) ((BlockShape.ofPair r r hr hr hs).leviEmbedding F))
    (ω₂ : Subgroup.center (G s).Extension →* ℂˣ)
    (ρ : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε)
    (hquasi : letI := (D r).topology; IsKPQuasicuspidal (G r) (D r) hn ρ.obj.representation)
    (s₀ : ℝ) (hexpo : IsKPReducibilityExponent hn hA K H c D ε hr ρ s₀) (x x' : ℝ)
    (hx' : x' = x + s₀ ∨ x' = x - s₀)
    (Y : letI := (D s).topology
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion (BlockShape.ofPair r r hr hr hs)
        (G s)) ε)
    (hY : IsGenuineMetaplecticTensorProduct (BlockShape.ofPair r r hr hr hs) n (G s) hn (D s) ε
      (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c m₂ hA
      (fun i => D ((BlockShape.ofPair r r hr hr hs).size i)) Nat.zero_lt_two
      (blockPairFamily (T := fun k => KPGenuineSmoothRep.{u, u} (G k) (D k).topology ε)
        hr hr hs (kpTwoBlockTwistMember K H c D ε ρ x)
        (kpTwoBlockTwistMember K H c D ε ρ x')) ω₂ Y)
    (a : Fˣ) (zs : Fin (BlockShape.ofPair r r hr hr hs).length → ℂ)
    (hzs : Function.Injective zs)
    (hzY : letI := (D s).topology; ∀ i (v : Y.obj),
      Y.obj.representation (coveredLeviBlockScalarPower (BlockShape.ofPair r r hr hr hs) (G s)
        (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c m₂ n i a) v = zs i • v)
    (z' : kpStandardLevi (G s) Finset.univ)
    (hz' : (z' : (G s).Extension) =
      coveredLeviBlockScalarPower (BlockShape.ofPair r r hr hr hs) (G s)
        (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c m₂ n ⟨0, Nat.zero_lt_two⟩ a) :
    letI := (D s).topology
    ∃ V : Subrepresentation ((kpLeviInduction (G s) (D s) hn (Finset.subset_univ I₂)).obj
        (SmoothRep.pullback (kpShapeLeviEquiv (G s) (D s) I₂ hB₂) Y.obj)).representation,
      V ≠ ⊥ ∧ ∃ c' : ℂ, ∀ w : V.toSubmodule,
        V.toRepresentation z' w - c' • w ∈
          Jacquet.Localization.relations V.toRepresentation
            ((kpStandardUnipotent (G s) (D s) hn I₂).subgroupOf
              (kpStandardLevi (G s) Finset.univ)) 1 := by
  let : TopologicalSpace (G s).Extension := (D s).topology
  have hredGL := kpPairLeviInduction_not_isIrreducible_signed hr hn hA K H c D ε ρ s₀ hexpo x x'
    hx' hs m₂ ω₂ Y hY (Finset.subset_univ I₂) rfl hB₂
  have hCus₂ := isKPStandardCuspidal_of_shape (G s) (D s) hn I₂ hB₂ Y.obj
    (kpMetaplecticTensor_quasicuspidal (hτ := hY) (hFactors := fun i => by
      rcases ofPair_index_cases hr hs i with rfl | rfl <;>
        exact IsKPQuasicuspidal.realPowerTwist (G r) (D r) hn _ hquasi _))
  exact kpPairInduction_exists_coinvariant_scalar hr (by omega) (G s) (D s) hn
    (Finset.subset_univ I₂) rfl _ hB₂ rfl (ofPair_size_eq hr hs)
    (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c m₂ Y.obj hY.1 hCus₂ hredGL n hA a
    zs hzs hzY ⟨0, Nat.zero_lt_two⟩ z' hz'

end PairInduction

section Segment

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "Iₛ" => BlockShape.leviRootSubsetEquiv Δ.degree Δ.shape
local notation "hBₛ" => kpRootShape_leviRootSubsetEquiv Δ.degree Δ.shape
local notation "eₛ" => kpShapeLeviEquiv (G Δ.degree) (D Δ.degree) Iₛ hBₛ
set_option quotPrecheck false
set_option hygiene false in
local notation "Xₛ" => (letI := (D Δ.degree).topology; SmoothRep.pullback eₛ τ.obj)

set_option maxHeartbeats 4000000 in
/-- For a segment with irreducible quasicuspidal base whose step is the reducibility exponent
`s₀` of the base or its negative `-s₀`, the relative induction of a segment tensor, read on the
uniform covered standard Levi, to the covered standard Levi of the merge of blocks `k` and
`k + 1` is not irreducible. The covers satisfy the torus law for a skew pairing whose radical is
the subgroup of `n`-th powers, and admit a block comparison for every block shape. -/
theorem KPSegment.adjacentInduction_not_isIrreducible_signed [NeZero n]
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (G k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, NormalizedTwoCocycle.MapData
      (blockLeviCocycle C (fun i => K (C.size i)) H c) (G s) (MonoidHom.id _)
      (C.leviEmbedding F))
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (hquasi : letI := (D Δ.rank).topology;
      IsKPQuasicuspidal (G Δ.rank) (D Δ.rank) hn Δ.base.obj.representation)
    (s₀ : ℝ) (hexpo : IsKPReducibilityExponent hn hA K H c D ε Δ.rank_pos Δ.base s₀)
    (hsign : Δ.exponent = s₀ ∨ Δ.exponent = -s₀)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c) (G Δ.degree)
      (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F))
    (ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ)
    (τ : letI := (D Δ.degree).topology;
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion Δ.shape (G Δ.degree)) ε)
    (hτ : IsGenuineMetaplecticTensorProduct Δ.shape n (G Δ.degree) hn (D Δ.degree) ε
      (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i)) Δ.length_pos
      Δ.factors ω τ)
    (k : ℕ) (hk : k + 1 < Δ.length) :
    letI := (D Δ.degree).topology
    ¬ ((kpLeviInduction (G Δ.degree) (D Δ.degree) hn
      (kpUniform_roots_subset_adjacentMerge Δ.rank_pos hk)).obj
        (SmoothRep.pullback eₛ τ.obj)).IsIrreducible := by
  classical
  suffices hmain : ∀ (J : Finset (Fin (Δ.degree - 1)))
      (_ : BlockShape.leviRootSubsetEquiv Δ.degree (Δ.shape.adjacentMerge k hk) = J)
      (hIJ : Iₛ ⊆ J), letI := (D Δ.degree).topology;
      ¬ ((kpLeviInduction (G Δ.degree) (D Δ.degree) hn hIJ).obj Xₛ).IsIrreducible by
    exact hmain _ rfl (kpUniform_roots_subset_adjacentMerge Δ.rank_pos hk)
  intro J hJdef hIJ
  let : TopologicalSpace (G Δ.degree).Extension := (D Δ.degree).topology
  let : IsTopologicalGroup (G Δ.degree).Extension := (D Δ.degree).isTopologicalGroup
  let : TopologicalSpace (G Δ.rank).Extension := (D Δ.rank).topology
  have hr := Δ.rank_pos
  have hn0 : n ≠ 0 := NeZero.ne n
  -- the merged shape, its pair slot and the refinement of the merged block
  have hC : Δ.shape.adjacentMerge k hk = kpRootShape Δ.degree J := by
    subst hJdef
    exact (kpRootShape_leviRootSubsetEquiv Δ.degree _).symm
  obtain ⟨j, hj, hs⟩ :=
    exists_adjacentMerge_pairSlot (t := Δ.length) (r := Δ.rank) Δ.rank_pos hk _ hC
  obtain ⟨S, hflat, hsingle, hSj⟩ := exists_adjacentMerge_pairRefinement (t := Δ.length)
    (r := Δ.rank) Δ.rank_pos hk _ hC j hj hs
  obtain ⟨I₂, hB₂⟩ : ∃ I₂ : Finset (Fin ((kpRootShape Δ.degree J).size j - 1)),
      kpRootShape _ I₂ = BlockShape.ofPair Δ.rank Δ.rank Δ.rank_pos Δ.rank_pos hs :=
    ⟨_, kpRootShape_leviRootSubsetEquiv _ _⟩
  have hI₂ : kpRootShape _ I₂ = S j := hB₂.trans hSj.symm
  have hI : kpRootShape Δ.degree Iₛ = (kpRootShape Δ.degree J).flatten S :=
    (kpRootShape_leviRootSubsetEquiv Δ.degree Δ.shape).trans hflat.symm
  have mp := hmap Δ.degree Δ.degree_pos (kpRootShape Δ.degree J)
  have m₂ := hmap ((kpRootShape Δ.degree J).size j) (by omega)
    (BlockShape.ofPair Δ.rank Δ.rank Δ.rank_pos Δ.rank_pos hs)
  let : TopologicalSpace (G ((kpRootShape Δ.degree J).size j)).Extension :=
    (D ((kpRootShape Δ.degree J).size j)).topology
  -- the inclusion of the covered Levi of `(r, r)` along the merged block
  obtain ⟨ι, hιcoe⟩ := exists_blockLeviInclusion (G Δ.degree) S hI
    (fun i => K ((kpRootShape Δ.degree J).size i)) H c mp j hI₂ hBₛ hB₂
  have hι₀ := fun x hx => (hιcoe _).trans
    (coveredLeviBlockInclusion_ofPair_zero (t := Δ.length) (r := Δ.rank) hn hA K H c Δ.rank_pos hk
      _ hC j hj hs mp m₂ m x hx)
  have hι₁ := fun x hx => (hιcoe _).trans
    (coveredLeviBlockInclusion_ofPair_one (t := Δ.length) (r := Δ.rank) hn hA K H c Δ.rank_pos hk
      _ hC j hj hs mp m₂ m x hx)
  -- a two-block tensor of the members `k` and `k + 1` embedded in `τ`
  have hπ : ∀ i : Fin Δ.shape.length, letI := (D (Δ.shape.size i)).topology
      (Δ.factors i).obj.IsIrreducible := fun i =>
    (kpRealPowerTwist_isIrreducible_iff (inl (G Δ.rank)) (projection (G Δ.rank))
      (D Δ.rank).continuous_projection (projection_inl (G Δ.rank)) ε _ Δ.base).mpr hbase
  have hab : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin Δ.shape.length) ≠ ⟨k + 1, hk⟩ := by
    intro h0
    exact Nat.succ_ne_self k (congrArg Fin.val h0).symm
  obtain ⟨ω₂, Y, hY, h, hinj, hh⟩ := exists_blockPairTensor_embedding (t := Δ.length)
    (r := Δ.rank) hn hA K H c D ε hskew hrad hdiag Δ.rank_pos Δ.length_pos hs m m₂ Δ.factors ω τ hτ
    _ _ hab (hπ _) (hπ _) ι hι₀ hι₁
  -- the scalars of the lifted block scalar powers
  have hstep : Δ.exponent ≠ 0 := by
    rcases hsign with h0 | h0 <;> rw [h0]
    · exact hexpo.1.ne'
    · exact neg_ne_zero.mpr hexpo.1.ne'
  obtain ⟨a, α, β, hα, hβ₀, hβ₁, hmember⟩ :=
    Δ.exists_geometric_scalarPower_eigenvalues_of_ne_zero n hn0 hA hstep hbase
  have hβinj : ∀ p q : ℕ, α * (β : ℂ) ^ p = α * (β : ℂ) ^ q → p = q := by
    intro p q hpq
    have h1 : (β : ℂ) ^ p = (β : ℂ) ^ q := mul_left_cancel₀ hα hpq
    have h2 : β ^ p = β ^ q := by exact_mod_cast h1
    exact pow_right_injective₀ hβ₀ hβ₁.ne h2
  have hτsc : ∀ (i' : Fin Δ.length) (v : τ.obj),
      τ.obj.representation (coveredLeviBlockScalarPower Δ.shape (G Δ.degree)
        (fun i => K (Δ.shape.size i)) H c m n i' a) v = (α * (β : ℂ) ^ i'.val) • v :=
    fun i' v => hτ.blockScalarPower_action Δ.shape n (G Δ.degree) hn (D Δ.degree) ε
      (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i)) Δ.length_pos
      i' a _ (hmember i'.val) v
  have hzY := pairBlockScalarPower_action (t := Δ.length) (r := Δ.rank) K H c Δ.rank_pos hk hs
    m m₂ ι hι₀ hι₁
    Y.obj.representation τ.obj.representation h hinj hh a (fun p => α * (β : ℂ) ^ p) hτsc
  have hzs : Function.Injective
      (fun i : Fin (BlockShape.ofPair Δ.rank Δ.rank Δ.rank_pos Δ.rank_pos hs).length =>
        α * (β : ℂ) ^ (k + i.val)) := fun i i' h0 => Fin.ext (by
    have := hβinj _ _ h0
    omega)
  -- a nonzero invariant subspace with a scalar Jacquet action of the first block scalar
  have hJ₂ : ∀ x, x ∈ kpStandardLevi (G ((kpRootShape Δ.degree J).size j))
      (Finset.univ : Finset (Fin ((kpRootShape Δ.degree J).size j - 1))) := by
    intro x
    rw [kpStandardLevi_univ]
    exact Subgroup.mem_top x
  obtain ⟨z', hz'⟩ : ∃ z' : kpStandardLevi (G ((kpRootShape Δ.degree J).size j)) Finset.univ,
      (z' : (G ((kpRootShape Δ.degree J).size j)).Extension) =
        coveredLeviBlockScalarPower (BlockShape.ofPair Δ.rank Δ.rank Δ.rank_pos Δ.rank_pos hs)
          (G ((kpRootShape Δ.degree J).size j))
          (fun i => K ((BlockShape.ofPair Δ.rank Δ.rank Δ.rank_pos Δ.rank_pos hs).size i)) H c
          m₂ n ⟨0, Nat.zero_lt_two⟩ a :=
    ⟨⟨_, hJ₂ _⟩, rfl⟩
  have hx' : Δ.exponent * ((Δ.start : ℝ) + ((k + 1 : ℕ) : ℝ)) =
        Δ.exponent * ((Δ.start : ℝ) + (k : ℝ)) + s₀ ∨
      Δ.exponent * ((Δ.start : ℝ) + ((k + 1 : ℕ) : ℝ)) =
        Δ.exponent * ((Δ.start : ℝ) + (k : ℝ)) - s₀ := by
    rcases hsign with h0 | h0 <;> rw [h0]
    · left
      push_cast
      ring
    · right
      push_cast
      ring
  have hex := exists_pairInduction_coinvariant_scalar_signed hn hA K H c D ε Δ.rank_pos hs
    hB₂ m₂ ω₂ Δ.base hquasi s₀ hexpo (Δ.exponent * ((Δ.start : ℝ) + (k : ℝ)))
    (Δ.exponent * ((Δ.start : ℝ) + ((k + 1 : ℕ) : ℝ))) hx' Y hY a _ hzs hzY
    z' hz'
  -- the uniform side
  have hXirr := (smoothRepPullback_isIrreducible_iff eₛ τ.obj).mpr hτ.1
  obtain ⟨v₀, hv₀⟩ :=
    @exists_ne _ (Classification.SegmentHeadSupport.nontrivial_of_isIrreducible hXirr) 0
  have hFactors : ∀ i : Fin Δ.shape.length,
      letI := (D (Δ.shape.size i)).topology
      IsKPQuasicuspidal (G (Δ.shape.size i)) (D (Δ.shape.size i)) hn
        (Δ.factors i).obj.representation := fun i =>
    IsKPQuasicuspidal.realPowerTwist (G Δ.rank) (D Δ.rank) hn _ hquasi _
  have hCus := isKPStandardCuspidal_of_shape (G Δ.degree) (D Δ.degree) hn Iₛ hBₛ τ.obj
    (kpMetaplecticTensor_quasicuspidal (hτ := hτ) (hFactors := hFactors))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin Δ.length, i₀.val = k := ⟨⟨k, Nat.lt_of_succ_lt hk⟩, rfl⟩
  obtain ⟨z, hz0⟩ : letI := (D Δ.degree).topology; ∃ z : kpStandardLevi (G Δ.degree) Iₛ,
      (eₛ).symm (coveredLeviBlockScalarPower Δ.shape (G Δ.degree) (fun i => K (Δ.shape.size i))
        H c m n i₀ a) = z :=
    ⟨_, rfl⟩
  have hzB : letI := (D Δ.degree).topology; eₛ z = coveredLeviBlockScalarPower Δ.shape
      (G Δ.degree) (fun i => K (Δ.shape.size i)) H c m n i₀ a := by
    rw [← hz0]
    exact ContinuousMulEquiv.apply_symm_apply _ _
  have hz : ∀ g, z * g = g * z := by
    have hcen := Δ.blockScalarStandard_mem_center hA K H c D ε m a i₀
    rw [hz0] at hcen
    exact fun g => (Subgroup.mem_center_iff.mp hcen g).symm
  have hza : ∀ v, (Xₛ).representation z v = (α * (β : ℂ) ^ k) • v := fun v =>
    (smoothRepPullback_representation_apply eₛ τ.obj z v).trans
      (((congrArg (fun y => τ.obj.representation y v) hzB).trans (hτsc i₀ v)).trans
        (congrArg (fun p : ℕ => (α * (β : ℂ) ^ p) • v) hi₀))
  have h2 : ((SegmentFullJacquet.adjacentSwap (m := Δ.length) k hk) i₀).val = k + 1 := by
    have hi : i₀ = ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext hi₀
    rw [hi, SegmentFullJacquet.adjacentSwap, Equiv.swap_apply_left]
  have hzb := fun v => (kpAdjacentSwappedWord_apply_eq_smul Δ.rank_pos (G Δ.degree) (D Δ.degree)
    Xₛ k hk z (fun e => α * (β : ℂ) ^ (e i₀).val) (fun e w => by
      have h1 := Δ.uniformWord_blockScalarPower_action hn hA K H c D ε m ω τ hτ a α β hmember
        e i₀ w
      rw [hz0] at h1
      exact h1) v).trans (congrArg (fun p : ℕ => (α * (β : ℂ) ^ p) • v) h2)
  have habz : α * (β : ℂ) ^ k ≠ α * (β : ℂ) ^ (k + 1) := fun h0 => by
    have := hβinj _ _ h0
    omega
  -- the embedding of the pulled-back pair tensor along the merged block
  have hY₂ := (smoothRepPullback_isIrreducible_iff (kpShapeLeviEquiv
    (G ((kpRootShape Δ.degree J).size j)) (D ((kpRootShape Δ.degree J).size j)) I₂ hB₂)
      Y.obj).mpr hY.1
  have hinj' := pullbackLinearMap_injective (kpShapeLeviEquiv
    (G ((kpRootShape Δ.degree J).size j)) (D ((kpRootShape Δ.degree J).size j)) I₂ hB₂) eₛ hinj
  have hh' := pullbackLinearMap_intertwining (kpShapeLeviEquiv
    (G ((kpRootShape Δ.degree J).size j)) (D ((kpRootShape Δ.degree J).size j)) I₂ hB₂) eₛ h ι
    (mergedBlockLeviInclusion (G Δ.degree) S hI (fun i => K ((kpRootShape Δ.degree J).size i))
      H c mp j hI₂) hh (fun g => by
        apply Subtype.ext
        rw [hιcoe, kpShapeLeviEquiv_coe, kpShapeLeviEquiv_coe, coe_mergedBlockLeviInclusion])
  have hz₂ : ((mergedBlockInclusion (G Δ.degree) (fun i => K ((kpRootShape Δ.degree J).size i))
      H c mp j Finset.univ z' : kpStandardLevi (G Δ.degree) J) : (G Δ.degree).Extension) = z := by
    rw [coe_mergedBlockInclusion_apply, hz', ← hιcoe,
      pairBlockScalarPower_map (t := Δ.length) (r := Δ.rank) K H c Δ.rank_pos hk hs m m₂ ι hι₀ hι₁
        a ⟨0, Nat.zero_lt_two⟩ i₀ (hi₀.trans (Nat.add_zero k).symm), ← hzB, kpShapeLeviEquiv_coe]
  -- the generic statement is read with the block cover in the form `twistedBlockCocycle`, while
  -- the pair data use the family; both are normalized before they are combined
  have hfin := fun (hh'' : _) (V : _) (hV : _) (c' : ℂ) (hc : _) =>
    kpAdjacentInduction_not_isIrreducible_of_mergedBlock (m := Δ.length) (d := Δ.rank)
      Δ.rank_pos (G Δ.degree) (D Δ.degree) hn hk hJdef.symm hIJ S hI
      (fun i => K ((kpRootShape Δ.degree J).size i)) H c mp
      (fun i => D ((kpRootShape Δ.degree J).size i)) j hI₂ hsingle (Finset.subset_univ I₂) hJ₂
      Xₛ hCus v₀ hv₀ z hz _ _ habz hza hzb
      (SmoothRep.pullback (kpShapeLeviEquiv (G ((kpRootShape Δ.degree J).size j))
        (D ((kpRootShape Δ.degree J).size j)) I₂ hB₂) Y.obj) hY₂
      (pullbackLinearMap (kpShapeLeviEquiv (G ((kpRootShape Δ.degree J).size j))
        (D ((kpRootShape Δ.degree J).size j)) I₂ hB₂) eₛ h) hinj' hh'' V hV z' hz₂ c' hc
  beta_reduce at hex hh' hfin ⊢
  delta twistedBlockCocycle KPSegment.degree KPSegment.shape at hex hh' hfin ⊢
  beta_reduce at hex hh' hfin ⊢
  obtain ⟨V, hV, c', hc⟩ := hex
  exact hfin hh' V hV c' hc

end Segment

end Langlands.KazhdanPatterson
