import Langlands.Representation.RealReductive.CompactCartanMultiplicityOne

/-! # Compact highest-weight multiplicity one under the ascending chain condition -/

noncomputable section

open Langlands.Archimedean

set_option autoImplicit false

namespace Langlands.RealReductive.GKModule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) (ν : 𝔱 →ₗ[ℝ] ℂ)

local notation "H[" V "]" =>
  R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ) (GKModule.lieAction V) ν

private theorem finiteDimensional_compactHighestWeightSpace_ofStable
    {X : GKModule.{u, v, w} R} [FiniteDimensional ℂ H[X]] (b : X.StableLattice) :
    FiniteDimensional ℂ H[X.ofStable b] := by
  have hincl : (X.ofStable b).IsIntertwiner X b.val.subtype := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact FiniteDimensional.of_injective (compactHighestWeightMap Δ ν hincl)
    (compactHighestWeightMap_injective Δ ν hincl Subtype.val_injective)

/-- The least jointly stable subspace containing a set of vectors. -/
def stableSpan (X : GKModule.{u, v, w} R) (s : Set X.Space) : X.StableLattice := by
  let spaces (W : {W : X.StableLattice // s ⊆ W.val}) := W.val.val
  refine ⟨⨅ W, spaces W, ?_, ?_⟩
  · intro k y hy
    exact (Submodule.mem_iInf spaces).mpr fun W =>
      W.val.prop.1 k y ((Submodule.mem_iInf spaces).mp hy W)
  · intro Z y hy
    exact (Submodule.mem_iInf spaces).mpr fun W =>
      W.val.prop.2 Z y ((Submodule.mem_iInf spaces).mp hy W)

theorem subset_stableSpan (X : GKModule.{u, v, w} R) (s : Set X.Space) :
    s ⊆ (X.stableSpan s).val := by
  intro y hy
  exact (Submodule.mem_iInf _).mpr fun W => W.prop hy

theorem stableSpan_le {X : GKModule.{u, v, w} R} {s : Set X.Space} {W : X.StableLattice}
    (h : s ⊆ W.val) : X.stableSpan s ≤ W :=
  iInf_le (fun V : {V : X.StableLattice // s ⊆ V.val} => V.val.val) ⟨W, h⟩

private theorem isShortExact_ofStable_subquotient {X : GKModule.{u, v, w} R}
    {a b : X.StableLattice} (hab : a ≤ b) :
    IsShortExact (X := X.ofStable a) (Y := X.ofStable b) (Z := X.subquotient a b)
      (Submodule.inclusion hab) (a.val.comap b.val.subtype).mkQ := by
  refine ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    Submodule.inclusion_injective hab, Submodule.mkQ_surjective (a.val.comap b.val.subtype), ?_⟩
  exact (Submodule.range_inclusion _ _ hab).trans (Submodule.ker_mkQ _).symm

/-- An ascending chain condition and a common type for the cover subquotients suffice to deduce
irreducibility from a one-dimensional compact highest-weight space. -/
theorem isIrreducible_of_compactHighestWeight_finrank_one_of_wellFoundedGT
    {X : GKModule.{u, v, w} R}
    {S : GKModule.{u, v, w'} R}
    (h𝔱 : R.IsCompactCartan 𝔱) (hacc : WellFoundedGT X.StableLattice)
    (hprimary : X.HasPrimaryCompositionFactors S)
    (hone : Module.finrank ℂ H[X] = 1) : X.IsIrreducible := by
  let := Module.finite_of_finrank_eq_succ hone
  have hpos : 0 < Module.finrank ℂ H[X] := hone.symm ▸ Nat.zero_lt_one
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hx₀ : (x : X.Space) ≠ 0 := fun he => hx (Subtype.ext he)
  let := hacc
  let B := X.stableSpan {(x : X.Space)}
  have hxB : (x : X.Space) ∈ B.val := X.subset_stableSpan _ (Set.mem_singleton _)
  have hB_le {W : X.StableLattice} (h : (x : X.Space) ∈ W.val) : B ≤ W :=
    stableSpan_le (Set.singleton_subset_iff.mpr h)
  have hB : ⊥ < B := bot_lt_iff_ne_bot.mpr fun h =>
    hx₀ ((Submodule.mem_bot ℂ).mp (h ▸ hxB : (x : X.Space) ∈ (⊥ : X.StableLattice).val))
  obtain ⟨c, hc⟩ := exists_covBy_of_wellFoundedGT (not_isMin_of_lt hB)
  have hnotin : (x : X.Space) ∉ c.val := fun h => hc.lt.not_ge (hB_le h)
  have hxBweight : (⟨(x : X.Space), hxB⟩ : (X.ofStable B).Space) ∈ H[X.ofStable B] := by
    obtain ⟨hw, hk⟩ := R.mem_compactCartanHighestWeightSpace.mp x.prop
    exact (R.mem_compactCartanHighestWeightSpace (d := (X.ofStable B).lieAction)).mpr
      ⟨(R.mem_compactCartanWeightSpace (d := (X.ofStable B).lieAction)).mpr fun T =>
        Subtype.ext (R.mem_compactCartanWeightSpace.mp hw T),
        fun α hα Z hZ => Subtype.ext (hk α hα Z hZ)⟩
  have hm : 0 < Module.finrank ℂ H[S] := by
    have hex := isShortExact_ofStable_subquotient hc.le
    let := finiteDimensional_compactHighestWeightSpace_ofStable Δ ν B
    let := FiniteDimensional.of_surjective (compactHighestWeightMap Δ ν hex.2.1)
      (compactHighestWeightMap_surjective Δ ν h𝔱 hex.2.1 hex.2.2.2.1)
    rw [← compactHighestWeightSpace_finrank_eq_of_isEquivalent Δ ν h𝔱 (hprimary c B hc)]
    refine Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨compactHighestWeightMap Δ ν hex.2.1 ⟨⟨(x : X.Space), hxB⟩, hxBweight⟩, ?_⟩
    intro h
    exact hnotin ((Submodule.Quotient.mk_eq_zero (c.val.comap B.val.subtype)).mp
      (congrArg Subtype.val h))
  refine ⟨⟨⟨x.val, 0, hx₀⟩⟩, ?_⟩
  let mult (a : X.StableLattice) := Module.finrank ℂ H[X.ofStable a]
  have htop : mult ⊤ = 1 :=
    (compactHighestWeightSpace_finrank_eq_of_isEquivalent Δ ν h𝔱
      ⟨Submodule.topEquiv, fun _ _ => rfl, fun _ _ => rfl⟩).trans hone
  have hadd {a b : X.StableLattice} (hab : a ≤ b) :
      mult b = mult a + Module.finrank ℂ H[X.subquotient a b] := by
    let := finiteDimensional_compactHighestWeightSpace_ofStable Δ ν b
    exact compactHighestWeightSpace_finrank_of_shortExact Δ ν h𝔱
      (isShortExact_ofStable_subquotient hab)
  have hmono : Monotone mult := fun a b hab => (hadd hab).symm ▸ Nat.le_add_right _ _
  have hstep {a b : X.StableLattice} (hab : a ⋖ b) :
      mult b = mult a + Module.finrank ℂ H[S] := by
    rw [hadd hab.le,
      compactHighestWeightSpace_finrank_eq_of_isEquivalent Δ ν h𝔱 (hprimary a b hab)]
  intro W hK hLie
  let a : X.StableLattice := ⟨W, hK, hLie⟩
  by_contra! hproper
  have hneBot : a ≠ ⊥ := fun h => hproper.1 (congrArg Subtype.val h)
  have hneTop : a ≠ ⊤ := fun h => hproper.2 (congrArg Subtype.val h)
  obtain ⟨d, hda⟩ := exists_covBy_of_wellFoundedGT
    (not_isMin_of_lt (bot_lt_iff_ne_bot.mpr hneBot))
  obtain ⟨b, hb, hmax⟩ :=
    hacc.has_min {b : X.StableLattice | a ≤ b ∧ b < ⊤} ⟨a, le_rfl, lt_top_iff_ne_top.mpr hneTop⟩
  have hbtop : b ⋖ ⊤ := ⟨hb.2, fun e hbe het => hmax e ⟨hb.1.trans hbe.le, het⟩ hbe⟩
  have hleft := hstep hda
  have hright := hstep hbtop
  have hab := hmono hb.1
  omega

end Langlands.RealReductive.GKModule
