import Langlands.Representation.RealReductive.CompactCartanHighestWeightExactness
import Langlands.Representation.RealReductive.GKCompositionFactorSum

/-! # Irreducibility from compact highest-weight multiplicity one -/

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

/-- Equivalent Harish-Chandra modules have the same compact highest-weight multiplicities. -/
theorem compactHighestWeightSpace_finrank_eq_of_isEquivalent {X : GKModule.{u, v, w} R}
    {Y : GKModule.{u, v, w'} R} (h𝔱 : R.IsCompactCartan 𝔱) (h : X.IsEquivalent Y) :
    Module.finrank ℂ H[X] = Module.finrank ℂ H[Y] := by
  obtain ⟨e, he⟩ := h
  exact (LinearEquiv.ofBijective (compactHighestWeightMap Δ ν he)
    ⟨compactHighestWeightMap_injective Δ ν he e.injective,
      compactHighestWeightMap_surjective Δ ν h𝔱 he e.surjective⟩).finrank_eq

private theorem finrank_ofStable_add_finrank_subquotient (h𝔱 : R.IsCompactCartan 𝔱)
    {X : GKModule.{u, v, w} R} [FiniteDimensional ℂ H[X]]
    {a b : X.StableLattice} (hab : a ≤ b) :
    Module.finrank ℂ H[X.ofStable b] =
      Module.finrank ℂ H[X.ofStable a] + Module.finrank ℂ H[X.subquotient a b] := by
  have hincl : (X.ofStable b).IsIntertwiner X b.val.subtype := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  let : FiniteDimensional ℂ H[X.ofStable b] := FiniteDimensional.of_injective
    (compactHighestWeightMap Δ ν hincl)
    (compactHighestWeightMap_injective Δ ν hincl Subtype.val_injective)
  have hex : IsShortExact (X := X.ofStable a) (Y := X.ofStable b) (Z := X.subquotient a b)
      (Submodule.inclusion hab) (a.val.comap b.val.subtype).mkQ := by
    refine ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
      Submodule.inclusion_injective hab,
      Submodule.mkQ_surjective (a.val.comap b.val.subtype), ?_⟩
    exact (Submodule.range_inclusion _ _ hab).trans (Submodule.ker_mkQ _).symm
  exact compactHighestWeightSpace_finrank_of_shortExact Δ ν h𝔱 hex

/-- Every simple subquotient of `X` is equivalent to `S`. -/
def HasPrimaryCompositionFactors (X : GKModule.{u, v, w} R) (S : GKModule.{u, v, w'} R) : Prop :=
  ∀ a b : X.StableLattice, a ⋖ b → (X.subquotient a b).IsEquivalent S

/-- A finite-length Harish-Chandra module with one common composition factor and a
one-dimensional compact highest-weight space is irreducible. -/
theorem isIrreducible_of_compactHighestWeight_finrank_one {X : GKModule.{u, v, w} R}
    {S : GKModule.{u, v, w'} R}
    (h𝔱 : R.IsCompactCartan 𝔱) (hlen : X.HasFiniteLength)
    (hprimary : X.HasPrimaryCompositionFactors S)
    (hone : Module.finrank ℂ H[X] = 1) : X.IsIrreducible := by
  let := Module.finite_of_finrank_eq_succ hone
  have hpos : 0 < Module.finrank ℂ H[X] := hone.symm ▸ Nat.zero_lt_one
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  refine ⟨⟨⟨x.val, 0, fun he => hx (Subtype.ext he)⟩⟩, ?_⟩
  let mult (a : X.StableLattice) := Module.finrank ℂ H[X.ofStable a]
  let m := Module.finrank ℂ H[S]
  have hbot : mult ⊥ = 0 := by
    change Module.finrank ℂ H[X.ofStable ⊥] = 0
    have : Subsingleton (X.ofStable ⊥).Space :=
      inferInstanceAs (Subsingleton (⊥ : Submodule ℂ X.Space))
    exact Module.finrank_eq_zero_of_subsingleton ℂ H[X.ofStable ⊥]
  have htop : mult ⊤ = 1 :=
    (compactHighestWeightSpace_finrank_eq_of_isEquivalent Δ ν h𝔱
      ⟨Submodule.topEquiv, fun _ _ => rfl, fun _ _ => rfl⟩).trans hone
  have hseries (s : CompositionSeries X.StableLattice) :
      mult s.last = mult s.head + s.length * m := by
    induction s using RelSeries.inductionOn' with
    | singleton a => simp
    | snoc s b hb ih =>
      have h := finrank_ofStable_add_finrank_subquotient Δ ν h𝔱 (X := X) hb.le
      have hm := compactHighestWeightSpace_finrank_eq_of_isEquivalent Δ ν h𝔱
        (hprimary s.last b hb)
      change mult b = mult s.last + Module.finrank ℂ H[X.subquotient s.last b] at h
      simp only [RelSeries.head_snoc, RelSeries.last_snoc, RelSeries.snoc_length]
      rw [h, hm, ih, Nat.succ_mul, Nat.add_assoc]
  intro W hK hLie
  let a : X.StableLattice := ⟨W, hK, hLie⟩
  by_contra! hproper
  have hneBot : a ≠ ⊥ := fun h => hproper.1 (congrArg Subtype.val h)
  have hneTop : a ≠ ⊤ := fun h => hproper.2 (congrArg Subtype.val h)
  obtain ⟨s, hs, hs'⟩ := gkCompositionSeries X.compactAction X.lieAction hlen.1 hlen.2 ⊥ a bot_le
  obtain ⟨t, ht, ht'⟩ := gkCompositionSeries X.compactAction X.lieAction hlen.1 hlen.2 a ⊤ le_top
  have hslen : 0 < s.length := Nat.pos_of_ne_zero fun h =>
    hneBot (hs' ▸ hs ▸ s.subsingleton_of_length_eq_zero h s.last_mem s.head_mem)
  have htlen : 0 < t.length := Nat.pos_of_ne_zero fun h =>
    hneTop (ht ▸ ht' ▸ t.subsingleton_of_length_eq_zero h t.head_mem t.last_mem)
  have hleft := hseries s
  have hright := hseries t
  rw [hs, hs', hbot, zero_add] at hleft
  rw [ht, ht', htop, hleft, ← Nat.add_mul] at hright
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm => by simp [hm] at hright
  have hsum := (Nat.le_mul_of_pos_right (s.length + t.length) hm).trans_eq hright.symm
  omega

end Langlands.RealReductive.GKModule
