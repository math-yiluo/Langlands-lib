import Langlands.GroupScheme.Lie.SplitRootVectorGalois
import Langlands.GroupScheme.Lie.TypeE8QuinticRootSubspaces
import Langlands.GroupScheme.Lie.TypeE8RootPairNormalization
import Langlands.GroupScheme.Rational.CommutingQuinticRootOrbit
import Langlands.GroupScheme.Rational.TypeE8ParabolicDimensions
import Langlands.GroupScheme.Reductive.AlgebraicExtensionAscent
import Langlands.LinearAlgebra.LieExtremalKillingForm
import Langlands.LinearAlgebra.LieQuinticOrbitEquations

/-! # Proper semisimple subgroups of quintic-split anisotropic groups of type `E₈` -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096

private local instance quinticBaseChangeAffine {k K : Type u} [Field k] [Field K] [Algebra k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

private local instance quinticBaseChangeFiniteType {k K : Type u} [Field k] [Field K] [Algebra k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) [LocallyOfFiniteType G.X.hom] :
    LocallyOfFiniteType ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

/-- A group split by a quintic Galois extension under the square and cube
hypotheses has a proper closed semisimple subgroup which becomes isotropic
already over that extension. -/
def TypeE8QuinticProperSubgroupStatement : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [IsGalois k K], Module.finrank k K = 5 →
    (∀ a : k, ∃ b : k, b ^ 2 = a) → (∀ a : k, ∃ b : k, b ^ 3 = a) →
    ∀ (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsSemisimple G → IsAnisotropic G →
    let H := (GroupScheme.baseChange (algebraBaseMap k K)).obj G
    IsSimplyConnected H → ∀ (p : SplitPinning H) (e : p.base.support ≃ Fin 8),
    (∀ a b, p.rootDatum.pairing a.val b.val = CartanMatrix.E 8 (e a) (e b)) →
      ∃ (D : GroupScheme (Spec (CommRingCat.of k))) (j : D ⟶ G),
        IsClosedSubgroup j ∧ IsSemisimple D ∧ SubgroupFunctor.range j ≠ ⊤ ∧
          ¬ IsAnisotropic ((GroupScheme.baseChange (algebraBaseMap k K)).obj D)

/-- The quintic subgroup can be chosen with Lie dimension at most 25. -/
def TypeE8QuinticProperSubgroupWithDimensionStatement : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [IsGalois k K], Module.finrank k K = 5 →
    (∀ a : k, ∃ b : k, b ^ 2 = a) → (∀ a : k, ∃ b : k, b ^ 3 = a) →
    ∀ (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsSemisimple G → IsAnisotropic G →
    let H := (GroupScheme.baseChange (algebraBaseMap k K)).obj G
    IsSimplyConnected H → ∀ (p : SplitPinning H) (e : p.base.support ≃ Fin 8),
    (∀ a b, p.rootDatum.pairing a.val b.val = CartanMatrix.E 8 (e a) (e b)) →
      ∃ (D : GroupScheme (Spec (CommRingCat.of k))) (j : D ⟶ G) (hDa : IsAffineHom D.X.hom),
        IsClosedSubgroup j ∧ IsSemisimple D ∧ SubgroupFunctor.range j ≠ ⊤ ∧
          ¬ IsAnisotropic ((GroupScheme.baseChange (algebraBaseMap k K)).obj D) ∧
            @Lie.dimension k _ D hDa ≤ 25

/-- The quintic subgroup can be chosen absolutely almost simple with Lie dimension at
most 25. -/
def TypeE8QuinticAbsolutelyAlmostSimpleSubgroupStatement : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [IsGalois k K], Module.finrank k K = 5 →
    (∀ a : k, ∃ b : k, b ^ 2 = a) → (∀ a : k, ∃ b : k, b ^ 3 = a) →
    ∀ (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsSemisimple G → IsAnisotropic G →
    let H := (GroupScheme.baseChange (algebraBaseMap k K)).obj G
    IsSimplyConnected H → ∀ (p : SplitPinning H) (e : p.base.support ≃ Fin 8),
    (∀ a b, p.rootDatum.pairing a.val b.val = CartanMatrix.E 8 (e a) (e b)) →
      ∃ (D : GroupScheme (Spec (CommRingCat.of k))) (j : D ⟶ G) (hDa : IsAffineHom D.X.hom),
        IsClosedSubgroup j ∧ IsSemisimple D ∧ SubgroupFunctor.range j ≠ ⊤ ∧
          ¬ IsAnisotropic ((GroupScheme.baseChange (algebraBaseMap k K)).obj D) ∧
            @Lie.dimension k _ D hDa ≤ 25 ∧ IsAbsolutelyAlmostSimple D

private theorem bracket_commutes_of_extremal_pair {K V : Type u} [Field K] [CharZero K]
    [LieRing V] [LieAlgebra K V] (g : V ≃ V)
    (hg : ∀ a b, g ⁅a, b⁆ = ⁅g a, g b⁆) (y : V) (hy0 : y ≠ 0) (hg0 : g 0 = 0)
    (c d : V →ₗ[K] K) (hc : ∀ x, ⁅y, ⁅y, x⁆⁆ = c x • y)
    (hd : ∀ x, ⁅g y, ⁅g y, x⁆⁆ = d x • g y)
    (hpair : c (g y) = 0) (htriple : d ⁅y, g (g y)⁆ = 0) :
    ⁅⁅y, g y⁆, g ⁅y, g y⁆⁆ = 0 := by
  have hgy0 : g y ≠ 0 := fun h => hy0 (g.injective (h.trans hg0.symm))
  have hdy : d y = 0 := (Langlands.Lie.extremal_functional_symm hy0 hgy0 hc hd).symm.trans hpair
  have hdd : d (g (g y)) = 0 := by
    apply (smul_eq_zero_iff_left hgy0).mp
    rw [← hd, ← hg y (g y), ← hg y ⁅y, g y⁆, hc, hpair, zero_smul, hg0]
  have h := Langlands.Lie.extremal_bracket_pair hd y (g (g y))
  rw [hdy, hdd, htriple, zero_smul, zero_smul, zero_smul, sub_zero, sub_zero,
    ← hg y (g y), ← lie_skew (g y) y, lie_neg, lie_skew] at h
  exact (smul_eq_zero_iff_right (show (2 : K) ≠ 0 by norm_num)).mp h

section Quintic

variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
  [FiniteDimensional k K] [IsGalois k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

local notation "GK" => CategoryTheory.Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G
local notation "V" => Additive (lieKernel GK K)

private theorem exists_commuting_typeE8_quintic_rootVector [CharZero K]
    (hK : Module.finrank k K = 5)
    (hsquare : ∀ a : k, ∃ b : k, b ^ 2 = a) (hcube : ∀ a : k, ∃ b : k, b ^ 3 = a)
    (hGK : IsSemisimple GK) (hsc : IsSimplyConnected GK)
    (p : SplitPinning GK) (e : p.base.support ≃ Fin 8)
    (hE : ∀ a b, p.rootDatum.pairing a.val b.val = CartanMatrix.E 8 (e a) (e b))
    (τ : K ≃ₐ[k] K) (hτ : τ ≠ 1) :
    ∃ x : V, x ≠ 0 ∧ Lie.InSplitRootLine x ∧ ⁅x, Lie.baseChangeGaloisEquiv k K G τ x⁆ = 0 := by
  let : Module k V := Module.compHom V (algebraMap k K)
  let : IsScalarTower k K V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : FiniteDimensional K V := Lie.finiteDimensional_lieKernel GK
  let : LieAlgebra.HasTrivialRadical K V := Lie.semisimpleLieAlgebraCharZero K GK hGK
  let g := Lie.baseChangeGaloisEquiv k K G τ
  let g' := Lie.baseChangeGaloisEquiv k K G τ.symm
  let B := killingForm K V
  have hEsym : ∀ i j : Fin 8, CartanMatrix.E 8 i j = CartanMatrix.E 8 j i := by decide
  have hp (a b : p.base.support) : p.rootDatum.pairing a.val b.val = p.rootDatum.pairing b.val a.val := by
    rw [hE, hE, hEsym]
  have hg (x y : V) : g ⁅x, y⁆ = ⁅g x, g y⁆ := Lie.baseChangeGaloisEquiv_lie k K τ G x y
  have hg' (x y : V) : g' ⁅x, y⁆ = ⁅g' x, g' y⁆ := Lie.baseChangeGaloisEquiv_lie k K τ.symm G x y
  have hg_g' (x : V) : g (g' x) = x := by
    change Lie.baseChangeGaloisEquiv k K G τ (Lie.baseChangeGaloisEquiv k K G τ.symm x) = x
    rw [← Lie.baseChangeGaloisEquiv_mul, show τ * τ.symm = 1 from mul_inv_cancel τ,
      Lie.baseChangeGaloisEquiv_one]
  have hg'_g (x : V) : g' (g x) = x := g.injective (hg_g' (g x))
  have hg_smul (a : K) (x : V) : g (a • x) = τ a • g x := g.map_smulₛₗ a x
  let σ : V ≃ₗ[k] V :=
    { g.toAddEquiv with
      map_smul' := fun a x => by
        change g (algebraMap k K a • x) = algebraMap k K a • g x
        rw [hg_smul, τ.commutes] }
  have hsym (x y : V) : B x y = B y x := LieModule.traceForm_comm K V V x y
  have hinv (x y z : V) : B ⁅x, y⁆ z = B x ⁅y, z⁆ := LieModule.traceForm_apply_lie_apply K V V x y z
  have hStable (z : V) (hz : Lie.InSplitRootLine z) : Lie.InSplitRootLine (g z) :=
    Lie.InSplitRootLine.galois k K G hGK p hp τ hz
  have hStable' (z : V) (hz : Lie.InSplitRootLine z) : Lie.InSplitRootLine (g' z) :=
    Lie.InSplitRootLine.galois k K G hGK p hp τ.symm hz
  obtain ⟨A⟩ := p.nonempty_typeE8StandardA7 hsc e hE
  obtain ⟨U, hUd, hU⟩ := A.exists_rootLineSubspace
  have hU' : ∃ U : Submodule K V, 4 ≤ Module.finrank K U ∧ ∀ z ∈ U, Lie.InSplitRootLine z :=
    ⟨U, by omega, hU⟩
  have hW (z : V) (hz0 : z ≠ 0) (hz : Lie.InSplitRootLine z)
      (hpair : B z (g z) = 0) (htriple : B (g z) ⁅z, g (g z)⁆ ≠ 0) :
      ∃ W : Submodule K V, 6 ≤ Module.finrank K W ∧ ∀ x ∈ W,
        Lie.InSplitRootLine x ∧ (∀ a : K, Lie.InSplitRootLine (z + a • x)) ∧
          B z (g x) = 0 ∧ B x (g x) = 0 ∧ ⁅z, x⁆ = 0 ∧ ⁅z, g x⁆ = 0 := by
    have hbr : ⁅z, g z⁆ ≠ 0 := by
      intro h
      apply htriple
      rw [← hinv, ← lie_skew (g z) z, h, neg_zero, map_zero, LinearMap.zero_apply]
    obtain ⟨q, f, r, hE', hq, hz', hy'⟩ :=
      hz.exists_typeE8_highest_and_negativeEndpoint hGK p e hE (hStable z hz) hbr hpair
    obtain ⟨A'⟩ := q.nonempty_typeE8StandardA7 hsc f hE'
    let : Finite q.rootIndex := q.finiteRootIndex
    let : q.rootDatum.IsReduced := q.isReduced
    have hqSym : ∀ i j, q.rootDatum.pairing i j = q.rootDatum.pairing j i :=
      Lie.rootDatum_pairing_symmetric_of_base q.rootDatum q.base (fun i hi j hj => by
        rw [hE' ⟨i, hi⟩ ⟨j, hj⟩, hE' ⟨j, hj⟩ ⟨i, hi⟩, hEsym])
    have hg0 : g z ≠ 0 := fun h => hz0 (g.injective (h.trans g.map_zero.symm))
    obtain ⟨U', W', hdim, hle, hyU, hroot, horth⟩ :=
      A'.exists_quinticRootSubspaces hqSym r hq z (g z) hz' hy' hg0
    let W := W'.map g'.toLinearMap
    have hdimW : Module.finrank K W = 6 := by
      let fW := g'.submoduleMap W'
      exact (congrArg Cardinal.toNat (rank_eq_of_equiv_equiv τ.symm fW.toAddEquiv
        τ.symm.bijective (fun a x => fW.map_smulₛₗ a x))).symm.trans hdim
    refine ⟨W, hdimW.ge, ?_⟩
    rintro x ⟨s, hs, rfl⟩
    obtain ⟨hB, hzs, hys, t, ht⟩ := horth s hs
    have hpre : g' s = ⁅z, g' t⁆ := by rw [← ht, hg', hg'_g]
    have hW1 : ⁅z, g' s⁆ = 0 := by
      apply g.injective
      rw [hg, hg_g', hys, map_zero]
    have hW2 : B (g' s) s = 0 := by
      calc
        B (g' s) s = B s (g' s) := hsym _ _
        _ = B s ⁅z, g' t⁆ := congrArg (B s) hpre
        _ = B ⁅s, z⁆ (g' t) := (hinv _ _ _).symm
        _ = 0 := by rw [← lie_skew s z, hzs, neg_zero, map_zero, LinearMap.zero_apply]
    refine ⟨hStable' s (hroot s (hle hs)), ?_, ?_, ?_, hW1, ?_⟩
    · intro a
      change Lie.InSplitRootLine (z + a • g' s)
      have hm : g (z + a • g' s) = g z + τ a • s := by rw [map_add, hg_smul, hg_g']
      rw [← hg'_g (z + a • g' s), hm]
      exact hStable' _ (hroot _ (U'.add_mem hyU (U'.smul_mem _ (hle hs))))
    · change B z (g (g' s)) = 0
      rwa [hg_g']
    · change B (g' s) (g (g' s)) = 0
      rwa [hg_g']
    · change ⁅z, g (g' s)⁆ = 0
      rwa [hg_g']
  obtain ⟨y, hy0, hy, hpair, htriple⟩ := Langlands.Lie.lieQuinticOrbitEquations k K V
    hK hsquare hcube τ σ B Lie.InSplitRootLine hτ hg_smul hg hsym hinv hU' hW
  change B y (g y) = 0 at hpair
  change B (g y) ⁅y, g (g y)⁆ = 0 at htriple
  by_cases hcomm : ⁅y, g y⁆ = 0
  · exact ⟨y, hy0, hy, hcomm⟩
  have hgy0 : g y ≠ 0 := fun h => hy0 (g.injective (h.trans g.map_zero.symm))
  have hgy := hStable y hy
  obtain ⟨c, hc⟩ := hy.isExtremal p hp hy0
  obtain ⟨d, hd⟩ := hgy.isExtremal p hp hgy0
  have hpair' := Langlands.Lie.lieExtremalKillingOrthogonality K V y c hy0 hc (g y) hpair
  have htriple' := Langlands.Lie.lieExtremalKillingOrthogonality K V (g y) d hgy0 hd _ htriple
  exact ⟨⁅y, g y⁆, hcomm, hy.lie_of_killingOrthogonal hGK p hp hgy hcomm hpair,
    bracket_commutes_of_extremal_pair g.toEquiv hg y hy0 g.map_zero c d hc hd hpair' htriple'⟩

end Quintic

/-- The quintic Lie equations and the proper-subgroup criterion applied to
an anisotropic simply connected form of split `E₈`. -/
theorem typeE8QuinticAbsolutelyAlmostSimpleSubgroup :
    TypeE8QuinticAbsolutelyAlmostSimpleSubgroupStatement.{u} := by
  classical
  intro k K _ _ _ _ _ _ hK hsquare hcube G _ _ hG hani
  dsimp only
  intro hsc p e hE
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hGK := hG.baseChange_of_algebraicExtension (K := K)
  have hcard := (IsGalois.card_aut_eq_finrank k K).trans hK
  let : Nontrivial (K ≃ₐ[k] K) := Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; decide)
  obtain ⟨τ, hτ⟩ := exists_ne (1 : K ≃ₐ[k] K)
  obtain ⟨x, hx0, hx, hcomm⟩ :=
    exists_commuting_typeE8_quintic_rootVector hK hsquare hcube hGK hsc p e hE τ hτ
  obtain ⟨q, f, r, hq, hroot⟩ := hx.exists_pinning p
  have hEsym : ∀ i j : Fin 8, CartanMatrix.E 8 i j = CartanMatrix.E 8 j i := by decide
  have hsym (i j : q.base.support) : q.rootDatum.pairing i.val j.val =
      q.rootDatum.pairing j.val i.val := by
    obtain ⟨i, rfl⟩ := f.surjective i
    obtain ⟨j, rfl⟩ := f.surjective j
    rw [hq, hq, hE, hE, hEsym]
  have hd := (typeE8ParabolicDimensions K _ p hsc e hE).1
  exact proper_absolutelyAlmostSimple_of_commuting_rootVector hG hani hK (by rw [hd]; decide) q
    hsym r hx0 hroot τ hτ hcomm

/-- The quintic subgroup with its Lie-dimension bound. -/
theorem typeE8QuinticProperSubgroupWithDimension :
    TypeE8QuinticProperSubgroupWithDimensionStatement.{u} := by
  intro k K _ _ _ _ _ _ hK hsquare hcube G _ _ hG hani
  dsimp only
  intro hsc p e hE
  obtain ⟨D, j, hDa, hj, hD, hp, hiso, hdim, _⟩ :=
    typeE8QuinticAbsolutelyAlmostSimpleSubgroup k K hK hsquare hcube G hG hani hsc p e hE
  exact ⟨D, j, hDa, hj, hD, hp, hiso, hdim⟩

/-- A quintic splitting extension makes some proper semisimple subgroup isotropic. -/
theorem typeE8QuinticProperSubgroup : TypeE8QuinticProperSubgroupStatement.{u} := by
  intro k K _ _ _ _ _ _ hK hsquare hcube G _ _ hG hani
  dsimp only
  intro hsc p e hE
  obtain ⟨D, j, _, hj, hD, hp, hiso, _⟩ :=
    typeE8QuinticProperSubgroupWithDimension k K hK hsquare hcube G hG hani hsc p e hE
  exact ⟨D, j, hj, hD, hp, hiso⟩

end Langlands.GroupScheme
