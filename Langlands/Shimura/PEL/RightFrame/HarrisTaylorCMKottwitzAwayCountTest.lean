import Batteries.Tactic.OpenPrivate
import Langlands.Shimura.PEL.HarrisKottwitzHeckeSupport
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularCountTestComparison

open private mem_level_iff from Langlands.Shimura.PEL.HarrisKottwitzHeckeSupport

/-! # Away Hecke labels in the split finite test -/

noncomputable section

open NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.LevelHecke
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel Langlands.Induction

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzGlobal

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
  (σ : AlgebraInvolution ℚ A) (p : ℕ) [Fact p.Prime]

local notation "Gf" => σ.FiniteAdelicPoints
local notation "Gp" => σ.Points (FiniteCompletion ℚ (rationalPrimePlace p))
local notation "Gaway" => σ.PrimeToPoints p

local notation "SplitLevel(" J ", " Kaway ", " Lp ")" =>
  Subgroup.map (σ.finiteAdelicPointsSplit p (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom
    (CompactOpenLevel.subgroup J) =
  Subgroup.prod (Subgroup.comap (σ.dividingLocalMap p
    ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom Lp)
    (CompactOpenLevel.subgroup Kaway)

@[simp] private theorem localSplit_awayHeckeLabel (x : Gaway) :
    localSplit p σ (awayHeckeLabel p σ x) = (1, x) :=
  (localSplit p σ).apply_symm_apply _

private theorem awayHeckeLabel_mem_doubleCoset
    (J : CompactOpenLevel Gf) (Kaway : CompactOpenLevel Gaway) {Lp : Subgroup Gp}
    (hsplit : SplitLevel(J, Kaway, Lp)) (g x : Gaway) :
    awayHeckeLabel p σ x ∈ DoubleCoset.doubleCoset
      (awayHeckeLabel p σ g) (J.subgroup : Set Gf) J.subgroup ↔
      x ∈ DoubleCoset.doubleCoset g (Kaway.subgroup : Set Gaway) Kaway.subgroup := by
  rw [DoubleCoset.mem_doubleCoset, DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨a, ha, b, hb, heq⟩
    refine ⟨(localSplit p σ a).2, (mem_level_iff σ J p hsplit a).mp ha |>.2,
      (localSplit p σ b).2, (mem_level_iff σ J p hsplit b).mp hb |>.2, ?_⟩
    have hs := congrArg (fun y : Gf => (localSplit p σ y).2) heq
    simpa only [map_mul, Prod.snd_mul, localSplit_awayHeckeLabel] using hs
  · rintro ⟨a, ha, b, hb, heq⟩
    have hmem (y : Gaway) (hy : y ∈ (Kaway.subgroup : Subgroup Gaway)) :
        awayHeckeLabel p σ y ∈ (J.subgroup : Subgroup Gf) :=
      (mem_level_iff σ J p hsplit _).mpr (by simpa using And.intro Lp.one_mem hy)
    refine ⟨awayHeckeLabel p σ a, hmem a ha, awayHeckeLabel p σ b, hmem b hb, ?_⟩
    apply (localSplit p σ).injective
    simpa only [map_mul, localSplit_awayHeckeLabel, Prod.mk_mul_mk, one_mul] using
      congrArg (fun y : Gaway => ((1 : Gp), y)) heq

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

private theorem levelHeckeCombination_eval (X : Type*) [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] (K : CompactOpenLevel X) (s : Finset X) (weights : X → k) (x : X) :
    (levelHeckeCombination K R s weights).1 (x : X ⧸ K.subgroup) =
      ∑ g ∈ s, algebraMap k R (weights g) *
        (heckeElement R K K g : _ →₀ R) (x : X ⧸ K.subgroup) := by
  let q : X ⧸ K.subgroup := x
  let ev : LevelHeckeAlgebra R K.subgroup →ₗ[R] R :=
    (Finsupp.lapply q).comp ((fixedVectors (permRep R K.subgroup) K.subgroup).subtype.comp
      (LevelHeckeAlgebra.ofHeckeSpace K.subgroup).symm.toLinearMap)
  change ev (levelHeckeCombination K R s weights) = _
  rw [levelHeckeCombination, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

private theorem awayHeckeTest_levelHeckeCombination
    (J : CompactOpenLevel Gf) (Kaway : CompactOpenLevel Gaway) {Lp : Subgroup Gp}
    (hsplit : SplitLevel(J, Kaway, Lp)) (s : Finset Gaway)
    (weights : Gaway → k) (x : Gaway) :
    awayHeckeTest σ J p
        (levelHeckeCombination J R (s.map (awayHeckeLabel p σ))
          (fun g => weights (localSplit p σ g).2)) x =
      (levelHeckeCombination Kaway R s weights).1 (x : Gaway ⧸ Kaway.subgroup) := by
  classical
  change (levelHeckeCombination J R (s.map (awayHeckeLabel p σ))
    (fun g => weights (localSplit p σ g).2)).1
      (awayHeckeLabel p σ x : Gf ⧸ J.subgroup) = _
  rw [levelHeckeCombination_eval, levelHeckeCombination_eval, Finset.sum_map]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [localSplit_awayHeckeLabel, heckeElement_apply]
  rw [mk_mem_orbit_iff, mk_mem_orbit_iff, awayHeckeLabel_mem_doubleCoset σ p J Kaway hsplit]

/-- The convolution with the spherical factor uses the corresponding away combination
with the same coefficients, extended to the coefficient ring. -/
abbrev HeckeConvolutionAwayHeckeLabelStatement : Prop :=
  ∀ (J : CompactOpenLevel Gf) (Kaway : CompactOpenLevel Gaway) {Lp : Subgroup Gp},
    SplitLevel(J, Kaway, Lp) → ∀ (ι : R →+* ℂ) (s : Finset Gaway)
    (weights : Gaway → k) (f : LevelHeckeAlgebra ℚ Lp) (x : Gf),
    heckeConvolution ι
        (levelHeckeCombination J R (s.map (awayHeckeLabel p σ))
          (fun g => weights (localSplit p σ g).2))
        (splitLocalTest σ p Kaway.subgroup f) x =
      ι ((levelHeckeCombination Kaway R s weights).1
        ((localSplit p σ x).2 : Gaway ⧸ Kaway.subgroup)) *
        complexHeckeFunction f (localSplit p σ x).1

theorem heckeConvolution_awayHeckeLabel :
    HeckeConvolutionAwayHeckeLabelStatement (k := k) (R := R) σ p := by
  intro J Kaway Lp hsplit ι s weights f x
  have hs : ∀ g ∈ s.map (awayHeckeLabel p σ), σ.finiteLocalMap (rationalPrimePlace p) g ∈
      J.subgroup.map (σ.finiteLocalMap (rationalPrimePlace p)).toMonoidHom := by
    intro g hg
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hg
    rw [← localSplit_apply_fst, localSplit_awayHeckeLabel]
    exact Subgroup.one_mem _
  rw [heckeConvolution_splitLocalTest σ J p hsplit ι _ f
    (levelHeckeCombination_mem_localLevel σ J p hsplit _ _ hs),
    awayHeckeTest_levelHeckeCombination σ p J Kaway hsplit]
  rfl

end Langlands.Shimura.KottwitzGlobal
