import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzAwayCountTest

/-! # Restriction of regular Hecke combinations to the away factor -/

noncomputable section

open NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Induction
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.LevelHecke
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open private mem_level_iff from Langlands.Shimura.PEL.HarrisKottwitzHeckeSupport
open private localSplit_awayHeckeLabel awayHeckeLabel_mem_doubleCoset levelHeckeCombination_eval
  from Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzAwayCountTest

set_option autoImplicit false
set_option Elab.async false
set_option hygiene false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzGlobal

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
  (σ : AlgebraInvolution ℚ A) (p : ℕ) [Fact p.Prime]

local notation "Gf" => σ.FiniteAdelicPoints
local notation "Gp" => σ.Points (FiniteCompletion ℚ (rationalPrimePlace p))
local notation "Gaway" => σ.PrimeToPoints p
local notation "away" => fun g : Gf => (localSplit p σ g).2
local notation "label" => awayHeckeLabel p σ

/-- The finite set of away coordinates of the adelic representatives. -/
def awayHeckeSupport (s : Finset Gf) : Finset Gaway := by
  classical
  exact s.image away

/-- The coefficient of an away representative is the sum of coefficients of the adelic
representatives projecting to it. -/
def awayHeckeWeights {k : Type*} [AddCommMonoid k] (s : Finset Gf) (c : Gf → k) (x : Gaway) : k := by
  classical
  exact ∑ g ∈ s.filter (fun g => away g = x), c g

/-- A nonzero away coefficient comes from an adelic representative with nonzero coefficient. -/
theorem exists_of_awayHeckeWeights_ne_zero {k : Type*} [AddCommMonoid k]
    {s : Finset Gf} {c : Gf → k} {x : Gaway} (hx : awayHeckeWeights σ p s c x ≠ 0) :
    ∃ g ∈ s, away g = x ∧ c g ≠ 0 := by
  classical
  obtain ⟨g, hg, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  exact ⟨g, (Finset.mem_filter.mp hg).1, (Finset.mem_filter.mp hg).2, hc⟩

variable (J : CompactOpenLevel Gf) {Lp : Subgroup Gp} {Kaway : Subgroup Gaway}
variable (hsplit : J.subgroup.map (σ.finiteAdelicPointsSplit p
    (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
  (Lp.comap (σ.dividingLocalMap p
    ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway)

include hsplit in
/-- When its local component belongs to the local level, an adelic representative is in
the double coset of the insertion of its away coordinate. -/
theorem mem_doubleCoset_awayHeckeLabel (g : Gf)
    (hg : σ.finiteLocalMap (rationalPrimePlace p) g ∈
      Subgroup.map (σ.finiteLocalMap (rationalPrimePlace p)).toMonoidHom J.subgroup) :
    g ∈ DoubleCoset.doubleCoset (label (away g)) (J.subgroup : Set Gf) J.subgroup := by
  obtain ⟨a, ha, heq⟩ := hg
  have haₚ : (localSplit p σ a).1 ∈ Lp :=
    ((mem_level_iff σ J p (Lp := Lp) (Kaway := Kaway) hsplit a).mp ha).1
  change σ.finiteLocalMap (rationalPrimePlace p) a =
    σ.finiteLocalMap (rationalPrimePlace p) g at heq
  rw [← localSplit_apply_fst, ← localSplit_apply_fst] at heq
  let k := (localSplit p σ).symm ((localSplit p σ g).1, 1)
  have hk : localSplit p σ k = ((localSplit p σ g).1, 1) := (localSplit p σ).apply_symm_apply _
  have hkJ : k ∈ J.subgroup := (mem_level_iff σ J p (Lp := Lp) (Kaway := Kaway) hsplit k).mpr (by
    rw [hk, ← heq]
    exact ⟨haₚ, Kaway.one_mem⟩)
  refine DoubleCoset.mem_doubleCoset.mpr ⟨k, hkJ, 1, J.subgroup.one_mem, ?_⟩
  apply (localSplit p σ).injective
  simp only [mul_one, map_mul, hk, localSplit_awayHeckeLabel, Prod.mk_mul_mk, one_mul]

include hsplit in
/-- Inserting the away representatives with their summed coefficients preserves the
Hecke combination at a split level. -/
theorem levelHeckeCombination_eq_awayHeckeLabel {k R : Type*} [CommRing k] [CommRing R]
    [Algebra k R] (s : Finset Gf) (c : Gf → k)
    (hs : ∀ g ∈ s, σ.finiteLocalMap (rationalPrimePlace p) g ∈
      Subgroup.map (σ.finiteLocalMap (rationalPrimePlace p)).toMonoidHom J.subgroup) :
    levelHeckeCombination J R s c =
      levelHeckeCombination J R ((awayHeckeSupport σ p s).map label)
        (fun g => awayHeckeWeights σ p s c (away g)) := by
  classical
  unfold levelHeckeCombination awayHeckeSupport
  rw [Finset.sum_map]
  simp only [localSplit_awayHeckeLabel]
  calc
    _ = ∑ g ∈ s, algebraMap k R (c g) •
        (doubleCoset J (label (away g)) : LevelHeckeAlgebra R J.subgroup) := by
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [doubleCoset_eq_of_mk_eq R J (DoubleCoset.mk_eq_of_doubleCoset_eq
        (DoubleCoset.doubleCoset_eq_of_mem (mem_doubleCoset_awayHeckeLabel σ p J hsplit g (hs g hg))))]
    _ = _ := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun g hg => Finset.mem_image_of_mem away hg)
        (fun g => algebraMap k R (c g) •
          (doubleCoset J (label (away g)) : LevelHeckeAlgebra R J.subgroup))]
      simp only [awayHeckeWeights, map_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun g hg => ?_
      rw [(Finset.mem_filter.mp hg).2]

end Langlands.Shimura.KottwitzGlobal

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open Langlands.Shimura.KottwitzGlobal Langlands.Shimura.PEL.KottwitzPointCount
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
variable [Field F] [NumberField F] [IsTotallyComplex F]
variable [Algebra E F] [Algebra.IsQuadraticExtension E F]
variable [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
variable [Module.Finite ℚ A] {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
variable (U : SmallCMLevel D) {p : ℕ} [Fact p.Prime]
variable (q₀ : ℕ) [Fact q₀.Prime]
variable (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
variable (w : FinitePlacesAbove F (rationalPrimePlace q₀))

local notation "σ" => D.rationalInvolution
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "Gp" => (σ).Points (FiniteCompletion ℚ (rationalPrimePlace p))
local notation "Gaway" => (σ).PrimeToPoints p
local notation "J" => inverseOpposite U.obj
local notation "away" => fun g : Gf => (localSplit p σ g).2
local notation "label" => awayHeckeLabel p σ

variable {Lp : Subgroup Gp} {Kaway : Subgroup Gaway}
variable (hsplit : (J).subgroup.map ((σ).finiteAdelicPointsSplit p
    (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
  (Lp.comap ((σ).dividingLocalMap p
    ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway)

include hsplit in
omit [IsScalarTower E F A] in
/-- Regularity of each nonzero double coset is preserved by reindexing at a split level. -/
theorem hasRegularSupportAt_awayHeckeLabel {k : Type} [AddCommMonoid k]
    (s : Finset Gf) (c : Gf → k)
    (hs : ∀ g ∈ s, (σ).finiteLocalMap (rationalPrimePlace p) g ∈
      Subgroup.map ((σ).finiteLocalMap (rationalPrimePlace p)).toMonoidHom (J).subgroup)
    (hreg : HasRegularSupportAt D U q₀ cq w s c) :
    HasRegularSupportAt D U q₀ cq w ((awayHeckeSupport σ p s).map label)
      (fun g => awayHeckeWeights σ p s c (away g)) := by
  classical
  intro g hg hc a ha b hb
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hg
  simp only [localSplit_awayHeckeLabel] at hc
  obtain ⟨g, hg, hproj, hc⟩ := exists_of_awayHeckeWeights_ne_zero σ p hc
  have hmem := mem_doubleCoset_awayHeckeLabel σ p J hsplit g (hs g hg)
  rw [hproj] at hmem
  obtain ⟨k, hk, l, hl, heq⟩ := DoubleCoset.mem_doubleCoset.mp hmem
  have h : a * label x * b = (a * k⁻¹) * g * (l⁻¹ * b) := by rw [heq]; group
  rw [h]
  exact hreg g hg hc _ ((J).subgroup.mul_mem ha ((J).subgroup.inv_mem hk))
    _ ((J).subgroup.mul_mem ((J).subgroup.inv_mem hl) hb)

variable (V : TameLevel D p) {k K : Type} [Field k] [Field K] [Algebra k K]

include hsplit in
omit [IsScalarTower E F A] in
/-- At a prime different from `p`, regular support of the inserted double cosets gives
regular support of the away Hecke function. -/
theorem hasRegularAwaySupportAt_of_labels
    (hKaway : Kaway = (inverseOpposite V).subgroup)
    (hq : q₀ ≠ p) (s : Finset Gaway) (c : Gaway → k) (ι : K →+* ℂ)
    (hreg : HasRegularSupportAt D U q₀ cq w (s.map label) (fun g => c (away g))) :
    HasRegularAwaySupportAt D q₀ hq cq w
      (awayHeckeCombinationTest D V s ((algebraMap k K) ∘ c) ι) := by
  classical
  rw [hKaway] at hsplit
  intro x hx
  change ι ((levelHeckeCombination (inverseOpposite V) K s ((algebraMap k K) ∘ c)).1
    (x : Gaway ⧸ (inverseOpposite V).subgroup)) ≠ 0 at hx
  rw [levelHeckeCombination_eval Gaway (inverseOpposite V) s ((algebraMap k K) ∘ c) x] at hx
  have hsum : ∑ g ∈ s, (algebraMap k K) (c g) *
      (heckeElement K (inverseOpposite V) (inverseOpposite V) g : _ →₀ K)
        (x : Gaway ⧸ (inverseOpposite V).subgroup) ≠ 0 := by
    intro h
    apply hx
    simp only [Algebra.algebraMap_self_apply, Function.comp_apply, h, map_zero]
  obtain ⟨g, hg, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hc : c g ≠ 0 := fun h => hnz (by simp [h])
  have hcoset : x ∈ DoubleCoset.doubleCoset g ((inverseOpposite V).subgroup : Set Gaway)
      (inverseOpposite V).subgroup := by
    by_contra h
    apply hnz
    simp only [heckeElement_apply, mk_mem_orbit_iff]
    split_ifs
    exact mul_zero _
  obtain ⟨a, ha, b, hb, hx⟩ := DoubleCoset.mem_doubleCoset.mp
    ((awayHeckeLabel_mem_doubleCoset σ p J (inverseOpposite V) hsplit g x).mpr hcoset)
  have hreg' := hreg (label g) (Finset.mem_map.mpr ⟨g, hg, rfl⟩)
    (by simpa only [localSplit_awayHeckeLabel] using hc) a ha b hb
  rw [← hx] at hreg'
  let v : PrimeToFinitePlace p := ⟨rationalPrimePlace q₀, by
    intro hp
    have hv := eq_rationalPrimePlace p hp
    exact hq (congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.symm.injective hv))⟩
  have hloc := DefiniteForms.primeToLocalMap_finiteAdelicPointsSplit σ
    (Fact.out : p.Prime).ne_zero v (label x)
  change DefiniteForms.primeToLocalMap σ p v (localSplit p σ (label x)).2 =
    (σ).finiteLocalMap (rationalPrimePlace q₀) (label x) at hloc
  rw [localSplit_awayHeckeLabel] at hloc
  change IsRegularAtPlace cq w (DefiniteForms.primeToLocalMap σ p v x)
  rw [hloc]
  exact hreg'

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
