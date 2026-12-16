import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorWall
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDoubleWallStandard

/-! # Upper bounds for exterior translation of a real discrete segment -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair Langlands.RealReductive
open Langlands.GeneralLinear Langlands.Automorphic.ComplexPlaceParameter
open Langlands.LocalFactor.Archimedean Langlands.Classification.SegmentProductCuspidalEmbedding
open HighestStep SingleTranslation
attribute [local instance 100] LieRing.ofAssociativeRing
open RealCharacterCrossing RealBlockJacquet Langlands.Geometric LeviTensor RealJacquetFrobenius RealInterlacedJacquet Wall
open private ordinary_inclusion from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealStandardPairedCharacter
open private realLieEquiv_single from Langlands.Representation.Archimedean.RealStandardJacquetExponent
open private wall_count from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorWall
open scoped TensorProduct

private theorem swapped_count {r : ℕ} {u v : ℂ} (h : v.re ≤ u.re - 2) (c : ℂ)
    (f : Fin r → Fin 4) (hf : (∃ k, f k = 1) → ∃ k, f k = 0) :
    let z := u+c+1/2-1
    ¬ ({z} + {z} : Multiset ℂ) ≤ (List.ofFn
      (exteriorShift (doubleWallExponents u v ∘ sw h42) c f) : Multiset ℂ) := by
  have he : exteriorShift (doubleWallExponents u v ∘ sw h42) c f =
      exteriorShift (doubleWallExponents u v) c (sw h42 ∘ f) ∘ sw h42 := by
    funext i
    simp only [Function.comp_apply,exteriorShift,Equiv.apply_eq_iff_eq]
  have hf' : (∃ k, (sw h42 ∘ f) k = 1) → ∃ k, (sw h42 ∘ f) k = 0 := by
    simp only [Function.comp_apply]
    rw [← sw42_1,← sw42_0]
    simpa only [Equiv.apply_eq_iff_eq] using hf
  intro z
  rw [he, Multiset.coe_eq_coe.mpr ((sw h42).ofFn_comp_perm _)]
  exact wall_count h c _ hf'

private theorem wall_of_standard {X : ModuleRep.{0,0,0} (glReal 4).harishChandraPair}
    {J : Block ℝ 4} {u v c : ℂ} (h : v.re ≤ u.re - 2)
    {ds : List RealBlock} (hp : RootFunctional ds (doubleWallExponents u v ∘ sw h42) h40 1)
    (T : X.Space →ₗ[ℂ] KF 4 ds) (hT : Function.Surjective T)
    (hl : ∀ A x, T (X.lieAction A x) = realStandardLie 4 ds (complexInclusion (glReal 4) A) (T x))
    (hhead : ∃ q : X.Space →ₗ[ℂ] J.KFinite, RealSegmentHeadMap (Y := X) (L := realBlockPairModule J) q)
    (r : ℕ) (a : Fin 4 → ℂ) (ha : DualExteriorSupport J r c a) :
    ¬ ({u+c+1/2-1} + {u+c+1/2-1} : Multiset ℂ) ≤ (List.ofFn a : Multiset ℂ) := by
  obtain ⟨p,b,ε,hp,hJ,hex,hroot⟩ := hp
  obtain ⟨q,hq⟩ := hhead
  have hn : p.comp T ≠ 0 := by
    intro hz
    apply hp
    ext y
    obtain ⟨x,rfl⟩ := hT y
    exact LinearMap.congr_fun hz x
  have ht (i j : Fin 4) (x : X.Space) : T (realUnits X.lieAction i j x) =
      realStandardLie 4 ds (1 ⊗ₜ[ℝ] Matrix.single i j 1) (T x) := by
    rw [realUnits,hl,← ordinary_inclusion,LieEquiv.apply_symm_apply,realLieEquiv_single]
  have hd (i : Fin 4) (x : X.Space) : (p.comp T) (realUnits X.lieAction i i x) =
      ((doubleWallExponents u v ∘ sw h42) i + rho 4 i) * (p.comp T) x := by
    rw [LinearMap.comp_apply,ht,(hJ.2 i (T x)).1,LinearMap.comp_apply,← hex]
    unfold expo rho
    ring
  have hu (i j : Fin 4) (hij : i < j) (x : X.Space) : (p.comp T) (realUnits X.lieAction i j x) = 0 := by
    rw [LinearMap.comp_apply,ht]
    apply hJ.1 _ _ (T x)
    intro l m hm
    apply Matrix.single_apply_of_ne
    rintro ⟨rfl,rfl⟩
    exact hij.not_ge hm
  have he (x : X.Space) : (p.comp T) (realUnits X.lieAction 1 0 x) = 0 := by
    rw [LinearMap.comp_apply,ht]
    have hzero := hroot (T x)
    rw [pow_one] at hzero
    exact hzero
  obtain ⟨f,_,hf,hcl⟩ := realDualExteriorHead X J q (p.comp T)
    (doubleWallExponents u v ∘ sw h42) hq hn hd hu r c a ha
  rw [hf]
  exact swapped_count h c f (hcl 1 0 (by decide) he)

theorem discreteDoubleWall {δ : Block ℝ 2} {d : ComplexCharacterData}
    (hδ : δ.IsIrreducibleAdmissible) (hds : ∃ t, IsDiscreteSeriesBlock realParameterSystem δ t)
    (hd : IsRealLanglandsParameter δ [.induced d]) (hw : 2 ≤ d.weight) (c : ℂ) :
    DualExteriorDoubleWall δ c (d.exponent + d.weight / 2 + c) := by
  let B := repeatedShape 1 2 (by decide) (Nat.mul_two (1+1))
  let D : Blocks ℝ B := fun _ => δ
  let s : Fin 2 → ℂ := fun i => ((-((1:ℕ) : ℝ)/2 + ((1:ℕ) : ℝ) - (i : ℕ) : ℝ) : ℂ)
  let d₁ := characterOfParams d.weight (d.exponent + s 0)
  let d₂ := characterOfParams d.weight (d.exponent + s 1)
  have h0 : s 0 = 1/2 := by norm_num [s]
  have h1 : s 1 = -1/2 := by norm_num [s]
  have hgap : d₁.exponent - d₂.exponent = 1 := by
    change d.exponent + s 0 - (d.exponent + s 1) = 1
    rw [h0,h1]; ring
  have hcast : (d.weight.natAbs : ℂ) = d.weight := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos (by omega : 0 < d.weight)]
  have hp := realDoubleWallStandard d₁ d₂ d.weight.natAbs rfl rfl (by omega) hgap
  have hpos : adjacentExponents d₁ d₂ d.weight.natAbs =
      doubleWallExponents (d.exponent + d.weight / 2) (d.exponent - d.weight / 2) ∘ sw h42 := by
    funext i
    fin_cases i
    · change d.exponent + s 1 + d.weight.natAbs / 2 = d.exponent + d.weight / 2 - 1/2
      rw [h1,hcast]; ring
    · change d.exponent + s 0 + d.weight.natAbs / 2 = d.exponent + d.weight / 2 + 1/2
      rw [h0,hcast]; ring
    · change d.exponent + s 1 - d.weight.natAbs / 2 = d.exponent - d.weight / 2 - 1/2
      rw [h1,hcast]; ring
    · change d.exponent + s 0 - d.weight.natAbs / 2 = d.exponent - d.weight / 2 + 1/2
      rw [h0,hcast]; ring
  rw [hpos] at hp
  obtain ⟨E,hE⟩ := exists_realInducedEquiv D s (fun _ => .induced d) (fun _ => hδ)
    (fun _ => hd) (pair d₁ d₂) rfl
  obtain ⟨_,hl⟩ := mem_coefficientIntertwiners.mp (symm_mem_coefficientIntertwiners E hE)
  have h : (d.exponent - d.weight / 2).re ≤ (d.exponent + d.weight / 2).re - 2 := by
    simp only [Complex.add_re,Complex.sub_re,Complex.div_ofNat_re,Complex.intCast_re]
    linarith [show (2 : ℝ) ≤ d.weight by exact_mod_cast hw]
  intro J hJ
  exact wall_of_standard (X := descending 1 δ) (J := J) (c := c) h hp E.symm.toLinearMap
    E.symm.surjective (fun _ _ => hl _ _)
    (centeredSegmentHeadMap (k := 1) (J := J) ⟨hδ,hds⟩ (by rw [Nat.cast_one]; exact hJ))

/-- The upper support estimate holds for centered discrete segments of length
at least two in every exterior degree. -/
def RealDualExteriorSegment : Prop :=
  ∀ (δ : Block ℝ 2) (d : ComplexCharacterData) (c : ℂ),
    δ.IsIrreducibleAdmissible → (∃ t, IsDiscreteSeriesBlock realParameterSystem δ t) →
    IsRealLanglandsParameter δ [.induced d] → 2 ≤ d.weight →
    ∀ (k N : ℕ) (J : Block ℝ N) (hn : (k+1)*2 = N), 0 < k →
    IsSegmentQuotient J δ k (by decide) hn (-(k : ℝ)/2) →
    DualExteriorUpper J (k+1) c (d.exponent+d.weight/2+c+k/2) (d.exponent-d.weight/2+c+k/2)

#check RealDualExteriorSegment

theorem realDualExteriorSegment : RealDualExteriorSegment := by
  intro δ d c hδ hds hd hw
  exact realDualExteriorUpper δ c _ _ ⟨hδ,hds⟩ (realDualExteriorSingleton δ d c hδ hds hd hw)
    (discreteDoubleWall hδ hds hd hw c)

end Langlands.NormalizedIntertwining.Archimedean
