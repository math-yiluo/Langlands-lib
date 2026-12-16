import Langlands.Covering.KazhdanPatterson.KPDoubleCentralizerSupport
import Langlands.Covering.KazhdanPatterson.KPPrimaryPowerFiber
import Langlands.Group.GL.BlockIwahoriDefinitions
import Langlands.Representation.CuspidalSupport.MinimalConjugatingCosetsProof

/-! # Good rational elements in the preimage of a standard Levi -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NumberField Global Geometric
open scoped Classical
attribute [local instance] trivialCoefficientAction

variable {r n : ℕ} {c : ℤ} (B : BlockShape r)

/-- The block scalars with entries two and one detect the Levi even over a ring
with zero divisors, provided two is invertible. -/
theorem mem_levi_of_commute_blockScalar {R : Type*} [CommRing R] (hu : IsUnit (2 : R))
    {g : GeneralLinear r R} (hg : ∀ a, Commute (B.blockScalar R a) g) :
    g ∈ B.leviSubgroup R := by
  apply (CuspidalSupport.levi_mem_iff B g).mpr
  intro i j hij
  obtain ⟨⟨k, x⟩, rfl⟩ := B.indexEquiv.surjective i
  obtain ⟨⟨l, y⟩, rfl⟩ := B.indexEquiv.surjective j
  change blockIndex B (B.index k x) ≠ blockIndex B (B.index l y) at hij
  have hkl : k ≠ l := fun he =>
    hij ((blockIndex_index B k x).trans (he.trans (blockIndex_index B l y).symm))
  let a : Fin B.length → Rˣ := fun t => if t = k then hu.unit else 1
  have he := congrArg (fun z : GeneralLinear r R => z (B.index k x) (B.index l y)) (hg a).eq
  rw [B.blockScalar_mul_apply, B.mul_blockScalar_apply,
    show (a k : R) = 2 by simp [a], show (a l : R) = 1 by simp [a, hkl.symm],
    mul_one, two_mul] at he
  exact add_right_cancel (he.trans (zero_add _).symm)

theorem blockScalar_commute_of_mem_levi {R : Type*} [CommRing R] {g : GeneralLinear r R}
    (hg : g ∈ B.leviSubgroup R) (a : Fin B.length → Rˣ) : Commute (B.blockScalar R a) g := by
  obtain ⟨x, rfl⟩ := hg
  exact (show Commute (B.blockScalarLevi R a) x from B.blockScalarLevi_commute R a x).map
    (B.leviEmbedding R)

/-- A root in the characteristic polynomial algebra gives simultaneous roots
in all blocks, with no restriction on the block sizes. -/
theorem levi_root_of_charpolyPower {F : Type*} [Field F] [CharZero F] [NeZero n]
    (g : B.Levi F) (hg : kpCharpolyPower n (B.leviEmbedding F g)) :
    ∃ x : B.Levi F, x ^ n = g := by
  obtain ⟨w, hw, _, hc⟩ := hg.exists_root
  have hm : w ∈ B.leviSubgroup F := by
    apply mem_levi_of_commute_blockScalar B (isUnit_iff_ne_zero.mpr (by norm_num))
    intro a
    exact hc _ (blockScalar_commute_of_mem_levi B ⟨g, rfl⟩ a)
  obtain ⟨x, rfl⟩ := hm
  exact ⟨x, B.leviEmbedding_injective F (by rw [map_pow, hw])⟩

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] [NeZero n] {hζ : (primitiveRoots n K).Nonempty}
  (C : KPTraceCoverData hζ r c)
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "A" => AdeleRing (𝓞 K) K
local notation "hρ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor

/-- Goodness of the rational lift tested in the preimage of the adelic Levi. -/
def goodLevi (x : B.Levi K) : Prop :=
  ∀ y, P y ∈ B.leviSubgroup A →
    Commute (P y) (P (C.rationalLift (B.leviEmbedding K x))) →
      Commute y (C.rationalLift (B.leviEmbedding K x))

theorem goodLevi_iff_good (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c) (x : B.Levi K) :
    C.goodLevi B x ↔ IsGoodCoverElement P (C.rationalLift (B.leviEmbedding K x)) := by
  refine ⟨?_, fun h y _ => h y⟩
  intro h
  apply (C.good_iff_doubleCentralizer hr h1 _).mpr
  intro y hy
  apply h y _ (hy _ (Commute.refl _)).symm
  have hu : IsUnit (2 : A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (show (2 : K) ≠ 0 by norm_num)).map (algebraMap K A)
  apply mem_levi_of_commute_blockScalar B hu
  intro a
  apply hy
  rw [hρ]
  apply blockScalar_commute_of_mem_levi
  apply (CuspidalSupport.levi_mem_iff B _).mpr
  intro i j hij
  rw [AdelicGL.rational_apply,
    (CuspidalSupport.levi_mem_iff B (B.leviEmbedding K x)).mp ⟨x, rfl⟩ i j hij, map_zero]

/-- Under the ambient rank assumption, rational goodness in the Levi is
exactly the existence of a rational root in the Levi. -/
theorem goodLevi_iff_pow (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c) (g : B.Levi K) :
    C.goodLevi B g ↔ ∃ x : B.Levi K, x ^ n = g := by
  rw [C.goodLevi_iff_good B hr h1]
  constructor
  · intro hg
    exact levi_root_of_charpolyPower B g (C.charpolyPower_of_good hr h1 _ hg)
  · rintro ⟨x, rfl⟩
    exact (C.good_iff_pow hr h1 _).mpr ⟨B.leviEmbedding K x, (map_pow _ _ _).symm⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
