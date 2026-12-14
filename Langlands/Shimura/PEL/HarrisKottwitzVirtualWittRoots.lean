import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittFixed
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Cyclotomic coefficient fields in rational Witt vectors -/

noncomputable section

open Langlands.BaseChange Langlands.DieudonneModule Polynomial

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "QW" => FractionRing (WittVector p k)
local notation "σ" => WittVector.FractionRing.frobenius p k
local notation "pad" => padicToWittFraction p k

private theorem teich (m : ℕ) (a : k) (ha : IsPrimitiveRoot a m) :
    ∃ b : QW, IsPrimitiveRoot b m ∧ σ b = b ^ p := by
  have hinj : Function.Injective (WittVector.teichmuller p : k →* W) := by
    intro x y he
    simpa only [WittVector.teichmuller_coeff_zero] using congrArg (fun w : W => w.coeff 0) he
  let w := WittVector.teichmuller p a
  refine ⟨algebraMap W QW w, (ha.map_of_injective hinj).map_of_injective
    (IsFractionRing.injective W QW), ?_⟩
  rw [← map_pow]
  refine (IsFractionRing.ringEquivOfRingEquiv_algebraMap (WittVector.frobeniusEquiv p k) w).trans ?_
  change algebraMap W QW (WittVector.frobenius w) = _
  rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller, frobenius_def, map_pow]

variable [IsAlgClosed k] {J : Type} [Field J] [Algebra ℚ_[p] J] {r : ℕ} (f : J ≃ₐ[ℚ_[p]] J)

/-- A primitive root generating the extension, on which the prescribed
arithmetic automorphism acts by the `p`-th power. -/
structure RootGenerator (m : ℕ) where
  root : J
  primitive : IsPrimitiveRoot root m
  generates : Algebra.adjoin ℚ_[p] ({root} : Set J) = ⊤
  action : f root = root ^ p

/-- A cyclotomic generator of order prime to `p` gives the required periodic
embedding, with the specified Frobenius convention. -/
def ofRootGenerator (hf : IsCyclicAlgebra f r) {m : ℕ} [NeZero m] (hm : ¬ p ∣ m)
    (g : RootGenerator p f m) : PeriodicEmbedding p k f r := by
  letI : Algebra ℚ_[p] QW := (pad).toAlgebra
  haveI : NeZero (m : k) := ⟨fun h => hm ((CharP.cast_eq_zero_iff k p m).mp h)⟩
  let a := (HasEnoughRootsOfUnity.exists_isPrimitiveRoot k m).choose
  have ha := (HasEnoughRootsOfUnity.exists_isPrimitiveRoot k m).choose_spec
  let b := (teich p k m a ha).choose
  have hb := (teich p k m a ha).choose_spec.1
  have hbσ := (teich p k m a ha).choose_spec.2
  haveI : IsCyclotomicExtension {m} ℚ_[p] J := by
    refine (IsCyclotomicExtension.iff_singleton m ℚ_[p] J).mpr ⟨⟨_, g.primitive⟩, fun x => ?_⟩
    apply Algebra.adjoin_mono (s := ({g.root} : Set J)) _
    · rw [g.generates]; trivial
    · exact Set.singleton_subset_iff.mpr g.primitive.pow_eq_one
  haveI : IsSplittingField ℚ_[p] J (Polynomial.X ^ m - 1) :=
    IsCyclotomicExtension.isSplittingField_X_pow_sub_one m ℚ_[p] J
  have hs : Splits (Polynomial.map (algebraMap ℚ_[p] QW) (Polynomial.X ^ m - 1)) := by
    simpa using X_pow_sub_one_splits hb
  let i : J →ₐ[ℚ_[p]] QW := IsSplittingField.lift J (Polynomial.X ^ m - 1) hs
  let s : QW →ₐ[ℚ_[p]] QW :=
    { (σ).toRingHom with commutes' := frobenius_padicToWittFraction p k }
  have he : i.comp f.toAlgHom = s.comp i := by
    apply AlgHom.ext_of_adjoin_eq_top g.generates
    rintro x (rfl : x = g.root)
    change i (f g.root) = σ (i g.root)
    rw [g.action, map_pow]
    obtain ⟨n, -, hn⟩ := hb.eq_pow_of_pow_eq_one (show (i g.root) ^ m = 1 by
      rw [← map_pow, g.primitive.pow_eq_one, map_one])
    rw [← hn, map_pow, hbσ, pow_right_comm]
  exact ofEquivariant p k f hf i.toRingHom i.commutes (DFunLike.congr_fun he)

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt
