import Langlands.Covering.KazhdanPatterson.KPLeviBlockInduction
import Langlands.Covering.KazhdanPatterson.KPTraceFiniteCoordinates
import Langlands.Covering.KazhdanPatterson.CoveredLeviIndividualBlock
import Langlands.Covering.KazhdanPatterson.KPExceptionalLocalComponentProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationFinitePlace

/-! # Localizing determinant-power blocks in the adelic cover -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open GeneralLinear NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (inl projection sectionMap range_inl_eq_ker_projection)
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

section Uniqueness
variable {F A D G : Type} [Field F] [CommGroup A] [CommGroup D] [Group G] {s n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear s F) A} {τ : CentralTwoCocycle G D}
  (f g : σ.Extension →* τ.Extension)

/-- The difference of two lifts of the same map as a coefficient character. -/
def liftRatio (hp : ∀ x, (f x).right = (g x).right) : σ.Extension →* D where
  toFun x := (f x).left / (g x).left
  map_one' := by rw [map_one, map_one, div_self']
  map_mul' x y := by
    rw [map_mul, map_mul]
    change ((f x).left * (f y).left * τ ((f x).right, (f y).right)) /
      ((g x).left * (g y).left * τ ((g x).right, (g y).right)) = _
    rw [hp, hp, mul_div_mul_right_eq_div, div_mul_div_comm]

/-- Lifts agreeing over the identity and after projection agree on the
preimage of the determinant-power subgroup. -/
theorem eq_on_determinantPower_of_lifts (hn : (n : F) ≠ 0) (hs : 0 < s)
    (hD : ∀ a : D, a ^ n = 1) (hp : ∀ x, (f x).right = (g x).right)
    (hi : ∀ a, f (inl σ a) = g (inl σ a)) (x : σ.Extension)
    (hx : x.right ∈ determinantPowerSubgroup n s F) : f x = g x := by
  let δ := liftRatio f g hp
  have hk : (projection σ).ker ≤ δ.ker := by
    rw [← range_inl_eq_ker_projection]
    rintro _ ⟨a,rfl⟩
    change (f (inl σ a)).left / (g (inl σ a)).left = 1
    rw [hi, div_self']
  let χ := (projection σ).liftOfRightInverseAux (sectionMap σ) (fun _ => rfl) δ hk
  have he : χ.comp (determinantPowerSubgroup n s F).subtype = 1 := by
    apply determinantPowerSubgroup_hom_ext hn hs
    intro y
    change χ (y ^ n) = 1
    rw [map_pow, hD]
  have he' : χ (projection σ x) = 1 := DFunLike.congr_fun he ⟨x.right, hx⟩
  rw [show χ (projection σ x) = δ x from MonoidHom.liftOfRightInverseAux_comp_apply
    (projection σ) (sectionMap σ) (fun _ => rfl) δ hk x] at he'
  exact NormalizedTwoCocycle.Extension.ext (div_eq_one.mp he') (hp x)

end Uniqueness

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r k : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c) (v : Global.FinitePlace K)
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "σ" Y:arg => kpFinitePlaceTwistedCocycle hζ v c (KPTraceCoverData.hc Y) (KPTraceCoverData.ρ Y)
local notation "E" Y:arg => (KPTraceCoverData.datum Y).cocycle

/-- The one-place homomorphism in twisted coordinates. -/
abbrev twistedEmbedding : (σ C).Extension →* (E C).Extension :=
  kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs

open private twisted_right from Langlands.Covering.KazhdanPatterson.KPTraceFiniteCoordinates

theorem twistedEmbedding_right_self (x : (σ C).Extension) :
    (C.twistedEmbedding v x).right (.inl v) = x.right :=
  (kpFinitePlaceAdelicEmbedding_right_self hζ c C.hc C.ρ C.hJ C.s C.hs v
    (kpFinitePlaceTwistedCoverEquiv hζ v c C.hc C.ρ x)).trans (twisted_right C v x)

theorem twistedEmbedding_right_of_ne (x : (σ C).Extension) {w : NumberFieldPlace K}
    (hw : w ≠ .inl v) : (C.twistedEmbedding v x).right w = 1 :=
  kpFinitePlaceAdelicEmbedding_right_of_ne hζ c C.hc C.ρ C.hJ C.s C.hs v
    (kpFinitePlaceTwistedCoverEquiv hζ v c C.hc C.ρ x) hw

theorem twistedEmbedding_inl (a : rootsOfUnity n Fv) :
    C.twistedEmbedding v (inl (σ C) a) = inl (E C) ((kpFinitePlaceCoefficientEquiv hζ v).symm a) := by
  have he : kpFinitePlaceTwistedCoverEquiv hζ v c C.hc C.ρ (inl _ a) = inl _ a :=
    NormalizedTwoCocycle.Extension.ext (mul_one a) rfl
  rw [twistedEmbedding, kpFinitePlaceTwistedAdelicEmbedding, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, he, WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding_inl]

variable {l : Fin k → ℕ} (hs : ∑ i, (l i + 1) = r+1)
  (X : ∀ i, KPTraceCoverData hζ (l i + 1) c)
local notation "L" => kpLeviShape l hs
local notation "κ" => (fun i : Fin k => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 (X i).hc (X i).ρ)
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "b" m:arg => coveredLeviBlockInclusion L (σ C) κ Hv c m

/-- On determinant powers the actual adelic block equivalence and any
local Levi comparison give the same image in the adelic cover. -/
theorem fullBlockEquiv_twistedEmbedding
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle L κ Hv c) (σ C) (MonoidHom.id _)
      ((L).leviEmbedding Fv)) (i : Fin k) (x : (σ (X i)).Extension)
    (hx : x.right ∈ determinantPowerSubgroup n (l i + 1) Fv) :
    (C.fullBlockEquiv L X (Nat.succ_pos r) i ((X i).twistedEmbedding v x)).val.val =
      C.twistedEmbedding v ((b m) i x).val := by
  let f := (C.rationalAdelicBlock L X (Nat.succ_pos r) i).comp ((X i).twistedEmbedding v)
  let g := (C.twistedEmbedding v).comp ((leviPreimage L (σ C)).subtype.comp ((b m) i))
  refine eq_on_determinantPower_of_lifts f g (kpFinitePlace_natCast_ne_zero (n := n) v)
    (Nat.succ_pos (l i)) coefficient_pow ?_ ?_ x hx
  · intro y
    change (C.rationalAdelicBlock L X (Nat.succ_pos r) i ((X i).twistedEmbedding v y)).right =
      (C.twistedEmbedding v ((b m) i y).val).right
    ext w : 1
    rw [rationalAdelicBlock_right]
    by_cases hw : w = Sum.inl v
    · subst w
      rw [twistedEmbedding_right_self, twistedEmbedding_right_self]
      rfl
    · rw [twistedEmbedding_right_of_ne _ v _ hw, twistedEmbedding_right_of_ne _ v _ hw, map_one]
  · intro a
    have hb : ((b m) i (inl (σ (X i)) a)).val = inl (σ C) a := by
      have ht : twistedBlockInclusion L κ Hv c i (inl (σ (X i)) a) = inl _ a :=
        NormalizedTwoCocycle.Extension.ext rfl (map_one (leviBlockInclusion L i))
      change m.toMonoidHom (twistedBlockInclusion L κ Hv c i (inl (σ (X i)) a)) = _
      rw [ht, m.toMonoidHom_inl]
      rfl
    change C.rationalAdelicBlock L X (Nat.succ_pos r) i ((X i).twistedEmbedding v (inl _ a)) =
      C.twistedEmbedding v ((b m) i (inl (σ (X i)) a)).val
    rw [hb, twistedEmbedding_inl, rationalAdelicBlock_inl, twistedEmbedding_inl]

end KPTraceCoverData
end Langlands.KazhdanPatterson
