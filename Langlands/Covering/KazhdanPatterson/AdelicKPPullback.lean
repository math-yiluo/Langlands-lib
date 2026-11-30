import Langlands.Covering.KazhdanPatterson.AdelicCocycle
import Langlands.Covering.KazhdanPatterson.Pullback

/-! # The determinant twist and rational descent in the adelic cover -/

namespace Langlands.KazhdanPatterson

open Filter Function Set
open Matrix (SpecialLinearGroup)
open NormalizedTwoCocycle.Extension (projection)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

variable {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)] {A : Type*} [CommGroup A] {r : ℕ}
  {J : ∀ i, Subgroup (SpecialLinearGroup (Fin (r + 1)) (R i))}
  {K : ∀ i, Subgroup (GeneralLinear r (R i))}
  (hJ : ∀ i, MapsTo (determinantEmbedding : GeneralLinear r (R i) →* _) (K i) (J i))

/-- The determinant embedding at every place, on the actual restricted products. -/
def adelicDeterminantEmbedding :
    (Πʳ i, [GeneralLinear r (R i), K i]) →*
      (Πʳ i, [SpecialLinearGroup (Fin (r + 1)) (R i), J i]) :=
  RestrictedProduct.mapAlongMonoidHom _ _ id tendsto_id
    (fun _ => determinantEmbedding) (Eventually.of_forall hJ)

@[simp]
theorem adelicDeterminantEmbedding_apply (g : Πʳ i, [GeneralLinear r (R i), K i]) (i : ι) :
    adelicDeterminantEmbedding hJ g i = determinantEmbedding (g i) := rfl

variable (D : RestrictedProductCocycleData J A)
  (H : ∀ i, (R i)ˣ →* (R i)ˣ →* A) (c : ℤ)
  (hH : ∀ i (g h : K i), H i (GeneralLinear.determinant g.val) (GeneralLinear.determinant h.val) = 1)

/-- The adelic determinant pullback with twist exponent `c + 1`: the product of the direct
determinant pullbacks of the supplied level-normalized local SL cocycles, each multiplied by the
determinant symbol `H i` to the power `c + 1`. No relation between the supplied SL cocycles and
the pairings `H i` is assumed. When the pairings are the Hilbert symbols and the local SL cocycles
represent the corresponding Hilbert-symbol extensions, each local cocycle represents the local
extension with Kazhdan–Patterson parameter `c`. Identifying the assembled extension with the global
one of Kazhdan–Patterson §0.2 further needs the fields to be the completions of one global field
and the levels and their lifts to be the integral levels and canonical lifts at almost every
place. -/
def adelicKPCocycleData : RestrictedProductCocycleData K A where
  localCocycle i := kpPullbackCocycle (D.localCocycle i) (H i) c
  trivialOn i g h := by
    change D.localCocycle i (determinantEmbedding g.val, determinantEmbedding h.val) *
      determinantTwist (H i) (c + 1) (g.val, h.val) = 1
    rw [D.trivialOn i ⟨_, hJ i g.property⟩ ⟨_, hJ i h.property⟩,
      determinantTwist_apply, hH, one_zpow, mul_one]

/-- The global determinant twist is the power of the product of the local symbols. -/
theorem adelicKPCocycleData_apply (g h : Πʳ i, [GeneralLinear r (R i), K i]) :
    (adelicKPCocycleData hJ D H c hH).cocycle (g, h) =
      D.cocycle (adelicDeterminantEmbedding hJ g, adelicDeterminantEmbedding hJ h) *
        (∏ᶠ i, H i (GeneralLinear.determinant (g i)) (GeneralLinear.determinant (h i))) ^ (c + 1) := by
  let a (i : ι) := D.localCocycle i (determinantEmbedding (g i), determinantEmbedding (h i))
  let b (i : ι) := H i (GeneralLinear.determinant (g i)) (GeneralLinear.determinant (h i))
  have ha : HasFiniteMulSupport a := eventually_cofinite.mp <| by
    filter_upwards [g.eventually, h.eventually] with i hg hi
    exact D.trivialOn i ⟨_, hJ i hg⟩ ⟨_, hJ i hi⟩
  have hb : HasFiniteMulSupport b := eventually_cofinite.mp <| by
    filter_upwards [g.eventually, h.eventually] with i hg hi
    exact hH i ⟨_, hg⟩ ⟨_, hi⟩
  have hpow : HasFiniteMulSupport (fun i => b i ^ (c + 1)) := hb.zpow (c + 1)
  change (∏ᶠ i, a i * b i ^ (c + 1)) = (∏ᶠ i, a i) * (∏ᶠ i, b i) ^ (c + 1)
  calc
    (∏ᶠ i, a i * b i ^ (c + 1)) = (∏ᶠ i, a i) * ∏ᶠ i, b i ^ (c + 1) :=
      finprod_mul_distrib ha hpow
    _ = _ := congrArg ((∏ᶠ i, a i) * ·) ((zpowGroupHom (c + 1)).map_finprod hb).symm

variable {Q : Type*} [Group Q] (d : Q →* (Πʳ i, [GeneralLinear r (R i), K i]))
  (s : Q →* D.cocycle.Extension)
  (hs : ∀ g, (s g).right = adelicDeterminantEmbedding hJ (d g))
  (hrec : ∀ g h : Q,
    (∏ᶠ i, H i (GeneralLinear.determinant (d g i)) (GeneralLinear.determinant (d h i))) = 1)

/-- A split special-linear diagonal lifts the linear diagonal when the rational determinant
twist vanishes by the product formula. -/
def adelicKPRationalLift : Q →* (adelicKPCocycleData hJ D H c hH).cocycle.Extension where
  toFun g := ⟨(s g).left, d g⟩
  map_one' := by
    apply NormalizedTwoCocycle.Extension.ext
    · change (s 1).left = 1
      rw [map_one]
      rfl
    · exact d.map_one
  map_mul' g h := by
    apply NormalizedTwoCocycle.Extension.ext
    · change (s (g * h)).left = (s g).left * (s h).left *
        (adelicKPCocycleData hJ D H c hH).cocycle (d g, d h)
      rw [adelicKPCocycleData_apply, hrec, one_zpow, mul_one, ← hs, ← hs, map_mul s]
      rfl
    · exact d.map_mul g h

@[simp]
theorem adelicKPRationalLift_projection (g : Q) :
    projection (adelicKPCocycleData hJ D H c hH).cocycle
      (adelicKPRationalLift hJ D H c hH d s hs hrec g) = d g := rfl

theorem adelicKPRationalLift_injective (hd : Injective d) :
    Injective (adelicKPRationalLift hJ D H c hH d s hs hrec) := by
  intro g h he
  apply hd
  exact congrArg NormalizedTwoCocycle.Extension.right he

end Langlands.KazhdanPatterson
