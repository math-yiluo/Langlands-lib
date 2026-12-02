import Langlands.Covering.KazhdanPatterson.LeviCoverComparison
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.Group.GL.DiagonalLevi
import Langlands.Representation.Induction.NormalizerPermutationTransport
import Langlands.Representation.Aubert.General.NormalizerRegularity

/-! # Weyl twists of characters of the centre of the covered diagonal torus -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.BlockShape (singletons singletonLevi singletonLeviUnits)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {r : ℕ} {F A : Type*} [Field F] [CommGroup A]
  (σ : CentralTwoCocycle (GeneralLinear r F) A)

/-- Conjugation `x ↦ g x g⁻¹` by a lift `g` of a permutation matrix preserves the preimage of
the diagonal torus. -/
theorem conj_mem_leviPreimage_singletons {g : σ.Extension} {w : Equiv.Perm (Fin r)}
    (hg : projection σ g = GeneralLinear.permutation r F w) {x : σ.Extension}
    (hx : x ∈ leviPreimage (singletons r) σ) :
    g * x * g⁻¹ ∈ leviPreimage (singletons r) σ := by
  obtain ⟨m, hm⟩ := hx
  refine ⟨singletonLevi F (fun i => singletonLeviUnits F m (w⁻¹ i)), ?_⟩
  rw [map_mul, map_mul, map_inv, hg, ← hm]
  conv_rhs => rw [← GeneralLinear.BlockShape.singletonLevi_singletonLeviUnits F m]
  exact (GeneralLinear.BlockShape.permutation_conj_singletons_blockScalar F w _).symm

/-- Conjugation `x ↦ g⁻¹ x g` by a lift `g` of a permutation matrix preserves the preimage of
the diagonal torus. -/
theorem conj_inv_mem_leviPreimage_singletons {g : σ.Extension} {w : Equiv.Perm (Fin r)}
    (hg : projection σ g = GeneralLinear.permutation r F w) {x : σ.Extension}
    (hx : x ∈ leviPreimage (singletons r) σ) :
    g⁻¹ * x * g ∈ leviPreimage (singletons r) σ := by
  have hg' : projection σ g⁻¹ = GeneralLinear.permutation r F w⁻¹ := by
    rw [map_inv, hg, GeneralLinear.permutation_inv]
  simpa only [inv_inv] using conj_mem_leviPreimage_singletons σ hg' hx

/-- Conjugation `x ↦ g⁻¹ x g` by a lift `g` of a permutation matrix, as an automorphism of the
preimage of the diagonal torus. -/
def torusPermutationConj {g : σ.Extension} {w : Equiv.Perm (Fin r)}
    (hg : projection σ g = GeneralLinear.permutation r F w) :
    leviPreimage (singletons r) σ ≃* leviPreimage (singletons r) σ where
  toFun x := ⟨g⁻¹ * x * g, conj_inv_mem_leviPreimage_singletons σ hg x.2⟩
  invFun x := ⟨g * x * g⁻¹, conj_mem_leviPreimage_singletons σ hg x.2⟩
  left_inv x := Subtype.ext (by dsimp only; group)
  right_inv x := Subtype.ext (by dsimp only; group)
  map_mul' x y := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

@[simp]
theorem torusPermutationConj_apply_coe {g : σ.Extension} {w : Equiv.Perm (Fin r)}
    (hg : projection σ g = GeneralLinear.permutation r F w) (x : leviPreimage (singletons r) σ) :
    ((torusPermutationConj σ hg x : leviPreimage (singletons r) σ) : σ.Extension) =
      g⁻¹ * x * g :=
  rfl

/-- The conjugation depends only on the permutation, not on its lift: two lifts differ by an
element of the projection kernel, which is central. -/
theorem torusPermutationConj_eq {g g' : σ.Extension} {w : Equiv.Perm (Fin r)}
    (hg : projection σ g = GeneralLinear.permutation r F w)
    (hg' : projection σ g' = GeneralLinear.permutation r F w) :
    torusPermutationConj σ hg = torusPermutationConj σ hg' := by
  have hk : g⁻¹ * g' ∈ Subgroup.center σ.Extension := by
    apply σ.ker_projection_le_center
    rw [MonoidHom.mem_ker, map_mul, map_inv, hg, hg', inv_mul_cancel]
  refine MulEquiv.ext fun x => Subtype.ext ?_
  have hc := Subgroup.mem_center_iff.mp hk (g⁻¹ * (x : σ.Extension) * g)
  rw [torusPermutationConj_apply_coe, torusPermutationConj_apply_coe]
  calc g⁻¹ * (x : σ.Extension) * g
      = (g⁻¹ * g')⁻¹ * ((g⁻¹ * g') * (g⁻¹ * x * g)) := by group
    _ = (g⁻¹ * g')⁻¹ * ((g⁻¹ * x * g) * (g⁻¹ * g')) := by rw [hc]
    _ = g'⁻¹ * x * g' := by group

/-- The twist of a character `ω` of the centre of the torus preimage by the Weyl element `w`,
`ʷω(h) = ω(g⁻¹ h g)` for a lift `g` of the permutation matrix of `w` (Kazhdan–Patterson,
p. 59: `ʷω(h) = ω(hʷ)`). -/
def kpWeylTwist {g : σ.Extension} {w : Equiv.Perm (Fin r)}
    (hg : projection σ g = GeneralLinear.permutation r F w)
    (ω : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ) :
    Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ :=
  ω.comp (Subgroup.centerCongr (torusPermutationConj σ hg)).toMonoidHom

theorem kpWeylTwist_apply {g : σ.Extension} {w : Equiv.Perm (Fin r)}
    (hg : projection σ g = GeneralLinear.permutation r F w)
    (ω : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ)
    (z : Subgroup.center (leviPreimage (singletons r) σ)) :
    kpWeylTwist σ hg ω z = ω (Subgroup.centerCongr (torusPermutationConj σ hg) z) :=
  rfl

/-- The twist depends only on the Weyl element, not on the lift of its permutation matrix. -/
theorem kpWeylTwist_eq {g g' : σ.Extension} {w : Equiv.Perm (Fin r)}
    (hg : projection σ g = GeneralLinear.permutation r F w)
    (hg' : projection σ g' = GeneralLinear.permutation r F w)
    (ω : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ) :
    kpWeylTwist σ hg ω = kpWeylTwist σ hg' ω := by
  unfold kpWeylTwist
  rw [torusPermutationConj_eq σ hg hg']

/-- The trivial Weyl element fixes every character. -/
theorem kpWeylTwist_one {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation r F 1)
    (ω : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ) :
    kpWeylTwist σ hg ω = ω := by
  have h1 : projection σ 1 = GeneralLinear.permutation r F 1 := by rw [map_one, map_one]
  rw [kpWeylTwist_eq σ hg h1 ω]
  refine MonoidHom.ext fun z => ?_
  have hz : Subgroup.centerCongr (torusPermutationConj σ h1) z = z := by
    refine Subtype.ext (Subtype.ext ?_)
    change (1 : σ.Extension)⁻¹ * ((z : leviPreimage (singletons r) σ) : σ.Extension) * 1 = _
    group
  rw [kpWeylTwist_apply, hz]

/-- A lift of a permutation matrix normalizes the preimage of the diagonal torus. -/
theorem mem_normalizer_leviPreimage_singletons {g : σ.Extension} {w : Equiv.Perm (Fin r)}
    (hg : projection σ g = GeneralLinear.permutation r F w) :
    g ∈ Subgroup.normalizer (leviPreimage (singletons r) σ : Set σ.Extension) := by
  refine Subgroup.mem_normalizer_iff''.mpr fun x => ⟨conj_inv_mem_leviPreimage_singletons σ hg,
    fun hx => ?_⟩
  simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using
    conj_mem_leviPreimage_singletons σ hg hx

/-- When the cover is a topological group, the Weyl twist is the Library's central character of
the normalizer conjugate, for the lift viewed as an element of the normalizer. -/
theorem kpWeylTwist_eq_normalizerConjugateCentralCharacter [TopologicalSpace σ.Extension]
    [IsTopologicalGroup σ.Extension] {g : σ.Extension} {w : Equiv.Perm (Fin r)}
    (hg : projection σ g = GeneralLinear.permutation r F w)
    (ω : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ) :
    kpWeylTwist σ hg ω = Aubert.General.normalizerConjugateCentralCharacter
      ⟨g, mem_normalizer_leviPreimage_singletons σ hg⟩ ω :=
  rfl

/-- Kazhdan–Patterson's regularity (p. 61): `ʷω ≠ ω` for every Weyl element `w ≠ 1`. -/
def IsKPRegular (ω : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ) : Prop :=
  ∀ (w : Equiv.Perm (Fin r)) (g : σ.Extension)
    (hg : projection σ g = GeneralLinear.permutation r F w),
    w ≠ 1 → kpWeylTwist σ hg ω ≠ ω

end Langlands.KazhdanPatterson
