import Langlands.BaseChange.Unitary.UnramifiedIntertwiningGroupoid
import Langlands.BaseChange.Unitary.UnramifiedNormalizedIntertwinerReduction

/-! # Transport of scalarity by the normalized intertwining groupoid -/

noncomputable section
open Filter Langlands.Group.RelativeWeyl
namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u
variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} {D : RationalRootModel M R}
  {χ ψ ξ : B.UnramifiedCharacter}

private lemma character_mul {w v : B.W} (hw : ξ.toMonoidHom = ψ.weylCharacter w)
    (hv : ψ.toMonoidHom = χ.weylCharacter v) : ξ.toMonoidHom = χ.weylCharacter (w * v) := by
  rw [hw]
  apply MonoidHom.ext
  intro t
  simp only [BorelData.UnramifiedCharacter.weylCharacter, hv, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, mul_inv_rev, map_mul, MulAut.mul_apply]

private lemma character_one (χ : B.UnramifiedCharacter) : χ.toMonoidHom = χ.weylCharacter 1 := by
  ext t
  simp [BorelData.UnramifiedCharacter.weylCharacter]

private lemma character_inv {w : B.W} (hw : ψ.toMonoidHom = χ.weylCharacter w) :
    χ.toMonoidHom = ψ.weylCharacter w⁻¹ := by
  apply MonoidHom.ext
  intro t
  simp only [BorelData.UnramifiedCharacter.weylCharacter, hw, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, inv_inv, map_inv, MulAut.inv_apply_self]

lemma exists_weyl_translate (R : RootData T) (χ : B.UnramifiedCharacter) (w : B.W) :
    ∃ ψ : B.UnramifiedCharacter, ψ.toMonoidHom = χ.weylCharacter w := by
  refine ⟨⟨χ.weylCharacter w, ?_⟩, rfl⟩
  intro t ht
  change χ.toMonoidHom (torusAction B.borel.M w⁻¹ t) = 1
  apply χ.trivial_on_level
  rw [← T.ker_valuation] at ht ⊢
  rw [MonoidHom.mem_ker, R.valuation_equivariant, show T.valuation t = 1 from ht, map_one]

lemma rankOneScalar_translate {w : B.W} {i j : Fin R.count}
    (hw : ψ.toMonoidHom = χ.weylCharacter w) (hk : R.kind j = R.kind i)
    (hc : R.action w (Multiplicative.ofAdd (R.coroot i)) = Multiplicative.ofAdd (R.coroot j)) :
    RankOneScalar R ψ j ↔ RankOneScalar R χ i := by
  let a := torusAction B.borel.M w⁻¹ (T.atUniformizer (R.coroot j))
  let b := T.atUniformizer (R.coroot i)
  have he : T.valuation a = T.valuation b := by
    unfold a b TorusCoordinates.atUniformizer
    rw [R.valuation_equivariant, T.valuation_uniformizer, T.valuation_uniformizer, ← hc,
      map_inv, MulAut.inv_apply_self]
  have h : a * b⁻¹ ∈ B.torusLevel.subgroup := by
    rw [← T.ker_valuation, MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
  have hz : R.z ψ j = R.z χ i := by
    unfold RootData.z
    rw [hw]
    have heq : χ.toMonoidHom (a * b⁻¹) = 1 := χ.trivial_on_level h
    rw [map_mul, map_inv, mul_inv_eq_one] at heq
    exact congrArg Units.val heq
  unfold RankOneScalar
  rw [hk, hz]

lemma stabilizer_conjugate {w s t : B.W} (hw : ψ.toMonoidHom = χ.weylCharacter w)
    (hs : s ∈ χ.stabilizer) (he : w * s * w⁻¹ = t) : t ∈ ψ.stabilizer := by
  change χ.weylCharacter s = χ.toMonoidHom at hs
  change ψ.weylCharacter t = ψ.toMonoidHom
  rw [← he]
  exact (character_mul (character_mul hw hs.symm) (character_inv hw)).symm

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

private lemma scalar_transport {A : Endomorphism χ} {C : Endomorphism ψ} (L : WeylIntertwiner χ ψ)
    (hb : Function.Bijective L) (he : ∀ f, L (A f) = C (L f)) :
    (∃ z : ℂ, A = z • Representation.IntertwiningMap.id _) ↔
      ∃ z : ℂ, C = z • Representation.IntertwiningMap.id _ := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z, Representation.IntertwiningMap.ext (LinearMap.ext fun g => ?_)⟩
    obtain ⟨f, rfl⟩ := hb.2 g
    change C (L f) = z • L f
    rw [← he, ← map_smul]
    rfl
  · rintro ⟨z, rfl⟩
    refine ⟨z, Representation.IntertwiningMap.ext (LinearMap.ext fun f => hb.1 ?_)⟩
    change L (A f) = L (z • f)
    rw [he, map_smul]
    rfl

private lemma eq_groupoid (hI : UnramifiedBorelIwasawaDecomposition M) {s : B.W}
    {A C : Endomorphism χ} (hA : IsNormalizedSelfIntertwiner R χ s A)
    (hC : HasUniformIntertwiningLimit R s χ χ C) : A = C := by
  obtain ⟨n, ν, hn, hν, hA⟩ := hA
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply principalSeries_eq_of_eval_level hI
  intro κ
  obtain ⟨fs, hflat, -, hlim⟩ := hA f
  exact tendsto_nhds_unique (hlim κ) ((hC n ν hn hν f fs hflat).2 κ)

set_option maxHeartbeats 650000 in
/-- Conjugate stabilizer elements have the same scalarity test at the corresponding
unitary parameters. -/
theorem normalized_scalar_conjugate (hI : UnramifiedBorelIwasawaDecomposition M)
    (hG : UnramifiedIntertwiningGroupoid R M D) {w s t : B.W}
    (hw : ψ.toMonoidHom = χ.weylCharacter w) (hχ : χ.IsUnitary) (hψ : ψ.IsUnitary)
    (hs : s ∈ χ.stabilizer) (he : w * s * w⁻¹ = t) {A : Endomorphism χ} {C : Endomorphism ψ}
    (hA : IsNormalizedSelfIntertwiner R χ s A) (hC : IsNormalizedSelfIntertwiner R ψ t C) :
    (∃ z : ℂ, A = z • Representation.IntertwiningMap.id _) ↔
      ∃ z : ℂ, C = z • Representation.IntertwiningMap.id _ := by
  obtain ⟨J, hlim, -, hid, hmul⟩ := hG
  have hcomp (a b c : B.W) (η θ ρ : B.UnramifiedCharacter)
      (ha : ρ.toMonoidHom = θ.weylCharacter a) (hb : θ.toMonoidHom = η.weylCharacter b)
      (hc : ρ.toMonoidHom = η.weylCharacter c) (hab : a * b = c) (hη : η.IsUnitary)
      (f : B.principalSeries η) : J a θ ρ ha (J b η θ hb f) = J c η ρ hc f := by
    subst c
    rw [hmul a b η θ ρ ha hb hc hη]
    rfl
  have ht := stabilizer_conjugate hw hs he
  change ψ.weylCharacter t = ψ.toMonoidHom at ht
  change χ.weylCharacter s = χ.toMonoidHom at hs
  have hi := character_inv hw
  rw [eq_groupoid hI hA (hlim s χ χ hs.symm hχ), eq_groupoid hI hC (hlim t ψ ψ ht.symm hψ)]
  apply scalar_transport (J w χ ψ hw)
  · have hl : Function.LeftInverse (J w⁻¹ ψ χ hi) (J w χ ψ hw) := by
      intro f
      rw [hcomp _ _ 1 _ _ _ hi hw (character_one χ) (inv_mul_cancel _) hχ, hid _ _ hχ]
      rfl
    have hr : Function.RightInverse (J w⁻¹ ψ χ hi) (J w χ ψ hw) := by
      intro f
      rw [hcomp _ _ 1 _ _ _ hw hi (character_one ψ) (mul_inv_cancel _) hψ, hid _ _ hψ]
      rfl
    exact ⟨hl.injective, hr.surjective⟩
  · intro f
    have hc := character_mul hw hs.symm
    exact (hcomp _ _ _ _ _ _ hw hs.symm hc rfl hχ f).trans
      (hcomp _ _ _ _ _ _ ht.symm hw hc (by rw [← he, inv_mul_cancel_right]) hχ f).symm

end Langlands.BaseChange.Unitary.PrincipalSeries
