import Langlands.BaseChange.Unitary.KottwitzUnitOrbitalIntegral

/-! Kottwitz's correspondence and the bijection on classes with fixed cosets. -/

namespace Langlands.BaseChange.Unitary

open Langlands.TraceFormula KottwitzCyclic

universe u

variable {A : Type u} [Group A]

namespace KottwitzLevel

variable (D : KottwitzLevel A) (t : KottwitzTwist D.l)

local notation "ι" => base D.σ
local notation "s" => cycle D.σ

private theorem sameOrdinary {γ : D.G} {δ δ' : D.GE}
    (h : D.corresponds t γ δ) (h' : D.corresponds t γ δ') :
    IsTwistedConjugate ⊤ (D.theta t).toMonoidHom δ δ' := by
  obtain ⟨c, hc, hδ⟩ := h
  obtain ⟨c', hc', hδ'⟩ := h'
  have hσc : (D.σ ^ D.l) c = c * (γ : A) ^ t.a := by rw [hc]; group
  have hσc' : (D.σ ^ D.l) c' = c' * (γ : A) ^ t.a := by rw [hc']; group
  let x : D.GE := ⟨c * c'⁻¹, by
    change (D.σ ^ D.l) (c * c'⁻¹) = c * c'⁻¹
    rw [map_mul, map_inv, hσc, hσc']
    group⟩
  refine ⟨x, Subgroup.mem_top _, Subtype.ext ?_⟩
  change (c * c'⁻¹)⁻¹ * (δ : A) * (D.σ ^ t.j) (c * c'⁻¹) = (δ' : A)
  rw [hδ, hδ']
  simp only [map_mul, map_inv]
  group

private theorem sameTwisted {γ γ' : D.G} {δ : D.GE}
    (h : D.corresponds t γ δ) (h' : D.corresponds t γ' δ) :
    IsTwistedConjugate ⊤ (MonoidHom.id D.G) γ γ' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  have eqCyc := ((D.correspondsThrough_iff_inverseWords t _ _ _).mp hc).2.trans
    ((D.correspondsThrough_iff_inverseWords t _ _ _).mp hc').2.symm
  let z := c⁻¹ * c'
  have hcomm : Commute (ι z) (s 1) := by
    change ι z * s 1 = s 1 * ι z
    simp only [z, map_mul, map_inv]
    calc
      (ι c)⁻¹ * ι c' * s 1 = (ι c)⁻¹ * (MulAut.conj (ι c') (s 1)) * ι c' := by
        rw [MulAut.conj_apply]
        group
      _ = (ι c)⁻¹ * (MulAut.conj (ι c) (s 1)) * ι c' := by rw [← eqCyc]
      _ = s 1 * ((ι c)⁻¹ * ι c') := by rw [MulAut.conj_apply]; group
  have hfix : D.σ z = z := by
    have he := (commute_base_cycle_iff D.σ _ _).mp hcomm
    rwa [zpow_one] at he
  refine ⟨⟨z, hfix⟩, Subgroup.mem_top _, Subtype.ext ?_⟩
  change z⁻¹ * (γ : A) * z = (γ' : A)
  have hnorm := (D.norm_eq_conj t hc).symm.trans (D.norm_eq_conj t hc')
  calc
    z⁻¹ * (γ : A) * z = c'⁻¹ * (c * (γ : A) * c⁻¹) * c' := by dsimp [z]; group
    _ = (γ' : A) := by rw [hnorm]; group

private theorem ordinaryConjugate {γ : D.G} {δ : D.GE} (x : D.G)
    (h : D.corresponds t γ δ) : D.corresponds t (twistedConj (MonoidHom.id D.G) x γ) δ := by
  obtain ⟨c, hA, hB⟩ := h
  let z : A := x
  have hz : D.σ ∈ MulAction.stabilizer (MulAut A) z := x.property
  have hpow (n : ℤ) : (D.σ ^ n) z = z := (MulAction.stabilizer _ z).zpow_mem hz n
  have hl : (D.σ ^ D.l) z = z := by simpa only [zpow_natCast] using hpow D.l
  have hconj (n : ℤ) : (z⁻¹ * (γ : A) * z) ^ n = z⁻¹ * (γ : A) ^ n * z := by
    simpa only [MulAut.conj_apply, inv_inv] using (map_zpow (MulAut.conj z⁻¹) (γ : A) n).symm
  refine ⟨c * z, ?_, ?_⟩
  · change (z⁻¹ * (γ : A) * z) ^ t.a = (c * z)⁻¹ * (D.σ ^ D.l) (c * z)
    rw [hconj, hA, mul_inv_rev, map_mul, hl]
    group
  · change (δ : A) = c * z * (z⁻¹ * (γ : A) * z) ^ t.b * (D.σ ^ t.j) (c * z)⁻¹
    rw [hconj, hB, mul_inv_rev, map_mul]
    simp only [map_inv, hpow]
    group

private theorem twistedConjugate {γ : D.G} {δ : D.GE} (x : D.GE)
    (h : D.corresponds t γ δ) : D.corresponds t γ (twistedConj (D.theta t).toMonoidHom x δ) := by
  obtain ⟨c, hA, hB⟩ := h
  let z : A := x
  have hz : (D.σ ^ D.l) z = z := x.property
  refine ⟨z⁻¹ * c, ?_, ?_⟩
  · rw [mul_inv_rev, inv_inv, map_mul, map_inv, hz, hA]
    group
  · change z⁻¹ * (δ : A) * (D.σ ^ t.j) z = z⁻¹ * c * (γ : A) ^ t.b *
      (D.σ ^ t.j) (z⁻¹ * c)⁻¹
    rw [hB, mul_inv_rev, inv_inv, map_mul]
    group

private theorem ordinaryConjugate_iff (γ : D.G) (δ : D.GE) (x : D.G) :
    D.corresponds t (twistedConj (MonoidHom.id D.G) x γ) δ ↔ D.corresponds t γ δ := by
  refine ⟨fun h => ?_, D.ordinaryConjugate t x⟩
  have h' := D.ordinaryConjugate t x⁻¹ h
  rwa [twistedConj_mul, mul_inv_cancel, twistedConj_one] at h'

private theorem twistedConjugate_iff (γ : D.G) (δ : D.GE) (x : D.GE) :
    D.corresponds t γ (twistedConj (D.theta t).toMonoidHom x δ) ↔ D.corresponds t γ δ := by
  refine ⟨fun h => ?_, D.twistedConjugate t x⟩
  have h' := D.twistedConjugate t x⁻¹ h
  rwa [twistedConj_mul, mul_inv_cancel, twistedConj_one] at h'

private theorem fromOrdinaryCoset (γ : D.G) (h : Nonempty (D.ordinaryFixedCosets γ)) :
    ∃ δ, D.corresponds t γ δ := by
  obtain ⟨x⟩ := h
  obtain ⟨g, _, hg⟩ := x.property
  let γ' := twistedConj (MonoidHom.id D.G) g γ
  have hg' : (γ' : A) ∈ D.KL := hg
  obtain ⟨c, hc⟩ := D.langPow ⟨(γ' : A) ^ t.a, D.KL.zpow_mem hg' _⟩
  obtain ⟨δ, hδ⟩ := D.exists_twisted_of_lang t (γ := γ') (congrArg Subtype.val hc).symm
  exact ⟨δ, (D.ordinaryConjugate_iff t γ δ g).mp ⟨c.val, hδ⟩⟩

private def extensionLevel : Subgroup (Extension D.σ) where
  carrier := {g | g.left ∈ D.KL}
  one_mem' := D.KL.one_mem
  mul_mem' {x _y} hx hy := D.KL.mul_mem hx ((aut_zpow_mem_iff D.stable x.right.toAdd _).mpr hy)
  inv_mem' {x} hx := (aut_zpow_mem_iff D.stable x.right⁻¹.toAdd _).mpr (D.KL.inv_mem hx)

private theorem fromTwistedCoset (δ : D.GE) (h : Nonempty (D.twistedCosets t δ)) :
    ∃ γ, D.corresponds t γ δ := by
  obtain ⟨x⟩ := h
  obtain ⟨g, _, hg⟩ := x.property
  let δ' := twistedConj (D.theta t).toMonoidHom g δ
  have hg' : (δ' : A) ∈ D.KL := hg
  have hword : D.langWord t δ' ∈ D.extensionLevel := D.extensionLevel.mul_mem
    (D.extensionLevel.zpow_mem (show word D.σ (δ' : A) t.j ∈ D.extensionLevel from hg') _)
    (D.extensionLevel.zpow_mem (show s D.l ∈ D.extensionLevel from D.KL.one_mem) _)
  obtain ⟨y, hy⟩ := D.lang ⟨(D.langWord t δ').left, hword⟩
  have hyeq : (y : A)⁻¹ * D.σ y = (D.langWord t δ').left := congrArg Subtype.val hy
  have hc : MulAut.conj (ι (y : A)⁻¹) (s 1) = D.langWord t δ' := by
    change MulAut.conj (ι (y : A)⁻¹) (word D.σ 1 1) = _
    rw [word_conj, mul_one, inv_inv, zpow_one]
    exact SemidirectProduct.ext hyeq (D.langWord_right t δ').symm
  obtain ⟨γ, hγ⟩ := D.exists_ordinary_of_lang t hc
  exact ⟨γ, (D.twistedConjugate_iff t γ δ g).mp ⟨(y : A)⁻¹, hγ⟩⟩

private theorem classBijection : D.correspondenceClassBijection t := by
  classical
  let F := fixedCosetConjugacy (MonoidHom.id D.G) D.K
  let E := fixedCosetConjugacy (D.theta t).toMonoidHom D.KE
  have hF (γ : {γ : D.G // Nonempty (D.ordinaryFixedCosets γ)}) :
      ∃ δ : {δ : D.GE // Nonempty (D.twistedCosets t δ)}, D.corresponds t γ.val δ.val := by
    obtain ⟨δ, c, hc⟩ := D.fromOrdinaryCoset t γ.val γ.property
    obtain ⟨e, _, _⟩ := D.fixedPointTransport_of_corresponds t hc
    exact ⟨⟨δ, γ.property.map e⟩, ⟨c, hc⟩⟩
  choose f hf using hF
  let fbar : Quotient F → Quotient E := Quotient.lift (fun γ => Quotient.mk E (f γ)) (by
    intro γ γ' h
    obtain ⟨g, _, hg⟩ := h
    change twistedConj (MonoidHom.id D.G) g γ.val = γ'.val at hg
    have h' := D.ordinaryConjugate t g (hf γ)
    rw [hg] at h'
    exact Quotient.sound (D.sameOrdinary t h' (hf γ')))
  have hgraph (γ : {γ : D.G // Nonempty (D.ordinaryFixedCosets γ)})
      (δ : {δ : D.GE // Nonempty (D.twistedCosets t δ)}) :
      fbar (Quotient.mk F γ) = Quotient.mk E δ ↔ D.corresponds t γ.val δ.val := by
    change Quotient.mk E (f γ) = Quotient.mk E δ ↔ _
    constructor
    · intro h
      obtain ⟨x, _, hx⟩ := Quotient.exact h
      change twistedConj (D.theta t).toMonoidHom x (f γ).val = δ.val at hx
      exact hx ▸ D.twistedConjugate t x (hf γ)
    · intro h
      exact Quotient.sound (D.sameOrdinary t (hf γ) h)
  have hinj : Function.Injective fbar := by
    intro γ γ'
    refine Quotient.inductionOn₂ γ γ' fun x y h => ?_
    have hxy := (hgraph x (f y)).mp h
    exact Quotient.sound (D.sameTwisted t hxy (hf y))
  have hsurj : Function.Surjective fbar := by
    intro q
    refine Quotient.inductionOn q fun δ => ?_
    obtain ⟨γ, c, hc⟩ := D.fromTwistedCoset t δ.val δ.property
    obtain ⟨e, _, _⟩ := D.fixedPointTransport_of_corresponds t hc
    let γ' : {γ : D.G // Nonempty (D.ordinaryFixedCosets γ)} := ⟨γ, δ.property.map e.symm⟩
    exact ⟨Quotient.mk F γ', (hgraph γ' δ).mpr ⟨c, hc⟩⟩
  exact ⟨Equiv.ofBijective fbar ⟨hinj, hsurj⟩, hgraph⟩

end KottwitzLevel

/-- Kottwitz's fixed-point and conjugacy correspondence for the two unit levels. -/
theorem kottwitzFixedPointCorrespondence : KottwitzFixedPointStatement.{u} := by
  intro A _ D t
  exact ⟨fun _ _ _ hc => ⟨D.norm_eq_conj t hc, D.fixedPointTransport_of_corresponds t hc⟩,
    ⟨fun _ _ _ => D.sameOrdinary t, fun _ _ _ => D.sameTwisted t,
      D.ordinaryConjugate_iff t, D.twistedConjugate_iff t⟩,
    ⟨D.fromOrdinaryCoset t, D.fromTwistedCoset t⟩, D.classBijection t⟩

end Langlands.BaseChange.Unitary
