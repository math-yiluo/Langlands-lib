import Langlands.Ngo.Counting.TransporterClass
import Langlands.Ngo.Counting.LoopNormProof

namespace Langlands.Ngo.Counting

open MulAction GroupTheory Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality

universe u v w r l m n t

private lemma same_endpoint {G : Type l} [Group G] {Y : Type m} [MulAction G Y] {y : Y}
    {P : Type t} [CommGroup P] (σ : G ≃* G) (s : P ≃* P) (φ : stabilizer G y →* P)
    (he : ∀ c : stabilizer G y, ∃ d : stabilizer G y, d.val = σ c.val ∧ φ d = s (φ c))
    (g h : G) (gh : g • y = h • y) (c d : stabilizer G y)
    (hc : g⁻¹ * σ g = c.val) (hd : h⁻¹ * σ h = d.val) :
    twistClass s (φ c) = twistClass s (φ d) := by
  let k : stabilizer G y := ⟨g⁻¹ * h, by
    change (g⁻¹ * h) • y = y
    rw [mul_smul, ← gh, inv_smul_smul]⟩
  obtain ⟨k', hk', he'⟩ := he k
  have eq : d = k⁻¹ * c * k' := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, ← hd, ← hc, hk']
    change h⁻¹ * σ h = (g⁻¹ * h)⁻¹ * (g⁻¹ * σ g) * σ (g⁻¹ * h)
    rw [map_mul, map_inv]
    group
  simp only [eq, map_mul, map_inv, he', twistClass_apply]
  rw [mul_comm (_ : TwistCoinvariants s)⁻¹, mul_assoc, inv_mul_cancel, mul_one]

/-- The sign for a left transporter is the class of `g⁻¹ * σ g`. -/
theorem transporterClass : TransporterClassStatement.{u,v,w,r,l,m,n,t} := by
  intro Γ _ _ I F B _ _ X _ _ _ x h A _ _ ι hι hv G _ σ J hJ Y _ f y hf T _ j P _ s ψ φ
    hφ hcomp e he b g hg c hc
  let z := transporterCocycle B x b
  let z' := mapCocycle ι.toMonoidHom hι z
  have hz : IsLocallyConstant z.val := IsLocallyConstant.desc _ Subtype.val
    ((h b.val).comp (fun a => b.val⁻¹ * a)) Subtype.val_injective
  have hz' : IsLocallyConstant z'.val := hz.comp ι
  obtain ⟨a, ha⟩ := hv z' hz'
  obtain ⟨d, rfl⟩ := ι.surjective a
  have hi (i : I) : z.val i.val = d * (i.val • d)⁻¹ := by
    apply ι.injective
    rw [map_mul, map_inv, hι]
    exact ha i
  let u : fixedGroup I B := ⟨b.val * d.val, by
    intro i
    have hi' := congrArg Subtype.val (hi i)
    change b.val⁻¹ * (i.val • b.val) = d.val * (i.val • d.val)⁻¹ at hi'
    change i.val • (b.val * d.val) = b.val * d.val
    rw [smul_mul', inv_mul_eq_iff_eq_mul.mp hi']
    group⟩
  have hept : J u • y = g • y := by
    rw [hg]
    apply hf
    change (b.val * d.val) • x.val = b.val • x.val
    rw [mul_smul, show d.val • x.val = x.val from d.property]
  obtain ⟨v, hvF, hvJ⟩ := hJ u
  let dF : isotropy B x := d⁻¹ * z.val F * (F • d)
  have hdF : (u⁻¹ * v).val = dF.val := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, hvF]
    change (b.val * d.val)⁻¹ * (F • (b.val * d.val)) =
      d.val⁻¹ * (b.val⁻¹ * (F • b.val)) * (F • d.val)
    rw [smul_mul']
    group
  let aF : fixedGroup I A := ⟨ι dF, by
    intro i
    have hfix : i.val • dF = dF := by
      apply Subtype.ext
      change i.val • dF.val = dF.val
      rw [← hdF]
      exact (u⁻¹ * v).property i
    change i.val • ι dF = ι dF
    rw [← hι, hfix]⟩
  obtain ⟨c', hc', hφ'⟩ := hcomp aF (u⁻¹ * v) dF hdF rfl
  have hzc : aF.val = (ι d)⁻¹ * z'.val F * (F • ι d) := by
    change ι (d⁻¹ * z.val F * (F • d)) = (ι d)⁻¹ * ι (z.val F) * (F • ι d)
    rw [map_mul, map_mul, map_inv, hι]
  have huc : (J u)⁻¹ * σ (J u) = c'.val := by rw [hc', map_mul, map_inv, hvJ]
  have hclass : mapContinuousH1 ι.toMonoidHom hι (invariant B x h b) = lcClass z' hz' :=
    Subtype.ext rfl
  rw [hclass, he z' hz' (ι d) ha aF hzc, ← hφ']
  exact same_endpoint σ s φ hφ (J u) g hept c' c huc hc

end Langlands.Ngo.Counting
