import Langlands.Ngo.Counting.TwistKernel
import Langlands.Ngo.Counting.PeriodicTransportProof

/-! # Lifting a torsion twist to the Galois kernel -/

namespace Langlands.Ngo.Counting

open Function GroupTheory MulAction Endoscopy.TwistedConjugacy Endoscopy.StableOrbit
  Endoscopy.LocalDuality

universe u v w r l n t

private lemma rational_endpoint {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {I : Subgroup Γ} {F : Γ} (hf : IsFrobeniusLift I F)
    {B : Type v} [Group B] [MulDistribMulAction Γ B]
    {X : Type w} [MulAction Γ X] [MulAction B X] [SMulDistribClass Γ B X]
    (x : fixedPoints Γ X) (u : fixedGroup I B)
    (h : IsLocallyConstant (fun γ : Γ => γ • u.val))
    (he : (u.val⁻¹ * (F • u.val)) • x.val = x.val) :
    u.val • x.val ∈ fixedPoints Γ X := by
  have hF : F • (u.val • x.val) = u.val • x.val := by
    rw [smul_distrib_smul, x.property]
    rw [mul_smul] at he
    exact inv_smul_eq_iff.mp he
  have hpow (n : ℕ) : F^n • (u.val • x.val) = u.val • x.val := by
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih => rw [pow_succ, mul_smul, hF, ih]
  have hclosed := (h.comp (fun b => b • x.val)).isClosed_fiber (u.val • x.val)
  intro γ
  rw [smul_distrib_smul, x.property]
  refine closure_minimal ?_ hclosed (hf.1 γ)
  rintro _ ⟨n, i, rfl⟩
  change ((F^n * i.val) • u.val) • x.val = u.val • x.val
  rw [mul_smul, show i.val • u.val = u.val from u.property i]
  have hfix := hpow n
  rw [smul_distrib_smul, x.property] at hfix
  exact hfix

/-- Lift the periodic translate and read its Galois invariant at Frobenius. -/
theorem twistKernel : TwistKernelStatement.{u,v,w,r,l,n,t} := by
  intro Γ _ _ I F hF B _ _ X _ _ _ x h A _ _ ι hι G _ σ J hJ hlift T _ ρ i j hi hei
    hreflect P _ s φ hs hφ hp hl e he g z hg ht
  obtain ⟨d, hd, m, hm, hper⟩ :=
    (periodicTransport G σ T ρ i hi hei P s φ hs hφ hp hl g z hg).mp ht
  obtain ⟨u, hu⟩ := hlift _ m hm hper
  obtain ⟨v, hv, hv'⟩ := hJ u
  have huv : J (u⁻¹ * v) = i (d⁻¹ * z * ρ d) := by
    rw [map_mul, map_inv, hv', hu, frobeniusCoboundary_mul_right hei hg]
  obtain ⟨b, a, hb, ha, hj⟩ := hreflect _ _ huv
  rw [Subgroup.coe_mul, Subgroup.coe_inv, hv] at hb
  have hu' := rational_endpoint hF x u (h u.val) (by rw [← hb]; exact b.property)
  refine ⟨u, hu', ⟨d, hd, hu⟩, ?_⟩
  let w : Transporter B x := ⟨u.val, hu'⟩
  let q := transporterCocycle B x w
  let q' := mapCocycle ι.toMonoidHom hι q
  have hq : IsLocallyConstant q.val := IsLocallyConstant.desc _ Subtype.val
    ((h w.val).comp (fun y => w.val⁻¹ * y)) Subtype.val_injective
  have hq' : IsLocallyConstant q'.val := hq.comp ι
  constructor
  · change Quotient.mk _ (includeCocycle B x q) = neutral Γ B
    symm
    refine Quotient.sound ⟨u.val, fun γ => ?_⟩
    change u.val⁻¹ * (γ • u.val) = u.val⁻¹ * 1 * (γ • u.val)
    rw [mul_one]
  · have hqi (k : I) : q'.val k.val = 1 * (k.val • (1 : A))⁻¹ := by
      have eq : q.val k.val = 1 := by
        apply Subtype.ext
        change u.val⁻¹ * (k.val • u.val) = 1
        rw [show k.val • u.val = u.val from u.property k, inv_mul_cancel]
      change ι (q.val k.val) = _
      rw [eq, map_one, smul_one, inv_one, one_mul]
    have hqa : a.val = (1 : A)⁻¹ * q'.val F * (F • (1 : A)) := by
      rw [ha, inv_one, one_mul, smul_one, mul_one]
      exact congrArg ι (show b = q.val F from Subtype.ext hb)
    have eq : mapContinuousH1 ι.toMonoidHom hι (invariant B x h w) = lcClass q' hq' :=
      Subtype.ext rfl
    change (e (mapContinuousH1 ι.toMonoidHom hι (invariant B x h w))).val = _
    rw [eq, he q' hq' 1 hqi a hqa, hj, map_mul φ, map_mul φ, map_inv φ, hφ,
      show φ d = 1 from hd, map_one, inv_one, one_mul, mul_one]

end Langlands.Ngo.Counting
