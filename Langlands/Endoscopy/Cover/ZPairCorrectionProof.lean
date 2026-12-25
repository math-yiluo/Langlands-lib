import Langlands.Endoscopy.Cover.ZPairCorrection

/-! # Identifying the correction parameter of the auxiliary embedding -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Data Parameter Generic TransferFactor TwistedTransferFactor LocalDuality
open TwistedTransferFactor.CentreLattice TwistedTransferFactor.ZPair

universe u v

private theorem central_quotient {W E B C : Type*} [Group W] [Group E] [Group B] [Group C]
    (p : E →* W) (q : B →* W) (i : p.ker →* B) (j : C →* B)
    (hj : j.range = (Subgroup.center q.ker).map q.ker.subtype)
    (gen : ∀ y : q.ker, ∃ x h, y.val = j x * i h)
    (φ : E →* B) (res : ∀ h : p.ker, φ h = i h)
    (x : E) (s : B) (hov : q (φ x) = q s)
    (hpin : ∀ h k : p.ker, x * h.val = k.val * x → s * i h = i k * s) :
    ∃ r, j r = φ x * s⁻¹ := by
  let y : q.ker := ⟨φ x * s⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hov, mul_inv_cancel]⟩
  have hcomm (k : p.ker) : i k * y.val = y.val * i k := by
    let h : p.ker := ⟨x⁻¹ * k.val * x, by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp k.property,
        mul_one, inv_mul_cancel]⟩
    have he : x * h.val = k.val * x := by
      change x * (x⁻¹ * k.val * x) = _
      rw [mul_assoc x⁻¹, mul_inv_cancel_left]
    have hp := hpin h k he
    have hx := congrArg φ he
    rw [map_mul φ x h.val, map_mul φ k.val x, res h, res k] at hx
    change i k * (φ x * s⁻¹) = φ x * s⁻¹ * i k
    rw [← mul_assoc, ← hx, mul_assoc, mul_assoc]
    congr 1
    apply mul_left_cancel (a := s)
    rw [← mul_assoc, hp, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
  have hy : y ∈ Subgroup.center q.ker := by
    rw [Subgroup.mem_center_iff]
    intro b
    obtain ⟨c, k, h⟩ := gen b
    have hc : j c ∈ j.range := ⟨c, rfl⟩
    rw [hj] at hc
    obtain ⟨z, hz, he⟩ := hc
    have hzy := congrArg Subtype.val (Subgroup.mem_center_iff.mp hz y)
    change y.val * z.val = z.val * y.val at hzy
    change z.val = j c at he
    apply Subtype.ext
    change b.val * y.val = y.val * b.val
    rw [h, ← he, mul_assoc, hcomm, ← mul_assoc, ← hzy, mul_assoc]
  change y.val ∈ j.range
  rw [hj]
  exact ⟨y, hy, rfl⟩

private theorem factor_set {B C : Type*} [Group B] [Group C] (j : C →* B)
    (inj : Function.Injective j) (a b c x y z : B) (r s t v l : C)
    (ha : a = j r * x) (hb : b = j s * y) (hc : c = j t * z)
    (hxy : x * y = z) (hact : x * j s = j v * x) (hm : a * b = j l * c) :
    r * v = l * t := by
  apply inj
  apply mul_right_cancel (b := z)
  rw [map_mul, map_mul, mul_assoc (j l), ← hc, ← hm, ha, hb, mul_assoc (j r) x,
    ← mul_assoc x, hact, mul_assoc (j v), hxy, mul_assoc]

attribute [local instance] pointsTopology

section
variable {F K W : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    [Group W] [TopologicalSpace W] [IsTopologicalGroup W] {q : W →ₜ* (K ≃ₐ[F] K)}
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
    {H : GroupScheme (Spec (CommRingCat.of F))} {Z : ZExtension H}
    {J : MatrixLGroup W} {d : DualRealization D K Z J}

private theorem section_cochain (hg : RespectsGalois d q.toMonoidHom)
    (ξ : ZPair.Hom d) (e : W → D.group) (t : TwoCocycle (oldCentreAction K Z))
    (hc : Continuous e) (he : ∀ w, source D (e w) = w)
    (hp : ∀ w (h k : (source D).ker), e w * h.val = k.val * e w →
      d.s w * d.i h = d.i k * d.s w)
    (ht : ∀ w v, e w * e v = (d.old (TwoCocycle.eval _ t (q w, q v))).val * e (w * v)) :
    ∃! u₁ : ParameterCochain (adjointCocycle (zCentreMap K Z) t) q,
      ∀ w, ξ.ξ (e w) = d.new ((AnalyticDual.character (newAction K Z) (u₁.val w))⁻¹) * d.s w := by
  have hcentral (w : W) := central_quotient (source D) (target J) d.i d.new d.new_range
    d.generate ξ.ξ ξ.isMap.restrict (e w) (d.s w)
    (by rw [ξ.isMap.over, he, d.s_over]) (hp w)
  choose r hr using hcentral
  have hf (w : W) : ξ.ξ (e w) = d.new (r w) * d.s w := by
    rw [hr, inv_mul_cancel_right]
  have hcont : Continuous r := by
    apply d.new_closed.isEmbedding.continuous_iff.mpr
    rw [show d.new ∘ r = fun w => ξ.ξ (e w) * (d.s w)⁻¹ from funext hr]
    exact (ξ.isMap.continuous.comp hc).mul d.s_continuous.inv
  let R : W → AnalyticDual (newAction K Z) := fun w => (AnalyticDual.character _).symm (r w)
  have hR : Continuous R := hcont
  let label := adjointCocycle (zCentreMap K Z) t
  have hm (w v : W) : R w * (q w • R v) = lCocycle label (q w, q v) * R (w * v) := by
    have ho : d.new (pull (projection K Z) (TwoCocycle.eval _ t (q w, q v))) =
        d.i (d.old (TwoCocycle.eval _ t (q w, q v))) := DFunLike.congr_fun d.agree _
    exact factor_set d.new d.new_closed.injective _ _ _ _ _ _ _ _ _ _
      (pull (projection K Z) (TwoCocycle.eval _ t (q w, q v)))
      (hf w) (hf v) (hf (w*v)) (map_mul d.s w v).symm (hg w (r v)) (by
        rw [← map_mul, ht, map_mul, ξ.isMap.restrict, ho])
  let c : ParameterCochain label q := ⟨⟨fun w => (R w)⁻¹, hR.inv⟩, by
    intro w v
    change (R (w*v))⁻¹ = (R w)⁻¹ * (q w • (R v)⁻¹) * lCocycle label (q w, q v)
    rw [smul_inv', ← mul_inv, hm, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]⟩
  refine ⟨c, ?_, ?_⟩
  · intro w
    exact (hf w).trans (congrArg (fun x => d.new x * d.s w) (inv_inv (r w)).symm)
  · intro b hb
    apply Subtype.ext
    apply ContinuousMap.ext
    intro w
    have h := d.new_closed.injective (mul_right_cancel ((hb w).symm.trans (hf w)))
    exact (AnalyticDual.character (newAction K Z)).injective
      ((inv_inv _).symm.trans (congrArg Inv.inv h))

end
private theorem restrict_descends {Γ M N Y U : Type u} [Group Γ] [TopologicalSpace Γ]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup Y] [AddCommGroup U]
    {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
    {σ : Representation ℤ Γ Y} {ψ : Representation ℤ Γ U}
    (f : Representation.IntertwiningMap τ ρ) (l : Representation.IntertwiningMap τ σ)
    (i : Representation.IntertwiningMap ψ τ) (j : U →ₗ[ℤ] Y)
    (hl : ∀ a, l (i a) = j a) (hf : ∀ a, f (i a) = 0)
    (k r : AnalyticDual ρ) (b : AnalyticDual σ) (z : AnalyticDual τ)
    (hz : z = analyticPull f k * analyticPull l b / analyticPull f r) :
    AnalyticDual.character ψ (analyticPull i z) = pull j (AnalyticDual.character σ b) := by
  subst z
  apply MonoidHom.ext
  intro a
  change AnalyticDual.character ρ k (.ofAdd (f (i a.toAdd))) *
      AnalyticDual.character σ b (.ofAdd (l (i a.toAdd))) /
      AnalyticDual.character ρ r (.ofAdd (f (i a.toAdd))) =
      AnalyticDual.character σ b (.ofAdd (j a.toAdd))
  rw [hf, hl, show Multiplicative.ofAdd (0 : M) = 1 from rfl, map_one, map_one, one_mul, div_one]

/-- The central character of the correction is the inverse of the prime KS character. -/
theorem zPairCorrection : ZPairCorrectionStatement.{u,v} := by
  intro hπ hpar F K W _ _ _ _ _ _ _ q L a D H Z J d hJ hg ξ e t hc he hp ht
  have hproj := (hπ D F K H Z J d hJ).1
  have hind := (hpar D F K H Z J d hJ q.toMonoidHom hg ξ).1
  dsimp only
  refine ⟨section_cochain hg ξ e t hc he hp ht, ?_⟩
  intro u₁ hu
  have hinv (w : W) : pull (inclusion K Z) (AnalyticDual.character (newAction K Z) (u₁.val w)) =
      (ξ.parameter w)⁻¹ := by
    have heq := hind (e w)
    rw [he] at heq
    have hval : (ξ.component (e w)).val =
        d.new ((AnalyticDual.character (newAction K Z) (u₁.val w))⁻¹) * d.i 1 := by
      change ξ.ξ (e w) * (d.s (source D (e w)))⁻¹ = _
      rw [he, hu, mul_inv_cancel_right, map_one, mul_one]
    rw [heq, hproj _ _ _ hval]
    let x := AnalyticDual.character (newAction K Z) (u₁.val w)
    let j := pull (inclusion K Z)
    exact (inv_inv (j x)).symm.trans (congrArg Inv.inv (map_inv j x).symm)
  refine ⟨hinv, ?_⟩
  intro M N _ _ ρ τ f l i hl hf S₁ _ _ A P embZ hnat k r z hz b
  have hrest : (fun w => AnalyticDual.character (centralAction K Z)
      (analyticPull i ((z⁻¹).val w))) = ξ.parameter := by
    funext w
    change AnalyticDual.character (centralAction K Z) (analyticPull i (z.val w)⁻¹) = _
    rw [map_inv, map_inv, restrict_descends f l i (inclusion K Z) hl hf (k w) (r w)
      (u₁.val w) (z.val w) (hz w), hinv]
    exact inv_inv (ξ.parameter w)
  have h := hnat z⁻¹ b
  rw [hrest, map_inv] at h
  change (A z (embZ b))⁻¹ = ξ.lambdaH P .prime b at h
  have hsign := (inv_inv (A z (embZ b))).symm.trans (congrArg Inv.inv h)
  exact ⟨hsign, hsign⟩

end Langlands.Endoscopy.Cover
