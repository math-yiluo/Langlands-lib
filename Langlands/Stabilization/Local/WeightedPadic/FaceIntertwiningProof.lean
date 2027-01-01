import Langlands.Stabilization.Local.WeightedPadic.FaceIntertwining
import Langlands.Stabilization.Local.WeightedPadic.FaceRadicalQuotientProof
import Langlands.Stabilization.Local.WeightedPadic.IntertwiningCoefficientProof
import Langlands.Stabilization.Local.WeightedPadic.TwistedStagesProof

/-! # Transfer of standard intertwiners through normalized evaluation -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral StandardChart QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u w

namespace FaceIntertwining

variable {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}

private theorem product {V : Type*} [AddCommGroup V] [Module ℂ V]
    (p : Γ →₀ V) (ℓ : V →ₗ[ℂ] ℂ) (a : Γ →₀ ℂ) (s : RealTorus Γ)
    (S : Finset Γ) (hS : ∀ y ∈ a.support, ∀ x ∈ p.support, y + x ∈ S) :
    laurent a (fun x => phase x s) * ℓ (laurent p (fun x => phase x s)) =
    ∑ z ∈ S, phase z s * ∑ y ∈ a.support, a y * ℓ (p (z - y)) := by
  simp only [laurent, Finsupp.sum, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := S)]
  refine Finset.sum_congr rfl fun y hy => ?_
  let T := p.support.image (y + ·)
  have hT : T ⊆ S := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact hS y hy x hx
  rw [← Finset.sum_subset hT]
  · dsimp [T]
    rw [Finset.sum_image (fun _ _ _ _ e => add_left_cancel e)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hphase : phase (y + x) s = phase y s * phase x s :=
      TwistPolynomial.val_add (ComplexTwist.unitary s) y x
    rw [add_sub_cancel_left, hphase]
    ring
  · intro z _ hz
    have hp : z - y ∉ p.support := fun h => hz (Finset.mem_image.mpr
      ⟨z - y, h, add_sub_cancel _ _⟩)
    rw [Finsupp.notMem_support_iff.mp hp, map_zero, mul_zero, mul_zero]

private theorem cross {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (p : Γ →₀ V) (q : Γ →₀ W) (f : V →ₗ[ℂ] ℂ) (g : W →ₗ[ℂ] ℂ)
    (a b : Γ →₀ ℂ) (I : Γ → ℂ)
    (hp : ∀ z, f (p z) = ∑ x ∈ a.support, a x * I (z - x))
    (hq : ∀ z, g (q z) = ∑ y ∈ b.support, b y * I (z - y))
    (s : RealTorus Γ) (ha : laurent a (fun x => phase x s) ≠ 0)
    (hb : laurent b (fun x => phase x s) ≠ 0) :
    f ((laurent a (fun x => phase x s))⁻¹ • laurent p (fun x => phase x s)) =
    g ((laurent b (fun x => phase x s))⁻¹ • laurent q (fun x => phase x s)) := by
  let S := (b.support ×ˢ p.support).image (fun t => t.1 + t.2) ∪
    (a.support ×ˢ q.support).image (fun t => t.1 + t.2)
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_eq_div, inv_mul_eq_div,
    div_eq_div_iff ha hb, mul_comm, mul_comm _ (laurent a _)]
  rw [product p f b s S (fun y hy x hx => Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(y,x),Finset.mem_product.mpr ⟨hy,hx⟩,rfl⟩)),
      product q g a s S (fun y hy x hx => Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(y,x),Finset.mem_product.mpr ⟨hy,hx⟩,rfl⟩))]
  refine Finset.sum_congr rfl fun z _ => congrArg _ ?_
  simp only [hp, hq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [sub_right_comm, mul_left_comm]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
  {L : SourceLevi X M} {P P' : SourceLevi X N} {Q Q' : SourceLevi M N}
  {d : Weighted.HeightImage N.α ≃+ Γ} {τ : TemperedOmega.{u} N}
  {H V : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {i : H →ₗ[ℂ] sections P d τ 0} {j : V →ₗ[ℂ] sections Q d τ 0}
  {q : L.L.chart.K → H →ₗ[ℂ] V}

omit [Module ℝ D] in
private theorem heights (h : SameComposite P L Q) (hr : RadicalProduct P L Q)
    (hK : P.L.chart.K = L.L.chart.K) (hQ : ∀ y ∈ Q.L.chart.K, L.L.chart.i y ∈ L.L.chart.K)
    (d : Weighted.HeightImage N.α ≃+ Γ) (k : L.L.chart.K) (y : rationalPoints M.G) :
    parHeight P d (L.L.chart.i y * k.val) = parHeight Q d y := by
  obtain ⟨n,v,l,hl,rfl⟩ := decompose Q y
  have hm : L.L.chart.i v.val ∈ P.L.chart.U :=
    (hr _).mpr ⟨1, L.L.chart.U.one_mem, v.val, v.property, (one_mul _).symm⟩
  have hn : P.L.chart.i n = L.L.chart.i (Q.L.chart.i n) := by
    rw [P.L.points, h.1, L.L.points, Q.L.points]
    simp [rationalPoints.map_apply]
  have ht : L.L.chart.i l * k.val ∈ P.L.chart.K := by
    rw [hK]
    exact L.L.chart.K.mul_mem (hQ l hl) k.property
  rw [parHeight_eq Q d _ _ _ hl, map_mul, map_mul, ← hn, mul_assoc _ (L.L.chart.i l),
    parHeight_eq P d n ⟨_,hm⟩ _ ht]

private theorem roots (h : SameComposite P' L Q') (hr : RadicalProduct P' L Q')
    (v : Q'.L.chart.U) (y : rationalPoints M.G) :
    L.L.chart.root (v.val * y) = L.L.chart.root y := by
  apply mul_right_cancel₀ (L.L.chart.positive 1).ne'
  rw [StageNormalization.root_mul, (compositeRadical h hr).2.1 v, mul_comm]

omit [Module ℝ D] in
private theorem transport {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ma : Measure A) (ν : Measure B) (e : A ≃ᵐ B) (c : ℝ) (hc : 0 < c)
    (he : ma.map e = ENNReal.ofReal c • ν) (f : A → ℂ) (g : B → ℂ) (a : A → Γ) (b : B → Γ)
    (hf : ∀ x, f x = g (e x)) (ha : ∀ x, a x = b (e x)) (z : Γ) :
    (∫ x in {x | a x = z}, f x ∂ma) = (c : ℂ) * ∫ y in {y | b y = z}, g y ∂ν := by
  have hS : {x | a x = z} = e ⁻¹' {y | b y = z} := by
    ext x
    exact iff_of_eq (congrArg (· = z) (ha x))
  rw [hS, funext hf, ← setIntegral_map_equiv e g, he, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_ofReal hc.le, Complex.real_smul]

private theorem fiber (h : SameComposite P L Q) (h' : SameComposite P' L Q')
    (hr : RadicalProduct P L Q) (hr' : RadicalProduct P' L Q')
    (hK : P.L.chart.K = L.L.chart.K) (hQ : ∀ y ∈ Q.L.chart.K, L.L.chart.i y ∈ L.L.chart.K)
    (hq : FaceEvaluation L i j q) (m : RadicalMeasure P P') (n : RadicalMeasure Q Q')
    (e : RadQuotient P P' ≃ₜ RadQuotient Q Q')
    (he : ∀ v : Q'.L.chart.U, ∃ w : P'.L.chart.U, w.val = L.L.chart.i v.val ∧
      e (leftQuotientMap _ w) = leftQuotientMap _ v)
    (c : ℝ) (hc : 0 < c) (hm : m.ν.map e = ENNReal.ofReal c • n.ν)
    (k : L.L.chart.K) (x : H) (y : rationalPoints M.G) (ℓ : Module.Dual ℂ τ.π) (z : Γ) :
    let t := L.L.chart.i y * k.val
    let r := ((L.L.chart.root y : ℂ) / (L.L.chart.root 1 : ℂ))⁻¹
    (∫ a in {a | qHeight P d P' t a = z},
      (r • ℓ) (qSection P d τ P' (i x) t a) ∂m.ν) =
    (c : ℂ) * ∫ b in {b | qHeight Q d Q' y b = z},
      ℓ (qSection Q d τ Q' (j (q k x)) y b) ∂n.ν := by
  intro t r
  have eq (a : RadQuotient P P') :
      (r • ℓ) (qSection P d τ P' (i x) t a) = ℓ (qSection Q d τ Q' (j (q k x)) y (e a)) ∧
      qHeight P d P' t a = qHeight Q d Q' y (e a) := by
    generalize ha : e a = b
    induction b using Quotient.inductionOn with
    | _ v =>
      obtain ⟨w, hw, hw'⟩ := he v
      rw [show a = leftQuotientMap _ w from e.injective (ha.trans hw'.symm)]
      change (r • ℓ) ((i x).val (w.val * (L.L.chart.i y * k.val))) =
        ℓ ((j (q k x)).val (v.val * y)) ∧
        parHeight P d (w.val * (L.L.chart.i y * k.val)) = parHeight Q d (v.val * y)
      rw [hw, ← mul_assoc, ← map_mul, heights h hr hK hQ d, hq, roots h' hr', map_smul]
      exact ⟨rfl,rfl⟩
  exact transport m.ν n.ν e.toMeasurableEquiv c hc hm _ _ _ _ (fun a => (eq a).1)
    (fun a => (eq a).2) z

private def test {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (i : V →ₗ[ℂ] sections P d τ 0) (x : W) (t : rationalPoints X.G)
    (ℓ : Module.Dual ℂ τ.π) : (W →L[ℂ] V) →ₗ[ℂ] ℂ where
  toFun T := ℓ ((i (T x)).val t)
  map_add' T U := by simp
  map_smul' a T := by simp

set_option maxHeartbeats 1200000 in
private theorem compare (coef : IntertwiningCoefficientStatement.{u,w,0,0}) :
    FaceIntertwiningStatement.{u,w} := by
  intro F _ _ _ _ _ X M N L P P' Q Q' D _ _ Γ d τ h h' hr hr' hp hq hK hQ hΓ
    H H' V V' _ _ _ _ _ _ _ _ _ _ _ _ i i' j j' q q' K B m n J A hk hb hi hi' hj hj' ev ev' hJ hA
  obtain ⟨e, he, c, hc, hm⟩ := faceRadicalQuotient h h' hr hr' m n
  refine ⟨c, hc, ?_⟩
  intro s hs ht k x
  apply hj'.1
  apply extK
  intro y hy
  have ht' : L.L.chart.i y * k.val ∈ P'.L.chart.K := by
    rw [← hp.2.2, hK]
    exact L.L.chart.K.mul_mem (hQ y (hq.2.2.symm ▸ hy)) k.property
  let t := L.L.chart.i y * k.val
  let r := ((L.L.chart.root y : ℂ) / (L.L.chart.root 1 : ℂ))⁻¹
  rw [ev', map_smul]
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro ℓ
  rw [map_sub, sub_eq_zero, map_smul]
  let I := fun z : Γ => (c : ℂ) * ∫ b in {b | qHeight Q d Q' y b = z},
    ℓ (qSection Q d τ Q' (j (q k x)) y b) ∂n.ν
  have h1 (z : Γ) : test i' x t (r • ℓ) (J.num z) = ∑ a ∈ J.den.support, J.den a * I (z - a) := by
    refine (coef hp hΓ hk hi hi' hJ x ⟨t,ht'⟩ (r • ℓ) z).trans ?_
    exact Finset.sum_congr rfl fun a _ => congrArg (J.den a * ·)
      (fiber h h' hr hr' hK hQ ev m n e he c hc hm k x y ℓ (z - a))
  have h2 (z : Γ) : ((c : ℂ) • test j' (q k x) y ℓ) (A.num z) =
      ∑ a ∈ A.den.support, A.den a * I (z - a) := by
    change (c : ℂ) * ℓ ((j' (A.num z (q k x))).val y) = _
    have hv := coef hq hΓ hb hj hj' hA (q k x) ⟨y,hy⟩ ℓ z
    rw [hv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _
  change _ = ℓ ((c : ℂ) • (j' (A.imaginary s (q k x))).val y)
  rw [map_smul]
  exact cross J.num A.num _ _ _ _ I h1 h2 s hs ht

end FaceIntertwining

/-- Normalized evaluation transports a continued standard intertwiner up to Haar scale. -/
theorem faceIntertwining : FaceIntertwiningStatement.{u,w} :=
  FaceIntertwining.compare intertwiningCoefficient

end Langlands.Stabilization.Local.WeightedPadic
