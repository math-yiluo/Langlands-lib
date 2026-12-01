import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetFinite
import Langlands.Global.AdelicBlockSmoothCompactSlices

/-! # Compact data of cusp forms cut off at the finite places

For an open level `J` of `GL_(r+t+2)(𝔸_f)`, the datum `cutoffDatum J a x y` on the standard
maximal compact subgroup is supported on the matrices whose finite component lies in
`Q · w_f · J`, `Q` the integral parabolic, and there equals the compact datum of the product of
the cusp forms `x`, `y` translated by the Levi part of the `Q`-component. See the paired
Markdown. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000

universe u

open scoped Classical Matrix.Norms.Operator ContDiff Topology

namespace Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet

open MeasureTheory NumberField AdelicBlockParabolic Automorphic FiniteAdelicGL

variable {F : Type u} [Field F] [NumberField F]

private local instance (m : ℕ) : AddCommGroup (RationalInvariantFunctions F m) :=
  Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (ContinuousRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (AutomorphicForms F m) := Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (StableAutomorphicFunctions F m) :=
  Submodule.addCommGroup _
private local instance {n : ℕ} (S : OperatorRealization F n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

variable [CompactSpace (AdeleQuotient F)] {r t : ℕ}
  {T : CuspidalOperatorRealization F r} {T₂ : CuspidalOperatorRealization F t}

/-- The Levi part of a finite adelic parabolic matrix. -/
abbrev finLeviPart (q : Finite F (blockShape r t)) : FiniteLevi F (blockShape r t) :=
  (blockShape r t).leviProjection (FiniteAdeles F) q

/-- `q` is an integral parabolic matrix with `k_f ∈ q w_f J`. -/
def IsCutoffRep (J : OpenSubgroup (FiniteAdelicGL F (r + t + 2)))
    (kf : FiniteAdelicGL F (r + t + 2)) (q : Finite F (blockShape r t)) : Prop :=
  q.val ∈ standardIntegral F (r + t + 2) ∧ (cutoffWeyl F r t)⁻¹ * q.val⁻¹ * kf ∈ J

/-- The level `J` fixes `x` and `y` through the Levi parts of the parabolic elements of
`w_f J w_f⁻¹`. -/
def IsCutoffLevel (J : OpenSubgroup (FiniteAdelicGL F (r + t + 2))) (x : T.Space)
    (y : T₂.Space) : Prop :=
  ∀ c : Finite F (blockShape r t), (cutoffWeyl F r t)⁻¹ * c.val * cutoffWeyl F r t ∈ J →
    T.realization.finiteRepresentation (finLevi₁ (finLeviPart c)) x = x ∧
      T₂.realization.finiteRepresentation (finLevi₂ (finLeviPart c)) y = y

/-- The cut-off compact datum of the product of the cusp forms `x` and `y`. -/
def cutoffDatum (J : OpenSubgroup (FiniteAdelicGL F (r + t + 2)))
    (a : InfiniteAdelicGL F (r + t + 2) → ℂ) (x : T.Space) (y : T₂.Space)
    (k : PrimitiveAdelicHeight.standardCompact F (r + t + 2)) (m : FullLevi F (blockShape r t)) :
    ℂ :=
  if h : ∃ q, IsCutoffRep J (AdelicGL.finite F (r + t + 2) k.val) q then
    compactDatum a (pairFunction T T₂
      (T.realization.finiteRepresentation (finLevi₁ (finLeviPart h.choose)) x)
      (T₂.realization.finiteRepresentation (finLevi₂ (finLeviPart h.choose)) y)) k m
  else 0

omit [CompactSpace (AdeleQuotient F)] in
theorem finLevi₁_mul (z z' : FiniteLevi F (blockShape r t)) :
    finLevi₁ (z * z') = finLevi₁ z * finLevi₁ z' := rfl

omit [CompactSpace (AdeleQuotient F)] in
theorem finLevi₂_mul (z z' : FiniteLevi F (blockShape r t)) :
    finLevi₂ (z * z') = finLevi₂ z * finLevi₂ z' := rfl

/-- The translates of `x` and `y` do not depend on the representative. -/
theorem translates_eq {J : OpenSubgroup (FiniteAdelicGL F (r + t + 2))} {x : T.Space}
    {y : T₂.Space} (hJ : IsCutoffLevel J x y) {kf : FiniteAdelicGL F (r + t + 2)}
    {q₁ q₂ : Finite F (blockShape r t)} (h₁ : IsCutoffRep J kf q₁) (h₂ : IsCutoffRep J kf q₂) :
    T.realization.finiteRepresentation (finLevi₁ (finLeviPart q₁)) x =
        T.realization.finiteRepresentation (finLevi₁ (finLeviPart q₂)) x ∧
      T₂.realization.finiteRepresentation (finLevi₂ (finLeviPart q₁)) y =
        T₂.realization.finiteRepresentation (finLevi₂ (finLeviPart q₂)) y := by
  let c := q₂⁻¹ * q₁
  have hc : (cutoffWeyl F r t)⁻¹ * c.val * cutoffWeyl F r t ∈ J := by
    have h := J.mul_mem h₂.2 (J.inv_mem h₁.2)
    have e : (cutoffWeyl F r t)⁻¹ * c.val * cutoffWeyl F r t =
        (cutoffWeyl F r t)⁻¹ * q₂.val⁻¹ * kf * ((cutoffWeyl F r t)⁻¹ * q₁.val⁻¹ * kf)⁻¹ := by
      change (cutoffWeyl F r t)⁻¹ * (q₂.val⁻¹ * q₁.val) * cutoffWeyl F r t = _
      group
    rw [e]
    exact h
  have hq : q₁ = q₂ * c := (mul_inv_cancel_left q₂ q₁).symm
  have hμ : finLeviPart q₁ = finLeviPart q₂ * finLeviPart c := by
    rw [hq]
    exact map_mul _ _ _
  obtain ⟨hx, hy⟩ := hJ c hc
  constructor
  · calc T.realization.finiteRepresentation (finLevi₁ (finLeviPart q₁)) x
        = T.realization.finiteRepresentation
            (finLevi₁ (finLeviPart q₂) * finLevi₁ (finLeviPart c)) x := by rw [hμ]; rfl
      _ = T.realization.finiteRepresentation (finLevi₁ (finLeviPart q₂))
            (T.realization.finiteRepresentation (finLevi₁ (finLeviPart c)) x) :=
          LinearMap.congr_fun (map_mul _ _ _) x
      _ = T.realization.finiteRepresentation (finLevi₁ (finLeviPart q₂)) x :=
          congrArg (T.realization.finiteRepresentation (finLevi₁ (finLeviPart q₂))) hx
  · calc T₂.realization.finiteRepresentation (finLevi₂ (finLeviPart q₁)) y
        = T₂.realization.finiteRepresentation
            (finLevi₂ (finLeviPart q₂) * finLevi₂ (finLeviPart c)) y := by rw [hμ]; rfl
      _ = T₂.realization.finiteRepresentation (finLevi₂ (finLeviPart q₂))
            (T₂.realization.finiteRepresentation (finLevi₂ (finLeviPart c)) y) :=
          LinearMap.congr_fun (map_mul _ _ _) y
      _ = T₂.realization.finiteRepresentation (finLevi₂ (finLeviPart q₂)) y :=
          congrArg (T₂.realization.finiteRepresentation (finLevi₂ (finLeviPart q₂))) hy

theorem cutoffDatum_eq_of_rep {J : OpenSubgroup (FiniteAdelicGL F (r + t + 2))}
    {a : InfiniteAdelicGL F (r + t + 2) → ℂ} {x : T.Space} {y : T₂.Space}
    (hJ : IsCutoffLevel J x y) {k : PrimitiveAdelicHeight.standardCompact F (r + t + 2)}
    {q : Finite F (blockShape r t)} (hq : IsCutoffRep J (AdelicGL.finite F (r + t + 2) k.val) q)
    (m : FullLevi F (blockShape r t)) :
    cutoffDatum J a x y k m =
      compactDatum a (pairFunction T T₂
        (T.realization.finiteRepresentation (finLevi₁ (finLeviPart q)) x)
        (T₂.realization.finiteRepresentation (finLevi₂ (finLeviPart q)) y)) k m := by
  have h : ∃ q, IsCutoffRep J (AdelicGL.finite F (r + t + 2) k.val) q := ⟨q, hq⟩
  unfold cutoffDatum
  rw [dite_eq_left h]
  obtain ⟨e₁, e₂⟩ := translates_eq hJ h.choose_spec hq
  exact congrArg₂ (fun X Y => compactDatum a (pairFunction T T₂ X Y) k m) e₁ e₂

theorem cutoffDatum_of_not {J : OpenSubgroup (FiniteAdelicGL F (r + t + 2))}
    {a : InfiniteAdelicGL F (r + t + 2) → ℂ} {x : T.Space} {y : T₂.Space}
    {k : PrimitiveAdelicHeight.standardCompact F (r + t + 2)}
    (h : ¬∃ q, IsCutoffRep J (AdelicGL.finite F (r + t + 2) k.val) q)
    (m : FullLevi F (blockShape r t)) : cutoffDatum J a x y k m = 0 := by
  unfold cutoffDatum
  rw [dite_eq_right h]

section Covariance

omit [CompactSpace (AdeleQuotient F)] in
theorem compactDatum_congr (a : InfiniteAdelicGL F (r + t + 2) → ℂ)
    {w₁ w₂ : FullLevi F (blockShape r t) → ℂ}
    (k : PrimitiveAdelicHeight.standardCompact F (r + t + 2)) {m₁ m₂ : FullLevi F (blockShape r t)}
    (h : ∀ κ : compactLevi F r t,
      w₁ (m₁ * AdelicBlockParabolic.leviPair F (blockShape r t) κ.val⁻¹ 1) =
        w₂ (m₂ * AdelicBlockParabolic.leviPair F (blockShape r t) κ.val⁻¹ 1)) :
    compactDatum a w₁ k m₁ = compactDatum a w₂ k m₂ := by
  unfold compactDatum
  refine integral_congr_ae (Filter.Eventually.of_forall fun κ => ?_)
  exact congrArg _ (h κ)

variable {J : OpenSubgroup (FiniteAdelicGL F (r + t + 2))}
  {a : InfiniteAdelicGL F (r + t + 2) → ℂ} {x : T.Space} {y : T₂.Space}

omit [CompactSpace (AdeleQuotient F)] in
theorem finite_compact_mul (p : Full F (blockShape r t))
    (hp : p.val ∈ PrimitiveAdelicHeight.standardCompact F (r + t + 2))
    (k : PrimitiveAdelicHeight.standardCompact F (r + t + 2)) :
    AdelicGL.finite F (r + t + 2)
        ((⟨p.val, hp⟩ * k : PrimitiveAdelicHeight.standardCompact F (r + t + 2)).val) =
      (finite F (blockShape r t) p).val * AdelicGL.finite F (r + t + 2) k.val := by
  rw [Subgroup.coe_mul, map_mul]
  rfl

omit [CompactSpace (AdeleQuotient F)] in
theorem leviProjection_eq_leviPair (p : Full F (blockShape r t))
    (hp : p.val ∈ PrimitiveAdelicHeight.standardCompact F (r + t + 2)) :
    (blockShape r t).leviProjection (Adeles F) p =
      AdelicBlockParabolic.leviPair F (blockShape r t) (compactLeviPart p hp).val
        (finLeviPart (finite F (blockShape r t) p)) := by
  rw [finLeviPart, leviProjection_finite]
  exact (leviPair_projections F (blockShape r t) _).symm

omit [CompactSpace (AdeleQuotient F)] in
theorem levi_mul_rearrange (m : FullLevi F (blockShape r t)) (q κ : InfiniteLevi F (blockShape r t))
    (z : FiniteLevi F (blockShape r t)) :
    m * AdelicBlockParabolic.leviPair F (blockShape r t) q z *
        AdelicBlockParabolic.leviPair F (blockShape r t) κ 1 =
      m * AdelicBlockParabolic.leviPair F (blockShape r t) q 1 *
        AdelicBlockParabolic.leviPair F (blockShape r t) κ 1 *
          AdelicBlockParabolic.leviPair F (blockShape r t) 1 z := by
  funext i
  simp only [Pi.mul_apply, AdelicBlockParabolic.leviPair, Pi.one_apply, mul_assoc,
    AdelicGL.pair_mul, mul_one, one_mul]

/-- Covariance of the cut-off compact datum under compact parabolic elements. -/
theorem cutoffDatum_mul (hJ : IsCutoffLevel J x y) (p : Full F (blockShape r t))
    (hp : p.val ∈ PrimitiveAdelicHeight.standardCompact F (r + t + 2))
    (k : PrimitiveAdelicHeight.standardCompact F (r + t + 2)) (m : FullLevi F (blockShape r t)) :
    cutoffDatum J a x y (⟨p.val, hp⟩ * k) m =
      cutoffDatum J a x y k (m * (blockShape r t).leviProjection (Adeles F) p) := by
  let pf := finite F (blockShape r t) p
  have hpf : pf.val ∈ standardIntegral F (r + t + 2) :=
    ((PrimitiveAdelicHeight.mem_standardCompact_iff F (r + t + 2) p.val).mp hp).2
  have hfin := finite_compact_mul p hp k
  by_cases h : ∃ q, IsCutoffRep J (AdelicGL.finite F (r + t + 2) k.val) q
  · obtain ⟨q, hq⟩ := h
    have hq' : IsCutoffRep J (AdelicGL.finite F (r + t + 2)
        ((⟨p.val, hp⟩ * k : PrimitiveAdelicHeight.standardCompact F (r + t + 2)).val)) (pf * q) := by
      refine ⟨(standardIntegral F _).mul_mem hpf hq.1, ?_⟩
      rw [hfin]
      have e : (cutoffWeyl F r t)⁻¹ * (pf * q).val⁻¹ * (pf.val * AdelicGL.finite F (r + t + 2) k.val) =
          (cutoffWeyl F r t)⁻¹ * q.val⁻¹ * AdelicGL.finite F (r + t + 2) k.val := by
        change (cutoffWeyl F r t)⁻¹ * (pf.val * q.val)⁻¹ *
          (pf.val * AdelicGL.finite F (r + t + 2) k.val) = _
        group
      rw [e]
      exact hq.2
    rw [cutoffDatum_eq_of_rep hJ hq' m, cutoffDatum_eq_of_rep hJ hq _, compactDatum_mul_infinite]
    refine compactDatum_congr a k fun κ => ?_
    let z := finLeviPart pf
    let W := m * AdelicBlockParabolic.leviPair F (blockShape r t) (compactLeviPart p hp).val 1 *
      AdelicBlockParabolic.leviPair F (blockShape r t) κ.val⁻¹ 1
    have hlevi : m * (blockShape r t).leviProjection (Adeles F) p *
        AdelicBlockParabolic.leviPair F (blockShape r t) κ.val⁻¹ 1 =
          W * AdelicBlockParabolic.leviPair F (blockShape r t) 1 z := by
      rw [leviProjection_eq_leviPair p hp]
      exact levi_mul_rearrange _ _ _ _
    have hμ : finLeviPart (pf * q) = z * finLeviPart q := map_mul _ _ _
    have e₁ : T.realization.finiteRepresentation (finLevi₁ (finLeviPart (pf * q))) x =
        T.realization.finiteRepresentation (finLevi₁ z)
          (T.realization.finiteRepresentation (finLevi₁ (finLeviPart q)) x) := by
      calc T.realization.finiteRepresentation (finLevi₁ (finLeviPart (pf * q))) x
          = T.realization.finiteRepresentation (finLevi₁ z * finLevi₁ (finLeviPart q)) x := by
            rw [hμ]; rfl
        _ = _ := LinearMap.congr_fun (map_mul _ _ _) x
    have e₂ : T₂.realization.finiteRepresentation (finLevi₂ (finLeviPart (pf * q))) y =
        T₂.realization.finiteRepresentation (finLevi₂ z)
          (T₂.realization.finiteRepresentation (finLevi₂ (finLeviPart q)) y) := by
      calc T₂.realization.finiteRepresentation (finLevi₂ (finLeviPart (pf * q))) y
          = T₂.realization.finiteRepresentation (finLevi₂ z * finLevi₂ (finLeviPart q)) y := by
            rw [hμ]; rfl
        _ = _ := LinearMap.congr_fun (map_mul _ _ _) y
    refine Eq.trans ?_ (congrArg (pairFunction T T₂
      (T.realization.finiteRepresentation (finLevi₁ (finLeviPart q)) x)
      (T₂.realization.finiteRepresentation (finLevi₂ (finLeviPart q)) y)) hlevi).symm
    refine Eq.trans ?_ (pairFunction_mul_finite _ _ z W).symm
    exact congrArg₂ (fun X Y => pairFunction T T₂ X Y W) e₁ e₂
  · have h' : ¬∃ q, IsCutoffRep J (AdelicGL.finite F (r + t + 2)
        ((⟨p.val, hp⟩ * k : PrimitiveAdelicHeight.standardCompact F (r + t + 2)).val)) q := by
      rintro ⟨q', hq'⟩
      apply h
      refine ⟨pf⁻¹ * q', (standardIntegral F _).mul_mem ((standardIntegral F _).inv_mem hpf)
        hq'.1, ?_⟩
      have e : (cutoffWeyl F r t)⁻¹ * (pf⁻¹ * q').val⁻¹ * AdelicGL.finite F (r + t + 2) k.val =
          (cutoffWeyl F r t)⁻¹ * q'.val⁻¹ * (pf.val * AdelicGL.finite F (r + t + 2) k.val) := by
        change (cutoffWeyl F r t)⁻¹ * (pf.val⁻¹ * q'.val)⁻¹ * AdelicGL.finite F (r + t + 2) k.val = _
        group
      rw [e, ← hfin]
      exact hq'.2
    rw [cutoffDatum_of_not h', cutoffDatum_of_not h]

end Covariance

section Translations

variable {J : OpenSubgroup (FiniteAdelicGL F (r + t + 2))}
  {a : InfiniteAdelicGL F (r + t + 2) → ℂ} {x : T.Space} {y : T₂.Space}

omit [CompactSpace (AdeleQuotient F)] in
theorem compactDatum_eq_of_infinite (a : InfiniteAdelicGL F (r + t + 2) → ℂ)
    (w : FullLevi F (blockShape r t) → ℂ) {k₁ k₂ : PrimitiveAdelicHeight.standardCompact F (r + t + 2)}
    (h : AdelicGL.infinite F (r + t + 2) k₁.val = AdelicGL.infinite F (r + t + 2) k₂.val)
    (m : FullLevi F (blockShape r t)) :
    compactDatum a w k₁ m = compactDatum a w k₂ m := by
  unfold compactDatum
  rw [h]

omit [CompactSpace (AdeleQuotient F)] in
theorem compactDatum_mul_ofInfinite (a : InfiniteAdelicGL F (r + t + 2) → ℂ)
    (w : FullLevi F (blockShape r t) → ℂ) (k : PrimitiveAdelicHeight.standardCompact F (r + t + 2))
    (h : standardInfiniteCompact F (r + t + 2))
    (hk : k.val * AdelicGL.ofInfinite F (r + t + 2) h.val ∈
      PrimitiveAdelicHeight.standardCompact F (r + t + 2)) (m : FullLevi F (blockShape r t)) :
    compactDatum a w ⟨_, hk⟩ m =
      compactDatum (fun X => a (X * h.val)) w k m := by
  unfold compactDatum
  refine integral_congr_ae (Filter.Eventually.of_forall fun κ => ?_)
  change a (compactLeviEmbedding κ *
      AdelicGL.infinite F (r + t + 2) (k.val * AdelicGL.ofInfinite F (r + t + 2) h.val)) * _ =
        a (compactLeviEmbedding κ * AdelicGL.infinite F (r + t + 2) k.val * h.val) * _
  rw [map_mul, AdelicGL.ofInfinite_eq_pair, AdelicGL.infinite_pair, mul_assoc]

theorem cutoffDatum_mul_ofFinite (hJ : IsCutoffLevel J x y) (k : PrimitiveAdelicHeight.standardCompact F (r + t + 2))
    {j : FiniteAdelicGL F (r + t + 2)} (hj : j ∈ J)
    (hk : k.val * AdelicGL.ofFinite F (r + t + 2) j ∈
      PrimitiveAdelicHeight.standardCompact F (r + t + 2)) (m : FullLevi F (blockShape r t)) :
    cutoffDatum J a x y ⟨_, hk⟩ m = cutoffDatum J a x y k m := by
  have hfin : AdelicGL.finite F (r + t + 2) (k.val * AdelicGL.ofFinite F (r + t + 2) j) =
      AdelicGL.finite F (r + t + 2) k.val * j := by
    rw [map_mul, AdelicGL.ofFinite_eq_pair, AdelicGL.finite_pair]
  have hinf : AdelicGL.infinite F (r + t + 2) (k.val * AdelicGL.ofFinite F (r + t + 2) j) =
      AdelicGL.infinite F (r + t + 2) k.val := by
    rw [map_mul, AdelicGL.ofFinite_eq_pair, AdelicGL.infinite_pair, mul_one]
  by_cases h : ∃ q, IsCutoffRep J (AdelicGL.finite F (r + t + 2) k.val) q
  · obtain ⟨q, hq⟩ := h
    have hq' : IsCutoffRep J (AdelicGL.finite F (r + t + 2)
        ((⟨_, hk⟩ : PrimitiveAdelicHeight.standardCompact F (r + t + 2)).val)) q := by
      refine ⟨hq.1, ?_⟩
      change (cutoffWeyl F r t)⁻¹ * q.val⁻¹ *
        AdelicGL.finite F (r + t + 2) (k.val * AdelicGL.ofFinite F (r + t + 2) j) ∈ J
      rw [hfin, ← mul_assoc]
      exact J.mul_mem hq.2 hj
    rw [cutoffDatum_eq_of_rep hJ hq' m, cutoffDatum_eq_of_rep hJ hq m]
    exact compactDatum_eq_of_infinite _ _ hinf m
  · have h' : ¬∃ q, IsCutoffRep J (AdelicGL.finite F (r + t + 2)
        ((⟨_, hk⟩ : PrimitiveAdelicHeight.standardCompact F (r + t + 2)).val)) q := by
      rintro ⟨q, hq⟩
      refine h ⟨q, hq.1, ?_⟩
      have h2 : (cutoffWeyl F r t)⁻¹ * q.val⁻¹ *
          AdelicGL.finite F (r + t + 2) (k.val * AdelicGL.ofFinite F (r + t + 2) j) ∈ J := hq.2
      rw [hfin, ← mul_assoc] at h2
      have := J.mul_mem h2 (J.inv_mem hj)
      rwa [mul_inv_cancel_right] at this
    rw [cutoffDatum_of_not h', cutoffDatum_of_not h]

theorem cutoffDatum_mul_ofInfinite (hJ : IsCutoffLevel J x y)
    (k : PrimitiveAdelicHeight.standardCompact F (r + t + 2)) (h : standardInfiniteCompact F (r + t + 2))
    (hk : k.val * AdelicGL.ofInfinite F (r + t + 2) h.val ∈
      PrimitiveAdelicHeight.standardCompact F (r + t + 2)) (m : FullLevi F (blockShape r t)) :
    cutoffDatum J a x y ⟨_, hk⟩ m =
      cutoffDatum J (fun X => a (X * h.val)) x y k m := by
  have hfin : AdelicGL.finite F (r + t + 2) (k.val * AdelicGL.ofInfinite F (r + t + 2) h.val) =
      AdelicGL.finite F (r + t + 2) k.val := by
    rw [map_mul, AdelicGL.ofInfinite_eq_pair, AdelicGL.finite_pair, mul_one]
  by_cases hr : ∃ q, IsCutoffRep J (AdelicGL.finite F (r + t + 2) k.val) q
  · obtain ⟨q, hq⟩ := hr
    have hq' : IsCutoffRep J (AdelicGL.finite F (r + t + 2)
        ((⟨_, hk⟩ : PrimitiveAdelicHeight.standardCompact F (r + t + 2)).val)) q := by
      refine ⟨hq.1, ?_⟩
      change (cutoffWeyl F r t)⁻¹ * q.val⁻¹ *
        AdelicGL.finite F (r + t + 2) (k.val * AdelicGL.ofInfinite F (r + t + 2) h.val) ∈ J
      rw [hfin]
      exact hq.2
    rw [cutoffDatum_eq_of_rep hJ hq' m, cutoffDatum_eq_of_rep hJ hq m]
    exact compactDatum_mul_ofInfinite _ _ k h hk m
  · have h' : ¬∃ q, IsCutoffRep J (AdelicGL.finite F (r + t + 2)
        ((⟨_, hk⟩ : PrimitiveAdelicHeight.standardCompact F (r + t + 2)).val)) q := by
      rintro ⟨q, hq⟩
      refine hr ⟨q, hq.1, ?_⟩
      have h2 : (cutoffWeyl F r t)⁻¹ * q.val⁻¹ *
          AdelicGL.finite F (r + t + 2) (k.val * AdelicGL.ofInfinite F (r + t + 2) h.val) ∈ J := hq.2
      rwa [hfin] at h2
    rw [cutoffDatum_of_not h', cutoffDatum_of_not hr]

end Translations

section Expansion

variable {J : OpenSubgroup (FiniteAdelicGL F (r + t + 2))} {x : T.Space} {y : T₂.Space}

/-- Linearity of the cut-off compact datum in finite combinations of continuous data. -/
theorem cutoffDatum_sum (hJ : IsCutoffLevel J x y) {n : ℕ}
    (b : Fin n → InfiniteAdelicGL F (r + t + 2) → ℂ) (hb : ∀ i, Continuous (b i)) (c : Fin n → ℂ)
    (k : PrimitiveAdelicHeight.standardCompact F (r + t + 2)) (m : FullLevi F (blockShape r t)) :
    cutoffDatum J (fun X => ∑ i, c i * b i X) x y k m = ∑ i, c i * cutoffDatum J (b i) x y k m := by
  by_cases h : ∃ q, IsCutoffRep J (AdelicGL.finite F (r + t + 2) k.val) q
  · obtain ⟨q, hq⟩ := h
    simp only [cutoffDatum_eq_of_rep hJ hq m]
    let X := T.realization.finiteRepresentation (finLevi₁ (finLeviPart q)) x
    let Y := T₂.realization.finiteRepresentation (finLevi₂ (finLeviPart q)) y
    let E₁ := compactExpansion T.realization X
    let E₂ := compactExpansion T₂.realization Y
    letI : MeasurableSpace (compactLevi F r t) := borel _
    unfold compactDatum
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact integral_const_mul _ _
    · intro i _
      exact (integrable_integrand_expand (b i) (hb i) E₁ E₂ (pairFunction T T₂ X Y)
        (fun i j => pairFunction T T₂ (E₁.vec i) (E₂.vec j))
        (fun κ m' => pairFunction_mul_compact X Y E₁ E₂ κ m') k m).const_mul _
  · simp only [cutoffDatum_of_not h, mul_zero, Finset.sum_const_zero]

/-- The cut-off compact datum is a finite combination of products of cusp forms obtained from
`x` and `y` by integral finite translations and compact expansions. -/
theorem cutoffDatum_expand (hJ : IsCutoffLevel J x y) {a : InfiniteAdelicGL F (r + t + 2) → ℂ}
    (ha : Continuous a) (k : PrimitiveAdelicHeight.standardCompact F (r + t + 2)) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (ξ₁ : ι → T.Space) (ξ₂ : ι → T₂.Space),
      (∀ S, RankinSelbergGlobal.IsSphericalOutside F T S x →
        ∀ i, RankinSelbergGlobal.IsSphericalOutside F T S (ξ₁ i)) ∧
      (∀ S, RankinSelbergGlobal.IsSphericalOutside F T₂ S y →
        ∀ i, RankinSelbergGlobal.IsSphericalOutside F T₂ S (ξ₂ i)) ∧
      ∀ m, cutoffDatum J a x y k m = ∑ i, c i * pairFunction T T₂ (ξ₁ i) (ξ₂ i) m := by
  by_cases h : ∃ q, IsCutoffRep J (AdelicGL.finite F (r + t + 2) k.val) q
  · obtain ⟨q, hq⟩ := h
    let X := T.realization.finiteRepresentation (finLevi₁ (finLeviPart q)) x
    let Y := T₂.realization.finiteRepresentation (finLevi₂ (finLeviPart q)) y
    let E₁ := compactExpansion T.realization X
    let E₂ := compactExpansion T₂.realization Y
    refine ⟨Fin E₁.size × Fin E₂.size, inferInstance, fun ij => compactCoefficient a E₁ E₂ ij.1 ij.2 k,
      fun ij => E₁.vec ij.1, fun ij => E₂.vec ij.2, fun S hS ij => ?_, fun S hS ij => ?_, fun m => ?_⟩
    · have hint : finLevi₁ (finLeviPart q) ∈ standardIntegral F (r + 1) :=
        leviProjection_mem_standardIntegral (blockShape r t) F q hq.1 (0 : Fin 2)
      exact E₁.isSphericalOutside_vec T (isSphericalOutside_finiteRepresentation T hS hint) ij.1
    · have hint : finLevi₂ (finLeviPart q) ∈ standardIntegral F (t + 1) :=
        leviProjection_mem_standardIntegral (blockShape r t) F q hq.1 (1 : Fin 2)
      exact E₂.isSphericalOutside_vec T₂ (isSphericalOutside_finiteRepresentation T₂ hS hint) ij.2
    · rw [cutoffDatum_eq_of_rep hJ hq m,
        compactDatum_expand a ha E₁ E₂ (pairFunction T T₂ X Y)
          (fun i j => pairFunction T T₂ (E₁.vec i) (E₂.vec j))
          (fun κ m' => pairFunction_mul_compact X Y E₁ E₂ κ m') k m,
        Fintype.sum_prod_type]
  · refine ⟨Empty, inferInstance, fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ i => i.elim,
      fun _ _ i => i.elim, fun m => ?_⟩
    rw [cutoffDatum_of_not h, Finset.univ_eq_empty, Finset.sum_empty]

/-- The cut-off compact datum has a smooth extension in the archimedean compact variable
for each fixed finite compact variable and Levi argument. -/
theorem cutoffDatum_smooth (hJ : IsCutoffLevel J x y) {a : InfiniteAdelicGL F (r + t + 2) → ℂ}
    (ha : IsFiniteCompactDatum a) (l : standardIntegral F (r + t + 2))
    (m : FullLevi F (blockShape r t)) :
    ∃ φ : ArchimedeanGL.SmoothFunctions F (r + t + 2),
      ∀ h : standardInfiniteCompact F (r + t + 2), φ.val h.val =
          cutoffDatum J a x y (AdelicBlockScalarSections.compactPair F h l) m := by
  have hfin : ∀ h : standardInfiniteCompact F (r + t + 2), AdelicGL.finite F (r + t + 2)
      (AdelicBlockScalarSections.compactPair F h l).val = l.val := fun h => by
    rw [AdelicBlockScalarSections.compactPair_val, AdelicGL.finite_pair]
  by_cases hr : ∃ q, IsCutoffRep J l.val q
  · obtain ⟨q, hq⟩ := hr
    let X := T.realization.finiteRepresentation (finLevi₁ (finLeviPart q)) x
    let Y := T₂.realization.finiteRepresentation (finLevi₂ (finLeviPart q)) y
    let E₁ := compactExpansion T.realization X
    let E₂ := compactExpansion T₂.realization Y
    choose φ hφ using fun i j =>
      ha.exists_smooth_compactAverage (((E₁.continuous_coeff i).comp continuous_compactBlock₁_inv).mul
        ((E₂.continuous_coeff j).comp continuous_compactBlock₂_inv))
    let e (i : Fin E₁.size) (j : Fin E₂.size) := pairFunction T T₂ (E₁.vec i) (E₂.vec j) m
    let A : InfiniteAdelicGL F (r + t + 2) → ℂ :=
      ∑ i, ∑ j, e i j • (φ i j).val
    have hA : A ∈ ArchimedeanGL.smoothFunctions F (r + t + 2) :=
      Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (φ i j).property
    refine ⟨⟨A, hA⟩, fun h => ?_⟩
    let k := AdelicBlockScalarSections.compactPair F h l
    have hq' : IsCutoffRep J (AdelicGL.finite F (r + t + 2) k.val) q := by
      rw [hfin]
      exact hq
    change A h.val = cutoffDatum J a x y k m
    rw [cutoffDatum_eq_of_rep hJ hq' m,
      compactDatum_expand a ha.continuous E₁ E₂ (pairFunction T T₂ X Y)
        (fun i j => pairFunction T T₂ (E₁.vec i) (E₂.vec j))
        (fun κ m' => pairFunction_mul_compact X Y E₁ E₂ κ m') _ m]
    simp only [A, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hk : AdelicGL.infinite F (r + t + 2) k.val = h.val := AdelicGL.infinite_pair F _ _ _
    unfold compactCoefficient
    rw [hk, hφ i j h, mul_comm]
    rfl
  · refine ⟨0, fun h => ?_⟩
    have hr' : ¬∃ q, IsCutoffRep J (AdelicGL.finite F (r + t + 2)
        (AdelicBlockScalarSections.compactPair F h l).val) q := by
      rw [hfin]
      exact hr
    rw [cutoffDatum_of_not hr' m]
    rfl

end Expansion

end Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet
