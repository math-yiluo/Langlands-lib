import Langlands.Endoscopy.Transfer.ArchimedeanConventions
import Langlands.Endoscopy.SimultaneousTransfer.StableRepresentatives

/-! # Proof of the change of normalization for archimedean matching -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold ComplexConjugate
namespace Langlands.Endoscopy.Transfer.Archimedean
open Langlands.Analysis Langlands.GroupScheme QuotientIntegration SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u

private theorem inverse_terms {P : Type u} (B : FactorTerms P) (z : P) :
    B.renormalized z = (B.prime z)⁻¹ := by
  simp only [FactorTerms.renormalized, FactorTerms.prime, mul_inv_rev, inv_inv]
  ac_rfl

section Smooth
variable {V X : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X]

private theorem smooth_mul {f g : X → ℂ} (hf : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ g) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (fun x => f x * g x) :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp (hf.prodMk_space hg)

private theorem smooth_conj {f : X → ℂ} (hf : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (fun x => conj (f x)) :=
  Complex.conjCLE.toContinuousLinearMap.contMDiff.comp hf

private theorem smooth_div {f g : X → ℂ} (hf : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ g) (hn : ∀ x, g x ≠ 0) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (fun x => f x / g x) := by
  simp only [div_eq_mul_inv]
  refine smooth_mul hf ?_
  intro x
  exact (contDiffAt_inv (𝕜 := ℝ) (hn x)).contMDiffAt.comp x (hg x)

private theorem compact_of_subset {f g : X → ℂ} (hf : HasCompactSupport f)
    (h : ∀ x, f x = 0 → g x = 0) : HasCompactSupport g :=
  IsCompact.of_isClosed_subset hf (isClosed_tsupport g)
    (closure_mono fun x hx hfx => hx (h x hfx))

private def sourceSwitch (a : X → ℂˣ)
    (ha : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (fun x => (a x : ℂ))) :
    ManifoldTestFunction 𝓘(ℝ, V) X ≃ ManifoldTestFunction 𝓘(ℝ, V) X where
  toFun f := ⟨fun x => (a x : ℂ) * conj (f.val x),
    smooth_mul ha (smooth_conj f.property.1),
    compact_of_subset f.property.2 (fun x h => by simp [h])⟩
  invFun f := ⟨fun x => conj (f.val x / (a x : ℂ)),
    smooth_conj (smooth_div f.property.1 ha (fun x => (a x).ne_zero)),
    compact_of_subset f.property.2 (fun x h => by simp [h])⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    change conj ((a x : ℂ) * conj (f.val x) / (a x : ℂ)) = f.val x
    rw [mul_div_cancel_left₀ _ (a x).ne_zero, starRingEnd_self_apply]
  right_inv f := by
    apply Subtype.ext
    funext x
    change (a x : ℂ) * conj (conj (f.val x / (a x : ℂ))) = f.val x
    rw [starRingEnd_self_apply, mul_div_cancel₀ _ (a x).ne_zero]

end Smooth

private theorem switch_orbit {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] {dg : Measure A}
    (θ : A ≃* A) (p : A) (m : OrbitMeasure dg ((TwistedSpace.ofAut θ).centralizer p))
    (chi : A →* ℂˣ) (f f' : A → ℂ) (c : ℂ)
    (h : ∀ x, f' ((TwistedSpace.ofAut θ).conj x p) =
      (chi x : ℂ) * conj (chi x : ℂ) * c * conj (f ((TwistedSpace.ofAut θ).conj x p))) :
    twistedOrbitalIntegral θ p m chi⁻¹ f' = c * conj (twistedOrbitalIntegral θ p m chi f) := by
  have hk : (chi⁻¹).ker = chi.ker := by
    ext x
    simp
  unfold twistedOrbitalIntegral orbital
  rw [← integral_conj, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  unfold weightedOrbit
  split
  · rename_i hchi
    rw [hk] at hchi
    rw [dite_eq_left hchi]
    induction q using Quotient.inductionOn with
    | _ x =>
      change ((chi⁻¹) x : ℂ) * f' ((TwistedSpace.ofAut θ).conj x p) =
        c * conj ((chi x : ℂ) * f ((TwistedSpace.ofAut θ).conj x p))
      rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, h, map_mul]
      have hne := (chi x).ne_zero
      field_simp
  · rename_i hchi
    rw [hk] at hchi
    simp [hchi]

variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ} (N : NormData α θ)

omit [IsAffineHom J.X.hom] in
private theorem inverse_extend (B : FactorTerms (N.Pairs E)) (δ : Regular φ) (p : rationalPoints G) :
    N.extend E B.renormalized δ p = (N.extend E B.prime δ p)⁻¹ := by
  classical
  unfold NormData.extend
  split
  · rw [inverse_terms, Units.val_inv_eq_inv_val]
  · rw [inv_zero]

omit [IsAffineHom J.X.hom] in
private theorem extend_scaled (b : N.Pairs E → ℂˣ) (e : ℂˣ) (δ : Regular φ) (p : rationalPoints G) :
    N.extend E (scaled N E b e) δ p = (e : ℂ) * N.extend E b δ p := by
  classical
  unfold NormData.extend
  split
  · rfl
  · rw [mul_zero]

variable [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType J.X.hom]
  (D : SourceData α) (S : StableData E)

omit [IsAffineHom J.X.hom] [IsAffine H.X.left] in
private theorem inverse_law (B : FactorTerms (N.Pairs E)) :
    FactorLaw N D S B.prime ↔ FactorLaw N (inverseSource D) (inverseStable S) B.renormalized := by
  constructor
  · intro h δ ε c hc x p
    rw [inverse_extend, inverse_extend, h δ ε c hc x p]
    simp only [inverseStable, inverseSource, MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
      mul_inv, inv_inv]
  · intro h δ ε c hc x p
    have he := congrArg Inv.inv (h δ ε c hc x p)
    simpa only [inverse_extend, inverseStable, inverseSource, MonoidHom.inv_apply,
      Units.val_inv_eq_inv_val, mul_inv, inv_inv] using he

variable {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace V (rationalPoints G)] [ChartedSpace W (rationalPoints J)]

private def targetSwitch (v : rationalPoints J → ℂˣ) (hv : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, ℂ) ∞ (fun y => (v y : ℂ)))
    (law : ∀ (c : rationalPoints E.C.toGrp) (y : rationalPoints J),
      (v (E.includeCenter c * y) : ℂ) = (S.χ c : ℂ) * conj (S.χ c : ℂ) * (v y : ℂ))
    (w : ℂ) (hw : w ≠ 0) : auxiliaryTests S W ≃ auxiliaryTests (inverseStable S) W where
  toFun g := ⟨fun y => w * (v y : ℂ) * conj (g.val y), by
    obtain ⟨hg,hχ,K,hK,hs⟩ := g.property
    refine ⟨smooth_mul (smooth_mul contMDiff_const hv) (smooth_conj hg), ?_, K,hK,
      fun p hp => hs p (fun h => hp (by simp [h]))⟩
    intro c p
    simp only [law, hχ, inverseStable, MonoidHom.inv_apply, inv_inv, Units.val_inv_eq_inv_val,
      map_mul, map_inv₀]
    have hn := (S.χ c).ne_zero
    field_simp⟩
  invFun g := ⟨fun y => conj (g.val y / (w * (v y : ℂ))), by
    obtain ⟨hg,hχ,K,hK,hs⟩ := g.property
    refine ⟨smooth_conj (smooth_div hg (smooth_mul contMDiff_const hv)
      (fun y => mul_ne_zero hw (v y).ne_zero)), ?_, K,hK,
      fun p hp => hs p (fun h => hp (by simp [h]))⟩
    intro c p
    simp only [law, hχ, inverseStable, MonoidHom.inv_apply, inv_inv, Units.val_inv_eq_inv_val,
      map_mul, map_div₀, starRingEnd_self_apply]
    have hn := (S.χ c).ne_zero
    field_simp⟩
  left_inv g := by
    apply Subtype.ext
    funext y
    change conj (w * (v y : ℂ) * conj (g.val y) / (w * (v y : ℂ))) = g.val y
    rw [mul_div_cancel_left₀ _ (mul_ne_zero hw (v y).ne_zero), starRingEnd_self_apply]
  right_inv g := by
    apply Subtype.ext
    funext y
    change w * (v y : ℂ) * conj (conj (g.val y / (w * (v y : ℂ)))) = g.val y
    rw [starRingEnd_self_apply, mul_div_cancel₀ _ (mul_ne_zero hw (v y).ne_zero)]

omit [IsAffineHom H.X.hom] [IsAffineHom J.X.hom] in
private theorem switch_stable (v : rationalPoints J → ℂˣ)
    (law : ∀ (p : Regular φ) (y : rationalPoints J), geometricConjugate φ p.val y → v y = v p.val)
    (w : ℂ) (g : auxiliaryTests S W) (g' : auxiliaryTests (inverseStable S) W)
    (hg : ∀ y, g'.val y = w * (v y : ℂ) * conj (g.val y))
    (δ : Regular φ) (T : StableRepresentatives φ δ) :
    stableOrbitalIntegral (inverseStable S) δ T g' =
      w * (v δ.val : ℂ) * conj (stableOrbitalIntegral S δ T g) := by
  rw [stableOrbitalIntegral, stableOrbitalIntegral, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h : ∀ x, g'.val ((rationalTwist φ).conj x p.val) =
      ((1 : rationalPoints J →* ℂˣ) x : ℂ) * conj ((1 : rationalPoints J →* ℂˣ) x : ℂ) *
        (w * (v δ.val : ℂ)) * conj (g.val ((rationalTwist φ).conj x p.val)) := by
    intro x
    have hx : geometricConjugate φ p.val ((rationalTwist φ).conj x p.val) :=
      (StableRepresentatives.geometricConjugate_iff _ _ _).mpr
        ⟨GaloisPointComparison.rationalExtend F (AlgebraicClosure F) J x,
          (StableRepresentatives.conj_ext _ _ _).symm⟩
    rw [hg, law p _ hx, law δ _ (T.stable p hp)]
    simp
  have hone : (1 : rationalPoints J →* ℂˣ)⁻¹ = 1 := by
    ext x
    simp
  have he := switch_orbit (rationalPoints.mapEquiv φ) p.val (S.orbit p) 1 g.val g'.val _ h
  rw [hone] at he
  exact he

omit [IsAffineHom H.X.hom] [IsAffineHom J.X.hom] in
private theorem scale_stable (e : ℂ) (g : auxiliaryTests S W)
    (δ : Regular φ) (T : StableRepresentatives φ δ) :
    stableOrbitalIntegral S δ T (e • g) = e * stableOrbitalIntegral S δ T g := by
  rw [stableOrbitalIntegral, stableOrbitalIntegral, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold twistedOrbitalIntegral orbital
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  unfold weightedOrbit
  split
  · induction q using Quotient.inductionOn with
    | _ x =>
      change (1 : ℂ) * (e * g.val ((rationalTwist φ).conj x p.val)) =
        e * (1 * g.val ((rationalTwist φ).conj x p.val))
      simp
  · simp

private theorem scale_matching (b : N.Pairs E → ℂˣ) (e : ℂˣ)
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) (g : auxiliaryTests S W) :
    Matches N D S (scaled N E b 1) f g ↔ Matches N D S (scaled N E b e) f ((e : ℂ) • g) := by
  unfold Matches
  refine and_congr_right fun _ => forall_congr' fun δ => and_congr_right fun _ =>
    and_congr_right fun _ => forall_congr' fun R => forall_congr' fun T => ?_
  have right : transferSum N D (scaled N E b e) δ.val R f =
      (e : ℂ) * transferSum N D (scaled N E b 1) δ.val R f := by
    simp only [transferSum, rawFactor, extend_scaled, Units.val_one, one_mul,
      Finset.mul_sum, mul_assoc]
  rw [scale_stable, right, mul_right_inj' e.ne_zero]

omit [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left] in
private theorem determinant (b : N.Pairs E → ℂˣ) (e : ℂˣ) (δ : Regular φ) (p : Regular α) :
    (Real.sqrt (absF N.det) : ℂ) * coefficient N E b e δ p =
      (e : ℂ) * N.extend E b δ p.val *
        (Real.sqrt (absF (movingDet (adjointDifferential α p.val))) / (targetRoot δ : ℂ)) := by
  have hd : 0 < absF N.det := pow_pos (norm_pos_iff.mpr N.nonzero) _
  have hm : 0 ≤ absF (movingDet (adjointDifferential α p.val)) :=
    pow_nonneg (norm_nonneg _) _
  have hne : (Real.sqrt (absF N.det) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hd).ne'
  rw [coefficient, rawFactor, extend_scaled, sourceRoot, Real.sqrt_div hm, Complex.ofReal_div]
  field_simp

omit [IsAffineHom G.X.hom] in
private theorem switch_source (a : rationalPoints G → ℂˣ)
    (law : ∀ (x : rationalPoints G) (p : Regular α),
      (a ((rationalTwist α).conj x p.val) : ℂ) =
        (D.ω x : ℂ) * conj (D.ω x : ℂ) * (a p.val : ℂ))
    (f f' : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G))
    (hf : ∀ x, f'.val x = (a x : ℂ) * conj (f.val x)) (p : Regular α) :
    sourceOrbital (inverseSource D) p f' = (a p.val : ℂ) * conj (sourceOrbital D p f) := by
  apply switch_orbit (rationalPoints.mapEquiv α) p.val (D.orbit p) D.ω f.val f'.val (a p.val : ℂ)
  intro x
  rw [hf]
  exact congrArg (fun t => t * conj (f.val ((rationalTwist α).conj x p.val))) (law x p)

omit [IsAffine H.X.left] in
private theorem switch_sum (B : FactorTerms (N.Pairs E)) (e : ℂˣ)
    (a : rationalPoints G → ℂˣ) (v : rationalPoints J → ℂˣ)
    (h : CompatibleWeights N D S V W B a v)
    (f f' : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G))
    (hf : ∀ x, f'.val x = (a x : ℂ) * conj (f.val x))
    (δ : Regular φ) (R : N.Representatives E δ) :
    transferSum N (inverseSource D) (scaled N E B.renormalized e) δ R f' =
      ((e : ℂ) / conj (e : ℂ)) * (v δ.val : ℂ) *
        conj (transferSum N D (scaled N E B.prime e) δ R f) := by
  classical
  rw [transferSum, transferSum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p.val ∈ N.locus E δ := R.classes.mem ⟨p, hp⟩
  let z : N.Pairs E := ⟨(δ, p.val), hp'⟩
  have hz : (a p.val : ℂ) = (v δ.val : ℂ) * ((B.prime z : ℂ) * conj (B.prime z : ℂ)) :=
    h.2.2.2.2.2 z
  rw [switch_source D a h.2.2.1 f f' hf, hz, rawFactor, rawFactor, extend_scaled,
    extend_scaled, inverse_extend]
  have hb : N.extend E B.prime δ p.val = (B.prime z : ℂ) := by
    rw [NormData.extend, dite_eq_left hp']
  rw [hb]
  simp only [map_mul, map_div₀, Complex.conj_ofReal]
  have he := e.ne_zero
  have hc : conj (e : ℂ) ≠ 0 := (map_ne_zero _).mpr he
  have hne := (B.prime z).ne_zero
  field_simp

private theorem switch_matches (B : FactorTerms (N.Pairs E)) (e : ℂˣ)
    (a : rationalPoints G → ℂˣ) (v : rationalPoints J → ℂˣ)
    (h : CompatibleWeights N D S V W B a v)
    (f f' : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G))
    (hf : ∀ x, f'.val x = (a x : ℂ) * conj (f.val x))
    (g : auxiliaryTests S W) (g' : auxiliaryTests (inverseStable S) W)
    (hg : ∀ y, g'.val y = ((e : ℂ) / conj (e : ℂ)) * (v y : ℂ) * conj (g.val y)) :
    MatchesPrime N D S B e f g ↔ MatchesD N D S B e f' g' := by
  unfold MatchesPrime MatchesD Matches
  refine and_congr ?_ (forall_congr' fun δ => and_congr_right fun _ =>
    and_congr_right fun _ => forall_congr' fun R => forall_congr' fun T => ?_)
  · exact ⟨fun m => ⟨m.source, m.target, m.transfer⟩, fun m => ⟨m.source, m.target, m.transfer⟩⟩
  · have hw : (e : ℂ) / conj (e : ℂ) ≠ 0 :=
      div_ne_zero e.ne_zero ((map_ne_zero _).mpr e.ne_zero)
    rw [switch_stable S v h.2.2.2.2.1 _ g g' hg, switch_sum N D S B e a v h f f' hf,
      mul_right_inj' (mul_ne_zero hw (v δ.val.val).ne_zero)]
    exact (starRingEnd ℂ).injective.eq_iff.symm

/-- Equivalence of the two pairings by weighted conjugation. -/
theorem conventions : ConventionsStatement.{u} := by
  intro F _ G H J _ _ _ _ _ _ _ _ _ V W _ _ _ _ _ _ _ _ _ _ α θ φ N D E S B
  refine ⟨inverse_terms B, inverse_law N D S B, determinant N, ?_, ?_, ?_, ?_⟩
  · intro e δ p
    rw [coefficient, coefficient, rawFactor, rawFactor, extend_scaled, extend_scaled,
      inverse_extend, pow_two]
    by_cases hb : N.extend E B.prime δ p.val = 0
    · simp [hb]
    · field_simp
  · intro e f
    exact ⟨scale_matching N D S B.prime e f,
      scale_matching N (inverseSource D) (inverseStable S) B.renormalized e f⟩
  · intro hω hχ hb
    refine ⟨contMDiff_const, contMDiff_const, ?_, ?_, ?_, ?_⟩
    · intro x p
      simp only [hω, one_mul, Pi.one_apply]
    · intro c y
      simp only [hχ, one_mul, Pi.one_apply]
    · exact fun _ _ _ => rfl
    · intro z
      simp only [hb, mul_one, Pi.one_apply]
  · intro a v h e
    have hw : (e : ℂ) / conj (e : ℂ) ≠ 0 :=
      div_ne_zero e.ne_zero ((map_ne_zero _).mpr e.ne_zero)
    let L := sourceSwitch a h.1
    let M := targetSwitch S v h.2.1 h.2.2.2.1 _ hw
    have hm : ∀ f g, MatchesPrime N D S B e f g ↔ MatchesD N D S B e (L f) (M g) :=
      fun f g => switch_matches N D S B e a v h f (L f) (fun _ => rfl) g (M g) (fun _ => rfl)
    refine ⟨⟨L, M, fun _ _ => rfl, fun _ _ => rfl, hm⟩, ?_⟩
    constructor
    · intro hex f'
      obtain ⟨f, rfl⟩ := L.surjective f'
      obtain ⟨g, hg⟩ := hex f
      exact ⟨M g, (hm f g).mp hg⟩
    · intro hex f
      obtain ⟨g', hg⟩ := hex (L f)
      obtain ⟨g, rfl⟩ := M.surjective g'
      exact ⟨g, (hm f g).mpr hg⟩

end Langlands.Endoscopy.Transfer.Archimedean
