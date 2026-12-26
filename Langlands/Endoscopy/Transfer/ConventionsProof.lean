import Langlands.Endoscopy.Transfer.Conventions
import Langlands.Endoscopy.SimultaneousTransfer.StableRepresentatives
import Langlands.Representation.Hecke.TestFunction

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ComplexConjugate
namespace Langlands.Endoscopy.Transfer
open Langlands.GroupScheme QuotientIntegration HarmonicAnalysis SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u

private theorem inverse_terms {P : Type u} (B : FactorTerms P) (z : P) :
    B.renormalized z = (B.prime z)⁻¹ := by
  simp only [FactorTerms.renormalized, FactorTerms.prime, mul_inv_rev, inv_inv]
  ac_rfl

private def sourceSwitch {X : Type u} [TopologicalSpace X] [T2Space X]
    (a : X → ℂˣ) (ha : IsLocallyConstant a) : SchwartzBruhat X ≃ SchwartzBruhat X where
  toFun f := ⟨fun x => (a x : ℂ) * conj (f x),
    ha.comp₂ f.locallyConstant (fun z t => (z : ℂ) * conj t),
    HasCompactSupport.of_support_subset_isCompact (Hecke.TestFunction.isCompact_support f)
      (fun x hx h => hx (by simp [h]))⟩
  invFun f := ⟨fun x => conj (f x / (a x : ℂ)),
    ha.comp₂ f.locallyConstant (fun z t => conj (t / (z : ℂ))),
    HasCompactSupport.of_support_subset_isCompact (Hecke.TestFunction.isCompact_support f)
      (fun x hx h => hx (by simp [h]))⟩
  left_inv f := by
    apply Hecke.TestFunction.ext
    intro x
    change conj ((a x : ℂ) * conj (f x) / (a x : ℂ)) = f x
    rw [mul_div_cancel_left₀ _ (a x).ne_zero, starRingEnd_self_apply]
  right_inv f := by
    apply Hecke.TestFunction.ext
    intro x
    change (a x : ℂ) * conj (conj (f x / (a x : ℂ))) = f x
    rw [starRingEnd_self_apply, mul_div_cancel₀ _ (a x).ne_zero]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}
  (N : NormData α θ) (D : Source α) (S : Stable E)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] in
private theorem inverse_extend (B : FactorTerms (N.Pairs E)) (δ : Regular φ) (p : rationalPoints G) :
    N.extend E B.renormalized δ p = (N.extend E B.prime δ p)⁻¹ := by
  classical
  unfold NormData.extend
  split
  · rw [inverse_terms, Units.val_inv_eq_inv_val]
  · rw [inv_zero]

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

private theorem scale_matching (b : N.Pairs E → ℂˣ) (e : ℂˣ)
    (f : SchwartzBruhat (rationalPoints G)) (g : E.testSpace S.χ) :
    MatchesWith N D S (coefficient N E b 1) f g ↔
      MatchesWith N D S (coefficient N E b e) f ((e : ℂ) • g) := by
  unfold MatchesWith
  refine and_congr_right fun _ => forall_congr' fun δ => and_congr_right fun _ =>
    forall_congr' fun R => forall_congr' fun T => ?_
  have left : stableOrbitalIntegral S δ.val T ((e : ℂ) • g) =
      (e : ℂ) * stableOrbitalIntegral S δ.val T g := by
    rw [stableOrbitalIntegral, stableOrbitalIntegral, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [auxiliaryOrbital, auxiliaryOrbital, map_smul]
    exact integral_const_mul _ _
  have right : transferSum D (coefficient N E b e) δ.val R f =
      (e : ℂ) * transferSum D (coefficient N E b 1) δ.val R f := by
    simp only [transferSum, coefficient, Units.val_one, one_mul, Finset.mul_sum, mul_assoc]
  rw [left, right, mul_right_inj' e.ne_zero]

private def targetSwitch (v : rationalPoints J → ℂˣ) (hv : IsLocallyConstant v)
    (law : ∀ (c : rationalPoints E.C.toGrp) (y : rationalPoints J),
      (v (E.includeCenter c * y) : ℂ) = (S.χ c : ℂ) * conj (S.χ c : ℂ) * (v y : ℂ))
    (w : ℂ) (hw : w ≠ 0) : E.testSpace S.χ ≃ E.testSpace (inverseStable S).χ where
  toFun g := ⟨fun y => w * (v y : ℂ) * conj (g.val y), by
    obtain ⟨hg,hχ,K,hK,hs⟩ := g.property
    refine ⟨hv.comp₂ hg (fun z t => w * (z : ℂ) * conj t), ?_, K,hK,
      fun p hp => hs p (fun h => hp (by simp [h]))⟩
    intro c p
    simp only [law, hχ, inverseStable, MonoidHom.inv_apply, inv_inv, Units.val_inv_eq_inv_val,
      map_mul, map_inv₀]
    have hn := (S.χ c).ne_zero
    field_simp⟩
  invFun g := ⟨fun y => conj (g.val y / (w * (v y : ℂ))), by
    obtain ⟨hg,hχ,K,hK,hs⟩ := g.property
    refine ⟨hv.comp₂ hg (fun z t => conj (t / (w * (z : ℂ)))), ?_, K,hK,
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

omit [IsAffineHom G.X.hom] in
private theorem switch_source (a : rationalPoints G → ℂˣ)
    (law : ∀ (x : rationalPoints G) (p : Regular α),
      (a ((rationalTwist α).conj x p.val) : ℂ) =
        (D.ω x : ℂ) * conj (D.ω x : ℂ) * (a p.val : ℂ))
    (f f' : SchwartzBruhat (rationalPoints G))
    (hf : ∀ x, f' x = (a x : ℂ) * conj (f x)) (p : Regular α) :
    sourceOrbital (inverseSource D) p f' = (a p.val : ℂ) * conj (sourceOrbital D p f) := by
  have hk : (inverseSource D).ω.ker = D.ω.ker := by
    ext x
    simp [inverseSource]
  unfold sourceOrbital twistedOrbitalIntegral orbital
  rw [← integral_conj, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  unfold weightedOrbit
  split
  · rename_i h
    rw [hk] at h
    rw [dite_eq_left h]
    induction q using Quotient.inductionOn with
    | _ x =>
      change ((inverseSource D).ω x : ℂ) * f' ((rationalTwist α).conj x p.val) =
        (a p.val : ℂ) * conj ((D.ω x : ℂ) * f ((rationalTwist α).conj x p.val))
      simp only [inverseSource, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
      rw [hf, law, map_mul]
      have hne := (D.ω x).ne_zero
      field_simp
  · rename_i h
    rw [hk] at h
    simp [h]

omit [IsAffineHom H.X.hom] in
private theorem switch_auxiliary (v : rationalPoints J → ℂˣ)
    (law : ∀ (p : Regular φ) (y : rationalPoints J), geometricConjugate φ p.val y → v y = v p.val)
    (w : ℂ) (g : E.testSpace S.χ) (g' : E.testSpace (inverseStable S).χ)
    (hg : ∀ y, g'.val y = w * (v y : ℂ) * conj (g.val y)) (p : Regular φ) :
    auxiliaryOrbital (inverseStable S) p g' =
      w * (v p.val : ℂ) * conj (auxiliaryOrbital S p g) := by
  unfold auxiliaryOrbital
  rw [← integral_conj, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  induction q using Quotient.inductionOn with
  | _ x =>
    change g'.val (S.action.act x p.val) =
      w * (v p.val : ℂ) * conj (g.val (S.action.act x p.val))
    obtain ⟨y, rfl⟩ := S.action.surjective x
    rw [hg, S.action.lifted, law p]
    apply (StableRepresentatives.geometricConjugate_iff _ _ _).mpr
    exact ⟨GaloisPointComparison.rationalExtend F (AlgebraicClosure F) J y,
      (StableRepresentatives.conj_ext _ _ _).symm⟩

omit [IsAffineHom H.X.hom] in
private theorem switch_stable (v : rationalPoints J → ℂˣ)
    (law : ∀ (p : Regular φ) (y : rationalPoints J), geometricConjugate φ p.val y → v y = v p.val)
    (w : ℂ) (g : E.testSpace S.χ) (g' : E.testSpace (inverseStable S).χ)
    (hg : ∀ y, g'.val y = w * (v y : ℂ) * conj (g.val y))
    (δ : Regular φ) (T : StableRepresentatives φ δ) :
    stableOrbitalIntegral (inverseStable S) δ T g' =
      w * (v δ.val : ℂ) * conj (stableOrbitalIntegral S δ T g) := by
  rw [stableOrbitalIntegral, stableOrbitalIntegral, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [switch_auxiliary S v law w g g' hg, law δ p.val (T.stable p hp)]

private theorem switch_sum (B : FactorTerms (N.Pairs E)) (e : ℂˣ)
    (a : rationalPoints G → ℂˣ) (v : rationalPoints J → ℂˣ)
    (h : CompatibleWeights N D S B a v)
    (f f' : SchwartzBruhat (rationalPoints G))
    (hf : ∀ x, f' x = (a x : ℂ) * conj (f x))
    (δ : Regular φ) (R : N.Representatives E δ) :
    transferSum (inverseSource D) (coefficient N E B.renormalized e) δ R f' =
      ((e : ℂ) / conj (e : ℂ)) * (v δ.val : ℂ) *
        conj (transferSum D (coefficient N E B.prime e) δ R f) := by
  classical
  rw [transferSum, transferSum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p.val ∈ N.locus E δ := R.classes.mem ⟨p, hp⟩
  let z : N.Pairs E := ⟨(δ, p.val), hp'⟩
  have hz : (a p.val : ℂ) = (v δ.val : ℂ) * ((B.prime z : ℂ) * conj (B.prime z : ℂ)) :=
    h.2.2.2.2.2 z
  have hΔ : conj (deltaIV α E δ p) = deltaIV α E δ p := by
    simp only [deltaIV, sqrtDiscriminant, sqrtMovingDet, map_div₀, Complex.conj_ofReal]
  rw [switch_source D a h.2.2.1 f f' hf, hz, coefficient, coefficient, inverse_extend]
  have hb : N.extend E B.prime δ p.val = (B.prime z : ℂ) := by
    rw [NormData.extend, dite_eq_left hp']
  rw [hb]
  simp only [map_mul, hΔ]
  have he := e.ne_zero
  have hc : conj (e : ℂ) ≠ 0 := (map_ne_zero _).mpr he
  have hne := (B.prime z).ne_zero
  field_simp

private theorem switch_matches (B : FactorTerms (N.Pairs E)) (e : ℂˣ)
    (a : rationalPoints G → ℂˣ) (v : rationalPoints J → ℂˣ)
    (h : CompatibleWeights N D S B a v)
    (f f' : SchwartzBruhat (rationalPoints G))
    (hf : ∀ x, f' x = (a x : ℂ) * conj (f x))
    (g : E.testSpace S.χ) (g' : E.testSpace (inverseStable S).χ)
    (hg : ∀ y, g'.val y = ((e : ℂ) / conj (e : ℂ)) * (v y : ℂ) * conj (g.val y)) :
    MatchesPrime N D S B e f g ↔ MatchesD N D S B e f' g' := by
  unfold MatchesPrime MatchesD MatchesWith
  refine and_congr ?_ (forall_congr' fun δ => and_congr_right fun _ =>
    forall_congr' fun R => forall_congr' fun T => ?_)
  · exact ⟨fun m => ⟨m.source, m.target, m.transfer⟩, fun m => ⟨m.source, m.target, m.transfer⟩⟩
  · have hw : (e : ℂ) / conj (e : ℂ) ≠ 0 :=
      div_ne_zero e.ne_zero ((map_ne_zero _).mpr e.ne_zero)
    rw [switch_stable S v h.2.2.2.2.1 _ g g' hg, switch_sum N D S B e a v h f f' hf,
      mul_right_inj' (mul_ne_zero hw (v δ.val.val).ne_zero)]
    exact (starRingEnd ℂ).injective.eq_iff.symm

/-- Equivalence of the two pairings by weighted conjugation. -/
theorem conventions : ConventionsStatement.{u} := by
  intro F _ _ _ _ _ G H J _ _ _ _ _ _ _ _ α θ φ N D E S B
  refine ⟨inverse_terms B, inverse_law N D S B, ?_, ?_, ?_, ?_⟩
  · intro e δ p
    rw [coefficient, coefficient, inverse_extend, pow_two]
    by_cases hb : N.extend E B.prime δ p.val = 0
    · simp [hb]
    · field_simp
  · intro e f
    exact ⟨scale_matching N D S B.prime e f,
      scale_matching N (inverseSource D) (inverseStable S) B.renormalized e f⟩
  · intro hω hχ hb
    refine ⟨IsLocallyConstant.const 1, IsLocallyConstant.const 1, ?_, ?_, ?_, ?_⟩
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

end Langlands.Endoscopy.Transfer
